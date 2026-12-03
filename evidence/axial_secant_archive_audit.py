"""Replay the saved axial census and emit its raw and Lean certificates."""

import argparse
from collections import Counter
from itertools import combinations
import json
from math import gcd, log10
from pathlib import Path

LIMIT = 10**13


def write_jsonl(path, rows):
    with path.open('w') as stream:
        for row in rows:
            print(json.dumps(row, separators=(',', ':')), file=stream)


def read_jsonl(path):
    with path.open() as stream:
        return [json.loads(line) for line in stream]


def replay_gaps(out):
    from minimum_gap import gaps_with_three_pairs
    from axial_marked_rank import cube_pairs

    keys = out / 'gap-keys.txt'
    if keys.exists():
        gaps = [int(line) for line in keys.read_text().splitlines()]
        assert len(gaps) == 19553 and gaps == sorted(set(gaps)) and gaps[-1] <= LIMIT
    else:
        pair_count, gaps = gaps_with_three_pairs(LIMIT)
        assert (pair_count, len(gaps)) == (407323533, 19553)
        gaps = list(map(int, gaps))
        keys.write_text(''.join(f'{d}\n' for d in gaps))
        print('Replayed pairs', pair_count, 'repeated gaps', len(gaps), flush=True)
    return [[d, sorted(cube_pairs(d))] for d in gaps]


def normalize(values, roots, label):
    row_order = sorted(range(3), key=lambda i: values[i][0])
    col_order = sorted(range(3), key=lambda j: values[0][j])
    grid = [roots[i][j] for i in row_order for j in col_order]
    cells = [values[i][j] for i in row_order for j in col_order]
    assert len(set(cells)) == 9 and min(cells) > 0
    assert all(cells[3*i+j] + cells[0] == cells[3*i]+cells[j]
               for i in range(3) for j in range(3))
    assert grid.count(0) == 1
    hole = grid.index(0)
    h, k = divmod(hole, 3)
    from complete import cube_root_floor
    floor = cube_root_floor(cells[hole])
    assert floor**3 < cells[hole] < (floor+1)**3
    assert all(not z or z**3 == v for z, v in zip(grid, cells))
    rows, cols = [i for i in range(3) if i != h], [j for j in range(3) if j != k]
    horizontal = [(grid[3*i+cols[0]], grid[3*i+cols[1]]) for i in range(3)]
    vertical = [(grid[3*rows[0]+j], grid[3*rows[1]+j]) for j in range(3)]
    return dict(label=label, roots=grid, hole_value=cells[hole], floor=floor,
                H=horizontal, V=vertical)


def grid_archives():
    import axial_marked_rank as amr

    seeds = []
    for idx, (p, q) in enumerate(amr.load_seeds(), 1):
        for g in amr.eight_cube_grids(p, q):
            roots = [[amr.icbrt(v) if amr.is_cube(v) else 0 for v in row] for row in g]
            seeds.append(normalize(g, roots, [idx, p, q, g[2][0]]))
    shapes = []
    for idx, row in enumerate(read_jsonl(Path('witness_fixed_sum.eight_cube.jsonl')), 1):
        square = row['square_roots']
        roots = [[square[(2*j+i+1)%3][(i+j)%3] or 0 for j in range(3)] for i in range(3)]
        assert gcd(*(z for rr in roots for z in rr)) == 1
        values = [[z**3 if z else int(row['corner']) for z in rr] for rr in roots]
        shapes.append(normalize(values, roots, idx))
    assert (len(seeds), len(shapes)) == (1674, 4315)
    return seeds, shapes


def gap(pair):
    a, b = pair
    return b**3-a**3


def secant(triple):
    (x0,y0),(x1,y1),(x2,y2) = triple
    return (x2-x1)*(y1+x0) == (y2-y1)*(x1+y0)


def grid_table(records):
    axis, size = [0]*4, [0]*4
    for row in records:
        h, v = row['H'], row['V']
        i,j = int(secant(h)),int(secant(v))
        axis[i+2*j] += 1
        size[i+2*j if gap(h[0]) <= gap(v[0]) else j+2*i] += 1
    return dict(axis=axis, short_long=size)


def gap_counts(rows):
    # axes of this table are gap, triples, secants, only-secant, mixed, only-nonsecant, disjoint
    table = Counter()
    last = 0
    for d, pairs in rows:
        assert last < d <= LIMIT and len(pairs) >= 3
        assert pairs == sorted(pairs) and len({a for a,_ in pairs}) == len(pairs)
        assert all(0<a<b and gap((a,b))==d for a,b in pairs)
        last = d
        bucket = 10**(len(str(d))-1)
        choices = list(combinations(pairs,3))
        s = sum(map(secant, choices))
        n = len(choices)
        disjoint = sum(len({x for pair in t for x in pair})==6 for t in choices)
        for j,c in enumerate((1,n,s,int(s==n),int(0<s<n),int(s==0),disjoint)):
            table[bucket,j] += c
    return {bucket:[table[bucket,j] for j in range(7)] for bucket in sorted({b for b,_ in table})}


def slope(xs, ys):
    x0,y0 = sum(xs)/len(xs),sum(ys)/len(ys)
    return sum((x-x0)*(y-y0) for x,y in zip(xs,ys))/sum((x-x0)**2 for x in xs)


def rank_sample(rows):
    import axial_marked_rank as amr

    samples = []
    visited = set()
    for d, pairs in rows:
        k = len(str(d))-1
        if k in visited:
            continue
        triple = next((t for t in combinations(pairs,3) if not secant(t)), None)
        if triple is None:
            continue
        factors = amr.factor_int(d)
        if any(e >= 3 for e in factors.values()):
            continue
        visited.add(k)
        _, points = amr.model_points(d, triple)
        rank2 = amr.rank_mod_m(d, points, 2)
        prime_rows = []
        xx = [12*(x*x+x*y+y*y) for x,y in triple]
        if rank2 == 3:
            for ell in amr.PRIMES:
                if 6*d%ell == 0:
                    continue
                for t in amr.pari.polrootsmod(amr.pari(f'x^3-{432*d*d}'),ell):
                    r = int(amr.pari.lift(t))
                    if any((x-r)%ell == 0 for x in xx):
                        continue
                    bits = [int(pow((x-r)%ell,(ell-1)//2,ell) == ell-1) for x in xx]
                    rank = amr.rank_mod([z[2] for z in prime_rows] + [bits], 2)
                    if rank > len(prime_rows):
                        prime_rows.append([ell,r,bits])
                    if len(prime_rows) == 3:
                        break
                if len(prime_rows) == 3:
                    break
        existing = 3 if rank2 == 3 else amr.certified_rank(d,triple)
        samples.append(dict(decade=k, D=d, marks=triple, factorization=sorted(factors.items()),
                            rank_existing=existing, mod2_rows=prime_rows))
    return samples



def chunks(rows, n=96):
    return [rows[i:i+n] for i in range(0,len(rows),n)]


def lean_pairs(rows):
    return '['+', '.join(f'({a},{b})' for a,b in rows)+']'


def emit_lean(out, dest):
    stem = 'WholeSquareAxialSecantArchive'
    ns = 'OMA.SemiMagicCubes.WholeSquareAxialSecantArchiveCheck'
    totals = json.loads((out/'totals.json').read_text())

    def create(name):
        stream = (dest/(stem+name+'.lean')).open('w')
        print(f'import {stem}Check\n\nset_option maxRecDepth 4096\nset_option maxHeartbeats 2000000\n\nnamespace {ns}\n',file=stream)
        return stream

    def write_grid(outpath,title,prim,stream):
        blocks = chunks(read_jsonl(out/outpath))
        known = []
        results = []
        for i,b in enumerate(blocks):
            name=f'{title}{i:03d}'
            rows=',\n  '.join(f'⟨#{r["roots"]}, {r["hole_value"]}, {r["floor"]}⟩' for r in b)
            print(f'private def {name} : List GridRecord := [\n  {rows}]',file=stream)
            t = grid_table(b)
            v = t['axis']+t['short_long']
            proof = name+'Ok'
            print(f'private theorem {proof} : gridBlock {prim} {name} = some {v} := by decide +kernel\n',file=stream)
            known.append((name,proof))
            results.append('some '+str(v))
        lists=', '.join(name for name,_ in known)
        pe=', '.join(pr for _,pr in known)
        print(f'def {title}Blocks : List (List GridRecord) := [{lists}]',file=stream)
        print(f'private theorem {title}Checks : {title}Blocks.map (gridBlock {prim}) =',file=stream)
        print('  ['+', '.join(results)+'] := by',file=stream)
        print(f'  simp only [{title}Blocks, List.map_cons, List.map_nil, {pe}]',file=stream)
        t = totals[title]
        v=t['axis']+t['short_long']
        print(f'theorem {title}Counts : combine 8 ({title}Blocks.map (gridBlock {prim})) = some {v} := by',file=stream)
        print(f'  rw [{title}Checks]\n  decide +kernel\n#print axioms {title}Counts\n',file=stream)

    with create('GridData') as stream:
        write_grid('seed-grids.jsonl','seeds','false',stream)
        write_grid('primitive-grids.jsonl','shapes','true',stream)
        print(f'end {ns}',file=stream)

    # Separate decades avoid re-elaborating other large tables after one local edit.
    sources=[]
    rows=read_jsonl(out/'gap-marks.jsonl')
    for lo,expected in totals['gaps'].items():
        d=int(lo)
        decade=len(lo)-1
        assert d<LIMIT
        name=f'Gap{decade}Data'
        sources.append((name,decade,expected))
        decade_rows=[r for r in rows if d<=r[0]<10*d]
        with create(name) as stream:
            known=[]
            results=[]
            for i,b in enumerate(chunks(decade_rows)):
                label=f'g{decade}_{i:03d}'
                raw=',\n  '.join(f'({gap}, {lean_pairs(pairs)})' for gap,pairs in b)
                print(f'private def {label} : List GapRecord := [\n  {raw}]',file=stream)
                v=gap_counts(b)[d]
                l,h=b[0][0],b[-1][0]+1
                proof=label+'Ok'
                print(f'private theorem {proof} : gapBlock {l} {h} {label} = some {v} := by decide +kernel\n',file=stream)
                known.append((l,h,label,proof))
                results.append('some '+str(v))
            specs=', '.join(f'({l},{h},{label})' for l,h,label,_ in known)
            pe=', '.join(pr for *_,pr in known)
            print(f'def decade{decade}Blocks : List GapBlockSpec := [{specs}]',file=stream)
            print(f'private theorem decade{decade}Checks : decade{decade}Blocks.map runSpec =',file=stream)
            print('  ['+', '.join(results)+'] := by',file=stream)
            print(f'  simp only [decade{decade}Blocks, List.map_cons, List.map_nil, runSpec, {pe}]',file=stream)
            print(f'theorem decade{decade}Counts : decadeCount {d} decade{decade}Blocks = some {expected} := by',file=stream)
            print(f'  unfold decadeCount\n  rw [decade{decade}Checks]\n  decide +kernel\n',file=stream)
            print(f'end {ns}',file=stream)

    with (dest/(stem+'Audit.lean')).open('w') as stream:
        print(f'import {stem}GridData',file=stream)
        for name,_,_ in sources:
            print(f'import {stem}{name}',file=stream)
        print(f'\nset_option maxRecDepth 32768\nset_option maxHeartbeats 2000000\n\nnamespace {ns}\n',file=stream)
        for label,selected in [('full',sources),('belowTenBillion',[x for x in sources if x[1]<10])]:
            expected=[sum(row[i] for _,_,row in selected) for i in range(7)]
            terms=', '.join(f'decadeCount {10**k} decade{k}Blocks' for _,k,_ in selected)
            proof=', '.join(f'decade{k}Counts' for _,k,_ in selected)
            print(f'theorem {label}Counts : combine 7 [{terms}] = some {expected} := by',file=stream)
            print(f'  rw [{proof}]\n  decide +kernel\n#print axioms {label}Counts\n',file=stream)
        samples=read_jsonl(out/'rank-sample.jsonl')
        decisions=[]
        for witness in samples:
            d=witness['D']
            r='['+', '.join(f'({p},{root},{bits})' for p,root,bits in witness['mod2_rows'])+']'
            decisions.append(f'rankCheck {d} {lean_pairs(witness["marks"])} {lean_pairs(witness["factorization"])} {r}')
        print('theorem sampleChecks : ('+' &&\n    '.join(decisions)+') = true := by decide +kernel',file=stream)
        print(f'#print axioms sampleChecks\n\nend {ns}',file=stream)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out',type=Path)
    parser.add_argument('--replay-gaps',action='store_true')
    parser.add_argument('--lean',type=Path,help='emit the formal tables from existing output only')
    args=parser.parse_args()
    out=args.out
    out.mkdir(parents=True,exist_ok=True)
    if args.lean:
        emit_lean(out,args.lean)
        return
    grid1,grid2=grid_archives()
    write_jsonl(out/'seed-grids.jsonl',grid1)
    write_jsonl(out/'primitive-grids.jsonl',grid2)
    print('grids',grid_table(grid1),grid_table(grid2),flush=True)
    if args.replay_gaps:
        write_jsonl(out/'gap-marks.jsonl',replay_gaps(out))
    rows=read_jsonl(out/'gap-marks.jsonl')
    assert len(rows)==19553
    table=gap_counts(rows)
    assert sum(row[-1] for row in table.values())==21590
    below=[row for row in rows if row[0]<10**10]
    small=gap_counts(below)
    both=[(log10(n),r) for n,r in table.items() if 0<r[2]<r[1] and n<LIMIT]
    fit={label:slope([x for x,_ in both],[log10(fun(r)) for _,r in both])
         for label,fun in [('secants',lambda r:r[2]),('nonsecants',lambda r:r[1]-r[2]),
                           ('odds',lambda r:r[2]/(r[1]-r[2]))]}
    totals=dict(seeds=grid_table(grid1),shapes=grid_table(grid2),gaps=table,
                below_1e10=[sum(r[i] for r in small.values()) for i in range(7)],fit=fit)
    print(json.dumps(totals,indent=2),flush=True)
    samples=rank_sample(rows)
    write_jsonl(out/'rank-sample.jsonl',samples)
    print('rank sample',[(s['D'],s['rank_existing'],len(s['mod2_rows'])) for s in samples],flush=True)
    (out/'totals.json').write_text(json.dumps(totals,indent=2)+'\n')


if __name__=='__main__':
    main()
