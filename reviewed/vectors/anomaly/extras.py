"""Prime witnesses, descent characters, norm and magic-sum comparisons."""
import itertools as it
import json
import math
from collections import Counter, defaultdict

from residues import (P_SMALL, cls, divisor_row, flat, grids_over_field, legendre,
                      mask, omega, poisson_binomial, primes, rank, two_sided)
from tables import csvout, read


def test_stated_witnesses(grids, A):
    results = []
    tags = ('D','S','row_or_column_gap','known_root','complete_line_product',
            'p_eq_1_mod_3','p_eq_2_mod_3','p_eq_3','outside_D_S_gaps_roots','good_split_D',
            'inert_D','ramified_D')
    gcounts, pcounts, least = Counter(), Counter(), Counter()
    hists = Counter()
    surviving = {g['id'] for g in grids if all(row[4] == 0 for row in divisor_row(g))}
    for g in grids:
        id = g['id']
        _, D, m, S, fd, fm, fs, h, ro, rr = A[id]
        assert math.prod(p**e for p,e in fm) == m
        assert math.prod(p**e for p,e in fs) == S
        d0 = math.prod(p for p, e in fd if e % 2)
        disc = d0 if d0 % 4 == 1 else 4*d0
        roots = [r for r in sum(g['roots'],[]) if r is not None]
        found = [False]*len(tags)
        complete = [math.prod(g['M'][i][pi[i]] for i in range(3)) for pi in it.permutations(range(3))
                    if pi[g['hole'][0]] != g['hole'][1]]
        for p,e in fm:
            if disc % p == 0:
                split = 0
            elif p == 2:
                split = 1 if disc % 8 == 1 else -1
            else:
                split = legendre(disc,p)
            assert split == 1 or D % p == 0
            if e % 3 == 0:
                continue
            shared_gap = any(gap % p == 0 for gap in g['gaps'])
            shared_root = any(r % p == 0 for r in roots)
            flags = [D%p==0, S%p==0, shared_gap, shared_root,
                     any(x%p==0 for x in complete),
                     p%3==1, p%3==2, p==3, (D*S)%p!=0 and not shared_gap and not shared_root,
                     D%p!=0 and split==1, split==-1, split==0]
            found = [a or b for a,b in zip(found, flags)]
            results.append([id,p,e,p%3,split,*map(int,flags)])
            for t, f in zip(tags,flags):
                pcounts[t] += f
        k = sum(e%3!=0 for p,e in fm)
        assert k
        hists[k] += 1
        least[min(p for p,e in fm if e%3)] += 1
        for t, f in zip(tags,found):
            gcounts[t] += f
            if id in surviving:
                gcounts[t,'surviving'] += f
    csvout('m_witnesses.csv', 'id prime exponent prime_mod_3 quadratic_symbol ' + ' '.join(tags), results)
    print('number of distinct prime witnesses per m', hists, 'total', len(results))
    print('smallest witness', sorted(least.items())[:10])
    print('witness category (all grids, survivors, occurrences)', [(t,gcounts[t],gcounts[t,'surviving'],pcounts[t]) for t in tags])
    print('exponent unreduced', Counter(row[2] for row in results))
    print('survivors failing at a prime above 97 by valuation', len({r[0] for r in results if r[0] in surviving and r[1]>97}))
    print('survivors failing at p<=97 by valuation', len({r[0] for r in results if r[0] in surviving and r[1]<=97}))


def exact_descent(grids):
    ps = [p for p in range(7, 3001, 6) if next(primes(p)) == p]
    sqrt = {p: {(u*u)%p:u for u in range((p+1)//2)} for p in ps}
    rows = []
    certs = []
    for g in grids:
        ranks = []
        for field in ('Z','R'):
            K = (16 if field == 'Z' else -432)*g['D']
            vecs, r = [], 0
            for p in ps:
                s = sqrt[p].get(K%p)
                if not s:
                    continue
                w = omega(p)
                v = []
                for x,y in g[field].values():
                    unit = (y+s) % p
                    e = cls(unit,p,w) if unit else -cls(y-s,p,w)%3
                    v.append(e)
                if rank([*vecs,v]) > r:
                    r += 1
                    vecs.append(v)
                    certs.append((g['id'],field,p,s,w,''.join(map(str,v))))
            ranks.append(r)
        D = g['D']
        torsion_possible = any(n >= 0 and math.isqrt(n)**2 == n for n in (D, -3*D))
        rows.append((g['id'],*ranks,int(torsion_possible),sum(ranks)-int(torsion_possible)))
    print('descent joint dimensions', Counter((a,b) for _,a,b,_,_ in rows))
    print('descent rank lower bounds', Counter(z for *_,z in rows), '3-torsion caveat', sum(x[-2] for x in rows))
    csvout('descent_bounds.csv','id E_image_bound F_image_bound possible_rational_3_torsion rank_bound',rows)
    csvout('descent_certificates.csv','id model prime sqrt_coefficient omega exponent_vector',certs)


def magic_sum(grids, A):
    hist = Counter()
    s_cube, sm_cube, obs = [], [], []
    for g in grids:
        id = g['id']
        _, D, m, S, fd, fm, fs, h, ro, rr = A[id]
        if all(e%3 == 0 for p,e in fs):
            s_cube.append(id)
        combined = Counter(dict(fm))
        combined.update(dict(fs))
        if all(e%3 == 0 for e in combined.values()):
            sm_cube.append(id)
        hist["S_only", bool(h[0])] += 1
        for j,(pi, fail) in enumerate(zip(it.permutations(range(3)),h[1:])):
            uses_m = pi[g['hole'][0]] == g['hole'][1]
            hist[uses_m, bool(fail)] += 1
            obs.append((id,''.join(map(str,pi)),uses_m,','.join(map(str,fail))))
    print('rational cubic S', s_cube, 'rational cubic S*m', sm_cube)
    print('norm on semi-magic lines (includes hole, fails)', hist)
    csvout('transversal_norms.csv','id transversal uses_hole hilbert_failure_primes',obs)
    local_sum = []
    joint9 = Counter()
    for q in (9, *P_SMALL):
        allowed = {r**3%q for r in range(q)}
        counts = defaultdict(Counter)
        field_joint = Counter()
        for v in grids_over_field(q, sorted(allowed)):
            s = (v[0]+v[4]+v[8]) % q
            outcome = (int(s in allowed), int(v[8] in allowed))
            counts[mask(v)][outcome] += 1
            field_joint[outcome] += 1
        actual = []
        for g in grids:
            v = [v%q for v in flat(g)]
            a = g['S']%q in allowed
            b = v[8] in allowed
            tbl = counts[mask(v)]
            pr = (tbl[1,0]+tbl[1,1])/sum(tbl.values())
            assert tbl[int(a),int(b)]
            actual.append((int(a),int(b),pr))
            if q==9:
                joint9[g['S']%9,g['m']%9] += 1
        ob = Counter((a,b) for a,b,_ in actual)
        ps = [p for _,_,p in actual]
        p0 = two_sided(poisson_binomial(ps),ob[1,0]+ob[1,1])
        local_sum.append((q,ob[0,0],ob[0,1],ob[1,0],ob[1,1],sum(ps),p0,
                          field_joint[0,0],field_joint[0,1],field_joint[1,0],field_joint[1,1]))
    csvout('magic_sum_local.csv','q obs00 obs01 obs10 obs11 expected_S_cube model_p_two exact00 exact01 exact10 exact11',local_sum)
    csvout('magic_sum_mod9.csv','S_mod9 m_mod9 grid_count',[(s,m,n) for (s,m),n in sorted(joint9.items())])
    print('magic sum local', local_sum)
    print('S mod9 / m mod9', sorted(joint9.items()))


def main():
    A = {r[0]:r for r in read('arithmetic.raw')}
    grids = json.load(open('grids.json'))
    assert len(A)==2*len(grids)
    test_stated_witnesses(grids,A)
    exact_descent(grids)
    magic_sum(grids,A)


if __name__ == '__main__':
    main()
