"""Model refinements, independent checks, and compact point counts over F_(p^2)."""
import itertools as it
import json
from collections import Counter, defaultdict

from residues import (P_SMALL, divisor_row, flat, grids_over_field, legendre,
                      mask, poisson_binomial, two_sided)
from tables import csvout


def gaps(v):
    return sum((a == b) << k for k, (a,b) in enumerate(it.chain(
        it.combinations(v[:3],2), it.combinations(v[::3],2))))


def model_refinement(grids, factors):
    tabs = {}
    for p in P_SMALL:
        allow = {r**3 % p for r in range(p)}
        tab = Counter()
        for v in grids_over_field(p, sorted(allow)):
            k,h = mask(v),gaps(v)
            if v[-1]:
                tab[k,h,'pass' if v[-1] in allow else 'fail'] += 1
        tabs[p] = tab
    obs = defaultdict(list)
    for g in grids:
        for id,p,k,n,e,w,fixed in divisor_row(g):
            if p not in tabs:
                continue
            h = gaps([v%p for v in flat(g)])
            t = tabs[p]
            a,b = t[k,h,'pass'],t[k,h,'fail']
            assert a if e==0 else b
            obs[p].append((id,k,h,int(e==0),a,b))
    csvout('gap_mask.csv','p id known_zero_mask gap_zero_mask passes exact_pass exact_fail',
           [(p,*r) for p,v in obs.items() for r in v])
    for p in P_SMALL:
        keep = obs[p]
        probs = [a/(a+b) for _,_,_,_,a,b in keep]
        passes = sum(r[3] for r in keep)
        print('gap mask',p,'n',len(keep),'expected',sum(probs),'obs',passes,
              'p',two_sided(poisson_binomial(probs),passes))
    p = 31
    by = defaultdict(list)
    for row in obs[p]:
        by[row[1]].append(row)
    for k, v in sorted(by.items()):
        print('p31 mask', k, 'n', len(v), 'pass', sum(i[3] for i in v), 'ex-gap-mask expected',
              sum(i[4]/(i[4]+i[5]) for i in v))
    by_seed = {}
    for id,k,h,x,a,b in obs[p]:
        by_seed.setdefault(tuple(grids[id-1]['P']), (x,a,b))
    for label, v in [('deduplicated', list(by_seed.values())), ('all', [(x,a,b) for _,_,_,x,a,b in obs[p]])]:
        ps = [a/(a+b) for x,a,b in v]
        print('p31',label,'n',len(v),'npass',sum(x for x,a,b in v),'expected',sum(ps),
              'p',two_sided(poisson_binomial(ps),sum(x for x,a,b in v)))
    games = [g for g in grids if all(r[4]==0 for r in divisor_row(g))]
    print('survivors passing mod9 too', [g['id'] for g in games if g['m']%9 in (0,1,8)])
    audit = []
    for g in games:
        f = dict(factors[g['id']])
        e2, e3 = f.get(2, 0), f.get(3, 0)
        c2 = e2 % 3 == 0
        c3 = e3 % 3 == 0 and (g['m']//3**e3) % 9 in (1, 8)
        audit.append((g['id'], e2, e3, int(c2), int(c3)))
    csvout('survivors_padic.csv', 'id v2 v3 cube_in_Q2 cube_in_Q3', audit)
    print('survivors cubical in both Q2 and Q3',sum(c2 and c3 for _,_,_,c2,c3 in audit))

    for p in (7,13,19,31,37):
        known = {pow(r,3,p) for r in range(p)}
        nonunit = Counter()
        for v in grids_over_field(p, sorted(known)):
            if v[-1] not in known:
                continue
            nonunit[bool(gaps(v)), int(not all(v))] += 1
        print('degenerate base',p, sorted(nonunit.items()))


def sum_refinement(grids):
    output = []
    for q in (9, *P_SMALL):
        allowed = {r**3%q for r in range(q)}
        tab = defaultdict(Counter)
        for v in grids_over_field(q, sorted(allowed)):
            s = (v[0]+v[4]+v[8]) % q
            tab[mask(v),gaps(v)][int(s in allowed),int(v[-1] in allowed)] += 1
        for dedup in (False,True):
            outcomes, by_seed, rates = Counter(), set(), [[],[]]
            for g in grids:
                if dedup and tuple(g['P']) in by_seed:
                    continue
                by_seed.add(tuple(g['P']))
                v = [k%q for k in flat(g)]
                tbl = tab[mask(v),gaps(v)]
                z = sum(tbl.values())
                rates[0].append((tbl[1,0]+tbl[1,1])/z)
                rates[1].append((tbl[0,1]+tbl[1,1])/z)
                outcomes[g['S']%q in allowed,v[-1] in allowed] += 1
            s, m = outcomes[1,0]+outcomes[1,1], outcomes[0,1]+outcomes[1,1]
            output.append((q,int(dedup),sum(outcomes.values()),s,sum(rates[0]),
                           two_sided(poisson_binomial(rates[0]),s),m,sum(rates[1]),
                           two_sided(poisson_binomial(rates[1]),m),
                           *(outcomes[a,b] for a,b in it.product(range(2),repeat=2))))
    csvout('sum_gap_mask.csv','q dedup n S_pass S_expected S_model_two_sided m_pass m_expected m_model_two_sided n00 n01 n10 n11',output)
    print('magic sum gap mask',output)


def singular_statistics():
    rows = []
    for p in P_SMALL:
        allow = {r**3%p for r in range(1,p)}
        best = max(len(allow & {(z-a)%p for z in allow} & {(z-b)%p for z in allow})
                   for a,b in it.combinations(range(1,p),2))
        rects = [(3*a+c,3*a+d,3*b+c,3*b+d) for a,b in it.combinations(range(3),2)
                 for c,d in it.combinations(range(3),2)]
        base = cover = 0
        for v in grids_over_field(p, sorted({0,*allow})):
            if v[-1] not in allow and v[-1] != 0:
                continue
            if any(not any(v[k] for k in rect) for rect in rects):
                base += 1
                cover += 3**(sum(k!=0 for k in v)-1)
        rows.append((p,best,base,cover))
    csvout('finite_singular.csv','p largest_three_distinct_shift_cube_intersection singular_base singular_cover',rows)
    print('singular cover counts',rows)


def quadratic_extension_counts(p):
    # Represent a+b*t by a+p*b with t^2=d, a fixed nonsquare in F_p.
    q = p*p
    d = next(k for k in range(2,p) if legendre(k,p)==-1)
    parts = [(z%p,z//p) for z in range(q)]
    add = [[(a+c)%p + p*((b+e)%p) for c,e in parts] for a,b in parts]
    neg = [(-a)%p + p*((-b)%p) for a,b in parts]
    cube = {((a*a+3*b*b*d)*a)%p + p*((3*a*a+b*b*d)*b%p) for a,b in parts}
    compact = unit = base = unit_base = 0
    for a,b,d in it.product(sorted(cube),repeat=3):
        prefix = a or b or d
        if prefix not in (0,1):
            continue
        row1, row2 = [], []
        da, ba = add[d][neg[a]], add[b][neg[a]]
        for c in cube:
            e,f = add[c][ba],add[c][da]
            if e not in cube:
                continue
            if f in cube:
                row1.append((c,e,f))
            row2.append((c,e,f))
        for (c,e,f),(g,h,k) in it.product(row1,row2):
            if (prefix or c or g) != 1 or k not in cube:
                continue
            n = sum(z!=0 for z in (a,b,d,c,e,f,g,h,k))
            compact += 3**(n-1)
            base += 1
            if n==9:
                unit += 3**8
                unit_base += 1
    return base,compact,unit_base,unit


def verify_small():
    for p in (7,13,19):
        # Direct 5-coordinate affine count. No canonicalization or filtered row pairs.
        cubes = {x**3%p for x in range(p)}
        seen = Counter()
        for a,b,c,d,e in it.product(cubes, repeat=5):
            if not (a or b or c or d or e):
                continue
            v = (a,b,c,d,(d+b-a)%p,(d+c-a)%p,e,(e+b-a)%p,(e+c-a)%p)
            if not all(x in cubes for x in v):
                continue
            seen[sum(x!=0 for x in v)] += 1
        n = len(cubes) - 1
        direct = sum(3**(k-1)*v for k,v in seen.items())//n
        compact = sum(3**(sum(x!=0 for x in v)-1) for v in grids_over_field(p,sorted(cubes)) if v[-1] in cubes)
        assert direct==compact
        print('independent affine verification',p, direct)


def main():
    from tables import read
    factors = {r[0]:r[5] for r in read('arithmetic.raw') if r[0]>0}
    grids = json.load(open('grids.json'))
    model_refinement(grids, factors)
    sum_refinement(grids)
    singular_statistics()
    verify_small()
    rows = [(p,p*p,*quadratic_extension_counts(p)) for p in (5,7,11,13,17,19)]
    csvout('finite_extensions.csv','p q compact_base compact_cover unit_base unit_cover',rows)
    print('extension counts',rows)


if __name__ == '__main__':
    main()
