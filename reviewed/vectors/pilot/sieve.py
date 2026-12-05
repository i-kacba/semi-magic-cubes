"""Intersect the refereed single-line orders and shared-mark residue rows."""
from ast import literal_eval
from collections import Counter
from math import gcd
from zerorow.indices import factors, options
import run

FILES = [*(run.SHORT+s for s in run.SIEVE), run.LONG+'maximal.gp', run.LONG+'pair.gp', 'sieve.gp']


def do(r, G, stage, ceiling, timeout, floor=7):
    shells = {
        'one': f'forprime(p={floor},{ceiling},if(p%3==1,iferr(smallrow(row,G,p),E,print("skip|",p,"|",E))));',
        'maximal': f'forprime(p={floor},{ceiling},if(p%3==1,iferr(my(ex=maxex(row,G,p));if(ex && ex<=1600,maximal(row,G,p,ex)),E,print("skip|",p,"|",E))));',
        'pair': f'forprime(p={floor},{ceiling},if(p%3==1,iferr(if(maxex(row,G,p),pairrow(row,G,p)),E,print("skip|",p,"|",E))));',
    }
    return run.gp(FILES, f'row={run.gp_row(r)};G={G};\n{shells[stage]}\nprint("done");', timeout)


def relative(raw):
    return [(int(row[2]), int(row[-2]), literal_eval(row[-1])) for row in raw if row[0] != 'skip']


def modular(raw, paired=False):
    return [(int(row[2]), int(row[3]), literal_eval(row[-1])) for row in raw if row[0] != 'skip']


def valuation_possible(rows):
    # Prime factors appearing in just one row cannot make rows contradict.
    support = Counter(q for _, g, hs in rows for q in set().union(*(set(factors(n)) for n in [g,*hs])))
    strip = lambda n: n if n == 1 else prod_factors({q:e for q,e in factors(n).items() if support[q] > 1})
    projected = [(p, strip(g), sorted(set(map(strip, hs)))) for p,g,hs in rows]
    return options(sorted(projected, key=lambda row: len(row[2])))


def prod_factors(fs):
    n = 1
    for p, e in fs.items():
        n *= p**e
    return n


def short_core(rows, possible):
    if possible(rows):
        return []
    core = list(rows)
    for row in rows[::-1]:
        remaining = [other for other in core if other != row]
        if not possible(remaining):
            core = remaining
    return [row[0] for row in core]


def modular_compatible(rows, project):
    """Arc consistency on common moduli. A rejection is sufficient for exclusion."""
    rows = [(p,m,set(values)) for p,m,values in rows]
    changed = True
    while changed:
        changed = False
        for i, (p, m, values) in enumerate(rows):
            if not values:
                return False
            for j, (_, n, others) in enumerate(rows):
                if i == j:
                    continue
                k = gcd(m,n)
                if k == 1:
                    continue
                reductions = {project(v,k) for v in others}
                surviving = {v for v in values if project(v,k) in reductions}
                if len(surviving) < len(values):
                    rows[i] = p,m,surviving
                    values = surviving
                    changed = True
    return True


def project_index(j, m):
    return min(j%m, (-j)%m)


def project_pair(v, m):
    return tuple(sorted(project_index(j,m) for j in v))


def mod_core(raw, paired=False):
    rows = [(p,m,[tuple(x) for x in values] if paired else values) for p,m,values in modular(raw)]
    return short_core(rows, lambda rs: modular_compatible(rs, project_pair if paired else project_index))


def combined_core(raw_one, raw_maximal):
    """Use valuation constraints when a relative index has a known modulus."""
    vrows = [(p,'order',g,hs) for p,g,hs in relative(raw_one)]
    mrows = [(p,'residue',ex,allowed) for p,ex,allowed in modular(raw_maximal)]

    def possible(rows):
        orders = [(factors(g), [factors(h) for h in hs]) for _,kind,g,hs in rows if kind=='order']
        residue_rows = []
        for p,kind,m,values in rows:
            if kind != 'residue':
                continue
            fs = factors(m)
            keep = []
            for j in values:
                js = factors(gcd(j,m))
                for g, hs in orders:
                    if not any(all((not (a:=g.get(q,0)) or js.get(q,0)>=k or js.get(q,0)>=a-h.get(q,0))
                                   and (not (b:=h.get(q,0)) or js.get(q,0)<=g.get(q,0)-b)
                                   for q,k in fs.items()) for h in hs):
                        break
                else:
                    keep.append(j)
            residue_rows.append((p,m,keep))
        return modular_compatible(residue_rows,project_index)

    return sorted(set(short_core(vrows+mrows, possible)))
