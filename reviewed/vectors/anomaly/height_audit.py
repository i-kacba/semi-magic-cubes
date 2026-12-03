"""Remove exact logarithmic dependencies and test LLL candidates across precision."""
import json
import math
import sys
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction

from residues import primes
from tables import csvout, read


def triangle(matrix):
    return [v for i,row in enumerate(matrix) for v in row[i:]]


def prime_powers(n):
    v = {}
    for p in list(primes(n)):
        e = 0
        while n%p == 0:
            e += 1
            n //= p
        v[p] = e
    return v


def independent(columns):
    pivots = {}
    inds = []
    for i, col in enumerate(columns):
        v = {p:Fraction(e) for p,e in col.items() if p>1 and e}
        while v:
            p = min(v)
            a = v[p]
            if p not in pivots:
                pivots[p] = {q:e/a for q,e in v.items()}
                inds.append(i)
                break
            for q,e in pivots[p].items():
                t = v.get(q,0) - a*e
                if t:
                    v[q] = t
                else:
                    v.pop(q,None)
    return inds


def setup(grids, A):
    result = {}
    log_rels = Counter()
    for g in grids:
        id = g['id']
        roots = [r for r in sum(g['roots'],[]) if r is not None]
        factors = [dict(A[id][4]),dict(A[id][6]),*(prime_powers(x) for x in roots)]
        inds = independent(factors)
        log_rels[10-len(inds)] += 1
        result[id] = ([abs(g['D']),g['S'],*roots],factors,inds)
    print('exact log dependence dimensions',log_rels)
    return result


def generate(z, meta):
    with open('height_refit.gp','w') as f:
        print('default(nbthreads,1); default(realprecision,100);',file=f)
        print('refit(id,n,v) = print([id,n,lindep(v,if(n==45,30,65)),lindep(v[1..15],if(n==45,30,65))]);',file=f)
        for (id,n), row in sorted(z.items()):
            v,_,inds = meta[id]
            h = ','.join(map(str,triangle(row[5])))
            logs = ','.join(f'log({v[i]})' for i in inds)
            print(f'refit({id},{n},[{h},{logs}]);',file=f)
        print('quit;',file=f)


def inner(v,w):
    return sum(a*b for a,b in zip(v,w))


def residual(coeff, v):
    width = max(map(abs,coeff))
    return abs(inner(coeff,v))/width


def evaluate(raw_h, meta, z, refits):
    with localcontext() as ctx:
        ctx.prec = 100
        stable = Counter()
        forced = Counter()
        largest = Counter()
        numerical = []
        signal = []
        for g in (row for row in raw_h if isinstance(row[0],int) and row[1] == 90):
            id,n,det,sres,mres,hh,rr,H,sign = g
            values, fact, inds = meta[id]
            logs = [Decimal(a).ln() for a in values]
            base = triangle(hh)
            for vec,label in zip(z[id,n][3:],('joint','logs','height_D_S')):
                this = base + (logs if label=='joint' else logs[:2]) if label!='logs' else logs
                log_offset = 0 if label=='logs' else 15
                ex = Counter()
                for coeff, f in zip(vec[log_offset:],fact):
                    for p,e in f.items():
                        ex[p] += coeff*e if p>1 else 0
                forced[label] += not any(vec[:log_offset]) and not any(ex.values())
            candidates = []
            for j,label in [(2,'joint_independent_logs'),(3,'height_only')]:
                low,high = [refits[id,prec][j] for prec in (45,90)]
                stable[label] += low==high or low==[-a for a in high]
                v = base+[logs[i] for i in inds] if j==2 else base
                a,b = residual(low,v),residual(high,v)
                largest[label] = max(largest[label], max(map(abs,high)))
                candidates.append([str(a),str(b),max(map(abs,low)),max(map(abs,high))])
                if a<Decimal('1e-55') and max(map(abs,low))<10000:
                    signal.append((id,label,str(a),low))
            numerical.append([id,str(det),str(sres),str(mres),*sum(candidates,[])])
        csvout('height_audit.csv',
               'id scaled_det known_self_height_error known_cross_height_error joint45_retested joint90_residue joint45_max_coeff joint90_max_coeff height45_retested height90_residue height45_max_coeff height90_max_coeff',
               numerical)
        print('Gram scaled determinant min,max', min(Decimal(r[1]) for r in numerical),max(Decimal(r[1]) for r in numerical))
        print('maximum errors isogeny self,cross',max(Decimal(r[2]) for r in numerical),max(Decimal(r[3]) for r in numerical))
        print('exact unreduced log-only vectors returned at high precision',forced)
        print('stable sign-normalized precision candidates',stable, 'max high coefficients',largest)
        print('precision candidates with residual < 1e-55, coefficient max < 10000',signal)
        for k in (4,5,8,9):
            print('retested residual col',k,'min',min(Decimal(r[k]) for r in numerical),'max',max(Decimal(r[k]) for r in numerical))


def main():
    raw_h = read('heights.raw')
    A = {r[0]:r for r in read('arithmetic.raw')}
    grids = json.load(open('grids.json'))
    meta = setup(grids,A)
    h, ll = {}, {}
    for r in raw_h:
        if isinstance(r[0],int):
            h[r[0],r[1]] = r
        else:
            assert r[0]=='lll'
            ll[r[1],r[2]] = r
    assert len(h)==len(ll)==454
    if len(sys.argv)>1:
        generate(h,meta)
        return
    refits = {(r[0],r[1]):r for r in read('height_refit.raw')}
    assert len(refits)==454
    evaluate(raw_h,meta,ll,refits)


if __name__ == '__main__':
    main()
