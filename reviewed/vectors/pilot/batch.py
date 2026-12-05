"""Run resumable search and sieve stages after the certified field descents."""
import argparse
from ast import literal_eval
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import time
import run
import search
import sieve


def save(r, phase, result):
    path = run.result_file(r, phase)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(result)+'\n')
    tmp.replace(path)


def bounds(r):
    a, b = run.rows(r,'three'), run.rows(r,'two')
    return int(a[0][-2]) if a else None, int(b[0][-1]) if b else None


def upper_bound(r):
    a, b = bounds(r)
    if a is not None and b is not None:
        return min(a,b)
    fld = run.rows(r,'field')
    if fld and fld[0][-1]=='1' and a is not None:
        return a  # The original 2-descent only uses irreducible cubic algebras.
    return None


POINT_PHASES = ['cheap','cm','cover','simon','cm_extra','cover_extra','bitsearch']


def point_rank(r):
    points = search.points(r, POINT_PHASES)
    test = run.rows(r, 'ind') + run.rows(r,'ind_extra')
    return 2 if any(all(literal_eval(row[-1])) for row in test) else bool(points)


def independent(r, points, timeout):
    from itertools import combinations
    g = run.rows(r,'field')[0][2]
    script = [f'ind({r["d"]},{g},{a},{b},2);' for a,b in combinations(points,2)]
    return run.gp([run.LONG+'ind.gp'], '\n'.join([*script,'print("done");']), timeout)


def initial(r, args, lines):
    n = upper_bound(r)
    if not n:
        return
    d = int(r['d'])
    if not run.record(r,'cheap'):
        result = search.cheap(r,lines.get(d,[]),8,n,args.seconds)
        save(r,'cheap',result)


def deeper(r, args):
    n = upper_bound(r)
    if not n:
        return
    known = search.points(r,['cheap'])
    if n==1 and known:
        return
    d = int(r['d'])
    if d>0 and r['kind']=='S3' and n==1 and not run.record(r,'cm'):
        save(r,'cm',search.cm(r,run.rows(r,'field')[0][2],args.seconds))
    if d<0 and not run.record(r,'cover'):
        if not run.record(r,'covers'):
            run.work(r,'covers',args.seconds)
        save(r,'cover',search.cover(r,args.seconds))
    points = search.points(r,['cheap','cm','cover'])
    if n>=2 and len(points)>=2 and not run.record(r,'ind'):
        save(r,'ind',independent(r,points,args.seconds))


def extra(r, args):
    n = upper_bound(r)
    if not n or point_rank(r)>=min(n,2):
        return
    if int(r['d'])>0 and r['kind']=='S3' and not run.record(r,'cm_extra') and n==1:
        save(r,'cm_extra',search.cm_extra(r,run.rows(r,'field')[0][3],args.seconds))
    if r['a_E']!='1':
        return
    if int(r['d'])<0 and not run.record(r,'cover_extra'):
        save(r,'cover_extra',search.cover(r,args.seconds,(36,)))
    if n==1 and point_rank(r):
        return
    if n==1 and int(r['d'])<0 and not run.record(r,'bitsearch'):
        save(r,'bitsearch',search.bitsearch(r,args.seconds))
    if n==1 and point_rank(r):
        return
    if not run.record(r,'simon'):
        save(r,'simon',search.simon(r,n,min(args.seconds,8)))
    points = search.points(r,POINT_PHASES)
    if n>=2 and len(points)>=2 and not run.record(r,'ind_extra'):
        save(r,'ind_extra',independent(r,points,args.seconds))


def sieves(r, args):
    if upper_bound(r)!=1 or r['kind']!='S3':
        return
    points = search.points(r,POINT_PHASES)
    if not points:
        return
    # The proof allows any known nontorsion witness. Short division often raises its reduction order.
    if not run.record(r,'sat'):
        result = run.gp(['pointsearch.gp','sieve.gp'],
                        f'satone({run.gp_row(r)},{points[0]});\nprint("done");',args.seconds)
        save(r,'sat',result)
    G = search.points(r,['sat'])[0] if search.points(r,['sat']) else points[0]
    if not run.record(r,'one') and not run.record(r,'one_small'):
        save(r,'one_small',sieve.do(r,G,'one',43,args.seconds))
    if sieve.short_core(sieve.relative(run.rows(r,'one_small')),sieve.valuation_possible):
        return
    if not run.record(r,'one'):
        save(r,'one',sieve.do(r,G,'one',103,args.seconds,floor=47))
    orders = run.rows(r,'one_small') + run.rows(r,'one')
    core = sieve.short_core(sieve.relative(orders),sieve.valuation_possible)
    if core:
        return
    if not run.record(r,'maximal'):
        save(r,'maximal',sieve.do(r,G,'maximal',args.prime,args.seconds))
    if sieve.combined_core(orders,run.rows(r,'maximal')) or r['a_E']!='1':
        return
    if not run.record(r,'pair'):
        save(r,'pair',sieve.do(r,G,'pair',args.prime,args.seconds))


def main():
    p=argparse.ArgumentParser()
    p.add_argument('stage',choices=['cheap','deep','extra','sieve'])
    p.add_argument('--lo',type=int,default=200)
    p.add_argument('--hi',type=int,default=1000)
    p.add_argument('--seconds',type=int,default=25)
    p.add_argument('--workers',type=int,choices=[1,2,3],default=2)
    p.add_argument('--prime',type=int,default=5000)
    selection=p.add_mutually_exclusive_group()
    selection.add_argument('--forced',action='store_true')
    selection.add_argument('--non-forced',action='store_true')
    args=p.parse_args()
    rows=[r for r in run.data() if args.lo < abs(int(r['d'])) <= args.hi and (not args.forced or r['a_E']=='1')
          and (not args.non_forced or r['a_E']!='1')]
    if args.stage=='cheap':
        t,c=time.monotonic(),time.process_time()
        lines=search.signed_lines({int(r['d']) for r in rows if upper_bound(r)},110)
        print(f'signed lines {sum(map(len,lines.values()))} in {len(lines)} classes, CPU {time.process_time()-c:.3f}s, wall {time.monotonic()-t:.3f}s',flush=True)
        process=lambda r: initial(r,args,lines)
    elif args.stage=='deep':
        process=lambda r: deeper(r,args)
    elif args.stage=='extra':
        process=lambda r: extra(r,args)
    else:
        process=lambda r: sieves(r,args)
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        list(pool.map(process,rows))
    print(f'{args.stage}: {len(rows)} directions in {args.lo} < |d| <= {args.hi}',flush=True)


if __name__=='__main__':
    main()
