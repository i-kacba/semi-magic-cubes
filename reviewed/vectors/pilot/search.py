"""Bound the signed line, elliptic box, 3-isogeny cover and CM searches."""
from ast import literal_eval
from collections import defaultdict
from itertools import combinations
from math import gcd
from pathlib import Path
import run

ROOT = run.ROOT
SHORT = run.SHORT
LONG = run.LONG


def definitions():
    """Use the refereed functions with census-specific calls removed."""
    sources = [('witness', SHORT+'witness.gp', 'for(i=1,#data,getw'),
               ('cm', LONG+'cm.gp', 'for(i=0,2,if(cmsearch'),
               ('twist', LONG+'twist.gp', None)]
    for name, path, stop in sources:
        raw = (ROOT / path).read_text()
        if stop:
            raw = raw[:raw.index(stop)]
        (ROOT / (name+'_defs.gp')).write_text(raw)


def signed_lines(ds, limit):
    """Same discriminant calculation as line_search.py, indexed by d*v^6."""
    discriminants = {}
    for d in ds:
        v = 1
        while abs(d)*v**6 <= 9*limit**6:
            discriminants[d*v**6] = d
            v += 1
    signed = [a for a in range(-limit, limit+1) if a]
    result = defaultdict(list)
    terms = [(a, a**3) for a in signed]
    # Use an indexed discriminant dictionary, so there is no per-class triple scan.
    for (a, A), (b, B), (c, C) in combinations(terms, 3):
        d = discriminants.get((A+B-C)**2-4*A*B)
        if d is not None and gcd(a, b, c) == 1:
            result[d].append([a, b, c])
    return result


def cheap(r, lines, depth, upper, timeout):
    return run.gp(['witness_defs.gp', 'pointsearch.gp'],
                  f'cheappoints({run.gp_row(r)},{lines},{depth},{upper});\nprint("done");', timeout)


def cm(r, field, timeout):
    return run.gp(['cm_defs.gp'],
                  f'for(i=0,2,iferr(if(cmsearch({r["d"]},{field},i),break),E,print("cm_error|",i,"|",E)));\nprint("done");', timeout)


def cover_prepare(r, vectors, timeout):
    return run.gp([SHORT+'balanced.gp', 'pointsearch.gp'],
                  f'default(realprecision,60);row={run.gp_row(r)};C=coverreps(row,{vectors[0]});\n'
                  'print("reps|",C);prepare(row,C[1],C[2]);\nprint("done");', timeout)


def cover(r, timeout, sizes=(12,24)):
    reps = run.rows(r, 'covers')
    if not reps:
        return {'ok': False, 'reason': 'three-descent produced no unique nontrivial plus direction', 'cpu': 0, 'wall': 0, 'stdout': '', 'stderr': ''}
    rep = reps[0][2:4]
    job = cover_prepare(r, rep, timeout)
    if not job['ok']:
        return job
    prep = job['stdout'].splitlines()
    coeff = literal_eval(prep[1].split('|')[3])
    bases = literal_eval(prep[1].split('|')[2])
    coords = literal_eval(prep[0].split('|')[1])
    max_coeff = max(abs(z) for f in coeff for v in f for z in v)
    data = ' '.join(map(str, [int(r['d']), int(r['direction']), *(z for f in coeff for v in f for z in v)]))
    searches = []
    for size in sizes:
        if 125*max_coeff*size**3 >= 2**63:
            job['stderr'] += 'Coefficient bound would overflow the copied C++ search.\n'
            break
        with run.tempfile.TemporaryFile(mode='w+', dir=ROOT) as stream:
            stream.write(data+'\n')
            stream.seek(0)
            result = run.execute([str(ROOT/'cubicbox'), str(size), '63'], timeout, stdin=stream)
        searches.append(result)
        if not result['stdout'].strip() or result['returncode'] != 0:
            continue
        hit = list(map(int, result['stdout'].strip().split()))
        if len(hit) != 10:
            raise RuntimeError(f'unexpected cover output {hit}')
        xyz = [[sum(hit[1+3*j+i]*bases[j][i][k] for i in range(3)) for k in range(3)] for j in range(3)]
        exact = run.gp([LONG+'cubepoints.gp'],
                       f'covertrace({run.gp_row(r)},{coords+xyz});\nprint("done");', timeout)
        searches.append(exact)
        if exact['ok']:
            job['stdout'] += '\n'+exact['stdout']
            break
    job['attempts'] = searches
    job['wall'] += sum(x['wall'] for x in searches)
    job['cpu'] = (job['cpu'] or 0) + sum(x['cpu'] or 0 for x in searches)
    return job


def points(r, phases):
    result = []
    for phase in phases:
        for fields in run.rows(r, phase):
            if fields[0] in ('point', 'cm', 'cover'):
                point = fields[-1]
                if point not in result:
                    result.append(point)
    return result


def cm_extra(r, fielddisc, timeout):
    return run.gp(['cm_defs.gp', 'cm_extra.gp'],
                  f'cmextra({run.gp_row(r)},{fielddisc},18);\nprint("done");',timeout)


def simon(r, upper, timeout):
    lib = Path(run.GP).resolve().parents[2] / 'sage/ext_data/pari/simon'
    assert (lib/'ell.gp').is_file(), lib
    return run.gp([str(lib/'ellcommon.gp'),str(lib/'ell.gp'),'pointsearch.gp','simon_points.gp'],
                  f'setrand(67123);simonpoints({run.gp_row(r)},{upper});\nprint("done");',timeout)


def bitsearch(r, timeout, size=48):
    previous=run.rows(r,'cover')
    if len(previous)<2:
        return {'ok':False,'reason':'no unique cover prepared','cpu':0,'wall':0,'stdout':'','stderr':''}
    reps=literal_eval(previous[0][1])
    bases,coeff=map(literal_eval,previous[1][2:4])
    max_coeff=max(abs(z) for f in coeff for v in f for z in v)
    if 40000*max_coeff*size**3>=2**63:
        return {'ok':False,'reason':'coefficient bound for the copied signed C++ arithmetic','cpu':0,'wall':0,'stdout':'','stderr':''}
    prep=run.gp(['bitsearch.gp'],f'coverplaces({run.gp_row(r)},{reps[1]});\nprint("done");',timeout)
    if not prep['ok'] or len(prep['stdout'].splitlines())<10:
        return prep
    data=' '.join(map(str,[int(r['d']),int(r['direction']),*(z for f in coeff for v in f for z in v)]))
    with run.tempfile.TemporaryDirectory(dir=ROOT) as folder:
        placefile=Path(folder)/'places.txt'
        placefile.write_text(prep['stdout']+'\n')
        with run.tempfile.TemporaryFile(mode='w+',dir=ROOT) as stream:
            stream.write(data+'\n')
            stream.seek(0)
            result=run.execute([str(ROOT/'bitbox'),str(size),'0','1'],timeout,cwd=folder,stdin=stream)
    # Each complete output line has already passed all finite-place tests.
    candidates=[]
    for line in result['stdout'].splitlines(keepends=True):
        if not line.endswith('\n'):
            continue
        hit=list(map(int,line.split()))
        assert len(hit)==6,hit
        xyz=[[sum(hit[3*j+i]*bases[2*j][i][k] for i in range(3)) for k in range(3)] for j in range(2)]
        candidates.append(xyz)
    exact=run.gp([LONG+'cubepoints.gp','bitsearch.gp'],
                 f'checkcover({run.gp_row(r)},{reps},{candidates[:1000]});\nprint("done");',timeout)
    return {**exact, 'preparation':prep,'finite_search':result,'candidates':len(candidates),
            'cpu':sum(x['cpu'] or 0 for x in (prep,result,exact)),
            'wall':sum(x['wall'] for x in (prep,result,exact))}
