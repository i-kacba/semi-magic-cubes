"""Index residue representatives by actual branch pattern, fibre degree and phase orbits."""
import gzip
from pathlib import Path
from kummer_models import parse_seed, dictionary, PERMS
from kummer_degree import degree
from kummer_phases import components


def packed(col, perm):
    return sum(col[i]*3**j for j,i in enumerate(perm))


def pattern(Q,kind):
    exps = [q[0] for q in Q]
    if kind == 1:
        exps = [(a,b,b) for a,b in exps]
    if kind == 2:
        exps = [e*3 for e in exps]
    cols = list(zip(*exps))
    triples = [tuple(packed(col,perm) for col in cols) for perm in PERMS]
    if kind == 0:
        triples = [tuple(sorted(t)) for t in triples]
    return min(triples)


if __name__ == '__main__':
    folder = Path(__file__).parent
    with gzip.open(folder/'kummer_patterns.tsv.gz','rt') as patterns:
        allowed = {tuple(map(int,t[:6])) for l in patterns if l[0].isdigit()
                   for t in [l.split()] if t[6]=='1'}
    print('# ID p D kind r | unordered branch columns | generic fibre degree | prime-field component orbits')
    for i,l in enumerate((folder/'kummer_residues.txt').read_text().splitlines()):
        if not l.startswith('seed '):
            continue
        (p,d,k,r,_,_),g = parse_seed(l)
        assert i == int(l.split('# ID ')[1])
        Q = [dictionary(p,d,k)[f] for f in g]
        abc = pattern(Q,k)
        assert (k,d%3,r,*abc) in allowed
        phases = components(g,p,d,k)[0] if p==7 else 1
        print(i,p,d,k,r,'|',*abc,'|',degree(g,p),'|',phases,flush=True)
