"""Certify and classify good CM/ordinary primitive divisors throughout the packet range."""
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import csv
import os
import subprocess
import sys

HERE=Path(__file__).resolve().parent
S=1<<224

def enclose(a):
    a=F(a)*S
    return a.numerator//a.denominator, -((-a.numerator)//a.denominator)

def sub(a,b): return a[0]-b[1],a[1]-b[0]
def times(a,k): return a[0]*k,a[1]*k   # positive k
def mul(a,b):
    v=[s*t for s in a for t in b]
    return min(v)//S,-((-max(v))//S)
def div(a,b):
    assert b[0]*b[1]>0
    return (min(s*S//t for s in a for t in b),max(-((-s*S)//t) for s in a for t in b))

def arch_check(G,N):
    g=tuple(enclose(s) for s in G); points=[None,g]
    for n in range(2,N+1):
        x,y=points[n//2]; slope=div(times(mul(x,x),3),times(y,2))
        X=sub(mul(slope,slope),times(x,2)); Y=sub(mul(slope,sub(x,X)),y)
        if n%2:
            x,y=X,Y; X0,Y0=g
            slope=div(sub(y,Y0),sub(x,X0))
            X=sub(sub(mul(slope,slope),x),X0); Y=sub(mul(slope,sub(x,X)),y)
        points.append((X,Y))
    return max(abs(v) for x,y in points[1:] for v in x).bit_length()-224

def factors(n):
    p=2; result=[]
    while p*p<=n:
        if n%p==0:
            result.append(p)
            while n%p==0: n//=p
        p+=1
    if n>1: result.append(n)
    return result

def positive_mass(n,lo):
    # A vertex for each Eisenstein prime over a rational prime dividing n.
    primes=factors(n); vertices=[]; overlaps=[]
    for l in primes:
        if l==3: vertices.append(3)
        elif l%3==2: vertices.append(l*l)
        else: vertices.extend((l,l)); overlaps.append(l)
        if l!=primes[0]: overlaps.append(l*primes[0])
    mass=1-sum(F(1,q) for q in vertices)
    if mass*n*n*lo>1000*(33+3*len(vertices)): return True
    assert len(overlaps)==len(vertices)-1
    mass+=sum(F(1,m*m) for m in overlaps)
    return mass*n*n*lo>1000*(8+28*len(vertices))

def gp(program):
    with TemporaryDirectory(dir=HERE) as tmp:
        path=Path(tmp)/'run.gp'; path.write_text('default(nbthreads,1);\n'+program+'\nquit\n')
        out=subprocess.run([os.environ['GP'],'-fq',str(path)],stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,check=True)
        if out.stderr: raise RuntimeError(out.stderr)
        return out.stdout.splitlines()

def support(d,G,indices):
    k=16*d; P=f'[{G[0]},{G[1]}]'; targets=','.join(map(str,indices))
    code=(HERE/'support.gp').read_text()
    return [tuple(map(int,s.split(','))) for s in gp(code+f'\nscan({k},{P},[{targets}]);')]

def bad_orders(d,G,N):
    code=(HERE/'bad.gp').read_text()
    answer=[line.split(',') for line in gp(code+f'\nrow({d},[{G[0]},{G[1]}],{N});')]
    assert {int(p) for _,p,r in answer}==set(factors(abs(6*d)))
    assert all(int(r)>0 for _,p,r in answer)  # all first indices reverified exactly in GP
    return {int(p):int(r) for _,p,r in answer}

def main():
    table=list(csv.DictReader((HERE/'certificates.csv').open()))
    out=csv.writer(sys.stdout,lineterminator='\n');out.writerow(['d','max_abs_n','arch_abscissa_max_bits','bad_prime_first_indices','by_height','by_exact_support','largest_exact_check','without_good_ordinary','without_good_CM'])
    for row in table:
        d=int(row['d'])
        if len(sys.argv)>1 and d not in map(int,sys.argv[1:]): continue
        G=tuple(F(row[x]) for x in ('Gx','Gy')); N=int(row['max_abs_n']); lo=int(row['lo_milliheight'])
        bits=arch_check(G,N); assert bits<=64
        bad=bad_orders(d,G,N)
        exact=[n for n in range(1,N+1) if n==1 or n in bad.values() or not positive_mass(n,lo)]
        checked=support(d,G,exact); assert [n for n,z,cm in checked]==exact
        missing=[n for n,z,cm in checked if not z]; cm=[n for n,z,cm in checked if not cm]
        out.writerow([d,N,bits,' '.join(f'{p}:{v}' for p,v in bad.items()),N-len(exact),len(exact),max(exact),' '.join(map(str,missing)),' '.join(map(str,cm))]);sys.stdout.flush()

if __name__=='__main__': main()
