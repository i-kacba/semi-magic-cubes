"""Exact rank-one physical packet sieve. Standard Python; run with -B."""
from fractions import Fraction as F
from math import gcd, isqrt
from pathlib import Path
import csv
import sys

HERE = Path(__file__).resolve().parent
V = HERE.parent
H = 407251  # upper bound on the sum of three half-abscissa canonical heights

def neg(P, p=None):
    if P is None: return None
    x, y = P
    return x, (-y if p is None else -y % p)

def add(P, Q, p=None):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x == z and (y+w == 0 if p is None else (y+w)%p == 0): return None
    num, den=(3*x*x, 2*y) if P==Q else (w-y, z-x)
    s = F(num,den) if p is None else (num * pow(den,-1,p)) % p
    X=s*s-x-z; Y=s*(x-X)-y
    return (X,Y) if p is None else (X%p,Y%p)

def mul(P,n,p=None):
    acc=None
    while n:
        if n&1: acc=add(acc,P,p)
        n >>= 1
        if n: P=add(P,P,p)
    return acc

def prime(n):
    return n>=2 and all(n%j for j in range(2,isqrt(n)+1))

def torsion(k):
    # On these rank-one input classes the only options are 1, 2, 3.
    pts=[None]
    for x in range(-16,17):
        if x**3==-k: pts.append((x,0))
    if k>0 and isqrt(k)**2==k: pts.extend([(0,isqrt(k)),(0,-isqrt(k))])
    assert len(pts) in (1,2,3) and k!=-432 and max(abs(k),1)<=3200
    return pts

def height_interval(P):
    # Milliheights; Voutier--Yabuta Thm 1.3 gives absolute error <2 at 8P.
    Q=mul(P,8); assert Q is not None
    x=F(Q[0]); bits=max(abs(x.numerator),x.denominator).bit_length()
    return ((346*(bits-1)-2000)//64,(347*bits+2000+63)//64)

def generator(d,G):
    k=16*d; tors=torsion(k)
    while True:
        lo,hi=height_interval(G); assert lo>0
        # If G has index >=2, a generator U has 1000*hhat(U) <= hi/4.
        # 0.5 h(x(U)) < hhat(U)+2. Bound exp(hi/2000+4) by a power of two.
        bits=(hi+8000+1383)//1384  # log 2 > .692
        cap=1<<bits
        smaller=None
        for B in range(1,isqrt(cap)+1):
            D=B*B; offset=k*D**3
            for A in range(-cap,cap+1):
                if gcd(A,B)!=1: continue
                y2=A**3+offset
                if y2<0: continue
                C=isqrt(y2)
                if C*C!=y2: continue
                U=(F(A,D),F(C,B**3))
                if U in tors: continue
                low,high=height_interval(U)
                if 4*low<=hi:
                    assert high<lo, (d,G,U,lo,hi,low,high)
                    smaller=U; break
            if smaller: break
        if not smaller: return G,tors,lo,hi,cap
        G=smaller

def reduce_point(P,p):
    if P is None: return None
    x,y=map(F,P)
    if x.denominator%p==0: return None
    return (x.numerator*pow(x.denominator,-1,p)%p,y.numerator*pow(y.denominator,-1,p)%p)

def field(G,k,tors,indices,p0):
    # Seek a field where every affine point we must test has a finite, nonzero Cayley value.
    # Enforce injectivity too, solely to simplify the product lookup.
    N=max(n for n,t in indices); p=p0+((1-p0)%2)
    while True:
        if p%8!=1 and prime(p) and pow(k%p,(p-1)//2,p)==1:
            s=pow(k%p,(p+1)//4,p) if p%4==3 else pow(k%p,(p+3)//8,p)
            if s*s%p!=k%p: s=s*pow(2,(p-1)//4,p)%p
            assert s*s%p==k%p
            g=reduce_point(G,p)
            multiples=[None]
            for _ in range(N): multiples.append(add(multiples[-1],g,p))
            T=[reduce_point(t,p) for t in tors]; values=[]
            for n,j in indices:
                Q=add(multiples[abs(n)] if n>0 else neg(multiples[-n],p),T[j],p)
                if Q is None or Q[0]==0: break
                y=Q[1]; values.append((y-s)*pow((y+s)%p,-1,p)%p)
            if len(values)==len(indices) and len(set(values))==len(indices): return p,values
        p+=2

def sieve(G,k,tors,N):
    indices=[(n,t) for n in range(-N,N+1) if n for t in range(len(tors))]
    p,values=field(G,k,tors,indices,1000000000)
    q,other=field(G,k,tors,indices,p+100000)
    inverses={pow(v,-1,p):i for i,v in enumerate(values)}
    first=0; last=[]
    for i,vi in enumerate(values):
        for j in range(i+1,len(values)):
            h=inverses.get(vi*values[j]%p,-1)
            if h<=j: continue
            first+=1
            if other[i]*other[j]%q*other[h]%q==1:
                last.append(tuple(indices[t] for t in (i,j,h)))
    return p,q,first,last

def main():
    table=list(csv.DictReader((V/'zeroaxis/sextic.csv').open()))
    given={}
    for line in (V/'shapes/points.tsv').read_text().splitlines():
        d,points,_=line.split('\t'); pair=points[2:].split(']')[0]
        if pair: given[int(d)]=tuple(F(s.strip()) for s in pair.split(','))
    out=csv.writer(sys.stdout,lineterminator='\n'); out.writerow(['d','Gx','Gy','torsion_order','lo_milliheight','hi_milliheight','saturation_naive_cap','max_abs_n','p','q','triples_mod_p','triples_mod_p_and_q'])
    for row in table:
        if row['unconditional']!='1' or row['rank']!='1': continue
        d=int(row['d'])
        if len(sys.argv)>1 and d not in map(int,sys.argv[1:]): continue
        G,tors,lo,hi,cap=generator(d,given[d]); x,y=G; assert y*y==x**3+16*d
        N=isqrt(H*1000//lo)
        p,q,first,last=sieve(G,16*d,tors,N)
        out.writerow([d,x,y,len(tors),lo,hi,cap,N,p,q,first,len(last)]); sys.stdout.flush()
        if last: print(d,last,file=sys.stderr)

if __name__=='__main__': main()
