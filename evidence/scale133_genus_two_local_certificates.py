"""Generate untrusted witnesses for the Lean finite-field and elliptic group certificates."""
from itertools import product
from math import gcd
from pathlib import Path
import json

H,K=152551,8727992
PRIMES=((571,96),(1213,384),(1321,1344),(1741,576),(3517,1152))
DIR=Path(__file__).parent

def packed(xs,bits):
    return sum(x << (bits*i) for i,x in enumerate(xs))

def certificate(p,e):
    bits=p.bit_length()
    k=4*(K-H)*pow(H,-1,p)%p
    sq=[0]*p
    cb=[0]*p
    for i in range(p):
        sq[i*i%p]=i
        cb[i**3%p]=i
    def add(P,Q):
        if P is None: return Q
        if Q is None: return P
        x,y=P; z,t=Q
        if x==z:
            if (y+t)%p==0: return None
            m=(3*x*x+18*x-6*k)*pow(2*y,-1,p)%p
        else: m=(y-t)*pow(x-z,-1,p)%p
        a=(m*m-9-x-z)%p
        return (a,(m*(x-a)-y)%p)
    def orbit(P):
        out=[None]; Q=P
        while Q is not None:
            out.append(Q); Q=add(P,Q)
        return out
    points=[None]
    for x in range(p):
        f=(x**3+(3*x-k)**2)%p; y=sq[f]
        if y*y%p==f:
            points.append((x,y))
            if y: points.append((x,-y%p))
    N=len(points);d=N//e
    G=next(P for P in points if len(orbit(P))==e); base=orbit(G); first=set(base)
    J=next(P for P in points if len(o:=orbit(P))==d and first.isdisjoint(o[1:]))
    T=add(G,J); assert G and T
    walk=[add(P,R) for R in orbit(J) for P in base]
    idx={P:i for i,P in enumerate(walk)}
    assert len(idx)==len(walk)==N
    backwards=[0]*(2*p)
    for i,P in enumerate(walk):
        if P:
            x,y=P;backwards[2*x+(2*y>p)]=i
    sc=64//gcd(64,e); sd=4//gcd(4,d)
    def tag(P):
        i=idx[P]; return ((i%e)*sc%64,(i//e)*sd%4)
    def addtag(i,j,A,B):
        return tuple((i*a+j*b)%m for a,b,m in zip(A,B,(64,4)))
    def image(mark,t):
        if mark is None: return (0,k)
        if mark=='pole': return (0,-k%p)
        s,u=mark
        if (u+t)%p==0:return None
        h=2*s+H-u**3
        v=pow(u+t,-1,p)
        return (k*t*u*v*v%p,k*h*v**3%p)
    taus=[t for t in range(p) if t**3%p==H%p][:2]
    assert len(taus)==2
    def pair(mark): return tuple(tag(image(mark,t)) for t in taus)
    def key(v):return (v[0][0]+64*v[0][1])+256*(v[1][0]+64*v[1][1])
    A=(24**3%p,660*pow(103,-1,p)%p)
    B=(115**3*pow(27,-1,p)%p,20470*pow(1857,-1,p)%p)
    marks={None}
    zeta=next(t for t in range(2,p) if t**3%p==1)
    for s in range(p):
        if any(cb[t%p]**3%p!=t%p for t in (s,s+H,s+K)):continue
        if (s+K)%p==0:marks.add('pole');continue
        u=cb[s*(s+H)*pow(s+K,-1,p)%p]
        for j in range(3):marks.add((s,u));u=u*zeta%p
    rows={}
    for m in marks: rows.setdefault(key(pair(m)),set()).add(m)
    mask=sum(1<<q for q in rows)
    tagA=pair(A);tagB=pair(B)
    def ok(i,j):return key(tuple(addtag(i,j,a,b) for a,b in zip(tagA,tagB))) in rows
    coeffs={(i,j) for i,j in product(range(64),repeat=2) if ok(i,j)}
    locks=[rows[key(pair(m))]=={m} for m in (None,A,B)]
    fields=dict(k=k,period=e,size=N,wordBits=bits,scale1=sc,scale2=sd,
                walkCode=packed([0 if P is None else 1+P[0]*p+P[1] for P in walk],2*bits+1),
                indexCode=packed(backwards,bits+1),squareCode=packed(sq,bits),
                gx=G[0],gy=G[1],tx=T[0],ty=T[1])
    data=dict(cubeCode=packed(cb,bits),zeta=zeta,tau1=taus[0],tau2=taus[1],allow=mask,
              lockO=locks[0],lockA=locks[1],lockB=locks[2],tagA=tagA,tagB=tagB)
    return fields,data,coeffs

def literal(v):
    if isinstance(v,bool):return 'true' if v else 'false'
    if isinstance(v,int):return hex(v) if v.bit_length()>64 else str(v)
    return '('+', '.join(map(literal,v))+')'

def stop():
    for f in (DIR/'../beat.json',DIR/'lease-beat.json'):
        assert json.loads(f.read_text())['ok']

def write_large_prime(p, fields, out):
    """Split expensive decidable checks into independently checked blocks."""
    name=f"Scale133GenusTwoLocal{p}"
    var=f"sieve{p}"
    cut=out.index(f"theorem valid{p} : {var}.Valid := by")
    end=["", "end OMA.SemiMagicCubes.Scale133Local", ""]
    def save(suffix, lines):
        stop()
        (DIR/(name+suffix+".lean")).write_text("\n".join(lines))
    save("Data", out[:cut]+[
        "theorem every_extend (f : ℕ → Bool) (n m : ℕ) (s : every f n=true)",
        "    (t : every (fun i => f (n+i)) m=true) : every f (n+m)=true := by",
        "  induction m with",
        "  | zero => exact s",
        "  | succ m ih =>",
        "    obtain ⟨h,r⟩ := Bool.and_eq_true_iff.mp t",
        "    exact Bool.and_eq_true_iff.mpr ⟨h,ih r⟩","","#print axioms every_extend"]+end)
    families={
        "Cover":[("squareTest",p),("coverTest",p)],
        "Walk":[("walkTest",fields["size"]-1)],
        "Shift":[("shiftTest",fields["size"])],
        "Rows":[("cubeTest",p),("rowTest",p)]}
    for family, tests in families.items():
        body=[f"import {name}Data","","namespace OMA.SemiMagicCubes.Scale133Local","",
              "set_option maxRecDepth 100000","set_option maxHeartbeats 0",""]
        for test,total in tests:
            start=0
            prev="(by rfl)"
            while start<total:
                n=min(192,total-start)
                end_n=start+n
                local=f"checked{p}_{test}_{end_n}"
                scope="private " if end_n<total else ""
                body += [f"{scope}theorem {local} : every {var}.{test} {end_n}=true :=",
                         f"  every_extend {var}.{test} {start} {n} {prev} (by decide +kernel)",""]
                start=end_n
                prev=local
            body += [f"#print axioms {prev}",""]
        save(family,body+end)
    c=out[cut:]
    start=c.index("    · decide +kernel",c.index("      · right; decide +kernel")+1)
    groups=families["Cover"]+families["Walk"]+families["Shift"]
    c[start:start+4]=[f"    · exact checked{p}_{t}_{n}" for t,n in groups]
    first=c.index("  · decide +kernel")
    c[first+8:first+10]=[f"  · exact checked{p}_{t}_{n}" for t,n in families["Rows"]]
    save("",[f"import {name}{family}" for family in families]+["","namespace OMA.SemiMagicCubes.Scale133Local",""]+c)

def write_prime(p,fields,sieve):
    converted={'scale1':'scale₁','scale2':'scale₂','tau1':'tau₁','tau2':'tau₂'}
    def rows(values,indent):
        return [indent+converted.get(k,k)+' := '+literal(v) for k,v in values.items()]
    name='sieve'+str(p)
    out=['import Scale133GenusTwoLocalRows','',
         '/-! Generated witnesses and kernel checks for the prime '+str(p)+'. -/','',
         'namespace OMA.SemiMagicCubes.Scale133Local','',
         'set_option maxRecDepth 100000','set_option maxHeartbeats 0','',
         f'instance : Fact (Nat.Prime {p}) := ⟨by decide +kernel⟩','',
         f'def {name} : Sieve {p} where','  toTable := {']
    out+=rows(fields,'    ');out+=['  }'];out+=rows(sieve,'  ')
    out+=['',f'theorem valid{p} : {name}.Valid := by','  constructor',
          '  · constructor','    · decide +kernel','    · decide +kernel']
    for _ in range(2):
        out+=['    · rw [WeierstrassCurve.Affine.nonsingular_iff]',
              '      constructor','      · rw [WeierstrassCurve.Affine.equation_iff]; decide +kernel',
              '      · right; decide +kernel']
    out+=['    · decide +kernel']*4+['  · decide +kernel']*10
    out+=['',f'#print axioms valid{p}','','end OMA.SemiMagicCubes.Scale133Local','']
    if p==3517:
        return write_large_prime(p,fields,out)
    stop()
    (DIR/f'Scale133GenusTwoLocal{p}.lean').write_text('\n'.join(out))

if __name__=='__main__':
    stop()
    sets={}
    for p,e in PRIMES:
        fields,sieve,cs=certificate(p,e);sets[p]=cs
        write_prime(p,fields,sieve)
        print(p,'pairs',len(cs),'locks',[(k,v) for k,v in sieve.items() if k.startswith('lock')])
    for ps in ((571,1213),(571,1741),(571,1321,1741),(571,1213,1741)):
        c=set.intersection(*(sets[p] for p in ps))
        print(ps,len(c),sorted(c) if len(c)<=12 else '')


