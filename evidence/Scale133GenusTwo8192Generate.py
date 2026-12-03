"""Generate the H1 lift, local saturation and marked-branch witnesses for five primes."""
from collections import defaultdict
from itertools import product
from math import isqrt
from pathlib import Path
import json
import sys

DIR=Path(__file__).resolve().parent
H,K=152551,8727992
PRIMES={16927:(128,512,33,1,16896),49297:(512,8192,3,2,24576),
        1999:(8192,8192,129,2,1032),4789:(8192,8192,75,1,4800),7393:(8192,8192,231,1,7392)}

def stop():
    for path in (DIR/'../beat.json',DIR/'lease-beat.json'):
        if not json.loads(path.read_text()).get('ok'): raise SystemExit('STOP')
    if (DIR/'STOP').exists() or (DIR/'../STOP').exists(): raise SystemExit('STOP')

def save(name,lines):
    stop()
    (DIR/(name+'.lean')).write_text('\n'.join(lines)+'\n')

def raw_code(P,p):
    return 0 if P is None else 1+p*P[0]+P[1]

def literal(P):
    return 'none' if P is None else f'some ({P[0]},{P[1]})'

def balanced(xs,tree,values=False):
    if not xs: return f'({tree}.empty)'
    i=len(xs)//2
    key,value=xs[i]
    if values: value=balanced(sorted(value.items()),'Search')
    return f'({tree}.node {key} {value} {balanced(xs[:i],tree,values)} {balanced(xs[i+1:],tree,values)})'

def packed(name,xs,width):
    leaves=[]
    for i in range(0,len(xs),128):
        chunk=xs[i:i+128]
        assert all(0<=v<2**width for v in chunk)
        leaves.append('(.leaf '+hex(sum(v<<(n*width) for n,v in enumerate(chunk)))+')')
    while len(leaves)&(len(leaves)-1): leaves.append('(.leaf 0)')
    decl=[]
    def combine(part):
        if len(part)==1:return part[0]
        body=f'(.fork {combine(part[::2])} {combine(part[1::2])})'
        if len(part)==8:
            label=f'{name}_{len(decl)}'
            decl.append(f'private def {label} : Blocks := {body}')
            return label
        return body
    body=combine(leaves)
    return decl+[f'private def {name} : Blocks := {body}']

def header(imports):
    return [*('import '+x for x in imports),'','namespace OMA.SemiMagicCubes.Scale133Local.High','',
            'set_option maxHeartbeats 0','set_option maxRecDepth 100000','set_option Elab.async false','']
END=['','end OMA.SemiMagicCubes.Scale133Local.High']

def check_every(f,total,label,step):
    body=[];prev='(by rfl)'
    for n in range(0,total,step):
        take=min(step,total-n)
        stop_at=n+take
        nm=label if stop_at==total else f'{label}_{stop_at}'
        scope='' if nm==label else 'private '
        body += [f'{scope}theorem {nm} : every ({f}) {stop_at}=true :=',
                 f'  block_extend ({f}) {n} {take} {prev} (by decide +kernel)','']
        prev=nm
    return body+[f'#print axioms {label}','']

def build(p,only_saturation=False):
    stop()
    L,M,h,d,e=PRIMES[p]
    k=4*(K-H)*pow(H,-1,p)%p
    width=p.bit_length()
    f=lambda x:(x**3+(3*x-k)**2)%p
    squares={y*y%p:y for y in range(p)}
    cubes={y**3%p:y for y in range(p)}
    ns=next(y for y in range(2,p) if y not in squares)
    zeta=next(y for y in range(2,p) if y**3%p==1)
    t1,t2,*_= [y for y in range(p) if y**3%p==H%p]
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P; z,t=Q
        if x==z:
            if (y+t)%p==0:return None
            m=(3*x*x+18*x-6*k)*pow(2*y,-1,p)%p
        else:m=(t-y)*pow(z-x,-1,p)%p
        r=(m*m-9-x-z)%p
        return r,(m*(x-r)-y)%p
    def mul(n,P):
        R=None
        while n:
            if n&1:R=add(R,P)
            P=add(P,P); n//=2
        return R
    def orbit(P):
        out=[None];R=P
        while R is not None:
            out.append(R);R=add(R,P)
        return out
    primes=[];rest=e
    for q in range(2,isqrt(e)+1):
        if rest%q==0:
            primes.append(q)
            while rest%q==0:rest//=q
    if rest>1:primes.append(rest)
    G=next((x,squares[f(x)]) for x in range(p) if f(x) in squares and
           mul(e,(x,squares[f(x)])) is None and
           all(mul(e//q,(x,squares[f(x)])) is not None for q in primes))
    cycle=orbit(G); assert len(cycle)==e
    J=None
    if d==2:
        forbidden=set(cycle)
        J=next((x,0) for x in range(p) if f(x)==0 and (x,0) not in forbidden)
    n=128 if p in (16927,49297) else max(n for n in range(1,isqrt(e)+1) if e%n==0)
    small=cycle[:n]; large=[add(j,P) for j in orbit(J) for P in cycle[::n]]
    assert len(large)*n==d*e
    lookup={}
    for b,P in enumerate(large):
        for i,Q in enumerate(small):
            R=add(P,Q)
            if R is not None:lookup[R[0]]=b*n+i
    inv_ns=pow(ns,-1,p)
    cover=[2*lookup[x]+1 if x in lookup else 2*squares[f(x)*inv_ns%p] for x in range(p)]
    A=(24**3%p,660*pow(103,-1,p)%p); B=(115**3*pow(27,-1,p)%p,20470*pow(1857,-1,p)%p)
    def value(m,t):
        if m is None:P=(0,k)
        elif m=='pole':P=(0,-k%p)
        else:
            s,u=m
            if (u+t)%p==0:P=None
            else:
                v=pow(u+t,-1,p)
                P=(k*t*u*v*v%p,k*(2*s+H-u**3)*v**3%p)
        return mul(h,P)
    anchors=[value(m,t) for t in (t1,t2) for m in (A,B)]
    rejected=defaultdict(dict)
    for a,b,tag in [(0,0,2),(1,0,3),(0,1,4)]:
        for i,j in product(range(M//L),repeat=2):
            x,y=a+L*i,b+L*j
            z=tag if i==j==0 else 1
            q=[raw_code(add(mul(x,anchors[r]),mul(y,anchors[r+1])),p) for r in (0,2)]
            old=rejected[q[0]].setdefault(q[1],z)
            assert old==z
    roots=[0]*p
    counts=[0]*5
    def validate(m):
        q,r=(raw_code(value(m,t),p) for t in (t1,t2))
        z=rejected.get(q,{}).get(r,0);counts[z]+=1
        assert z!=1 and (z!=2 or m is None) and (z!=3 or m==A) and (z!=4 or m==B),(p,m,z)
    validate(None)
    for s in range(p):
        if any(t%p not in cubes for t in (s,s+H,s+K)):continue
        if (s+K)%p==0:validate('pole');continue
        u=cubes[s*(s+H)*pow(s+K,-1,p)%p];roots[s]=u
        for j in range(3):validate((s,u));u=u*zeta%p
    name=f'Scale133GenusTwo8192P{p}'; D=f'D{p}'
    if p in (16927,49297):
        q=M//L
        corrections={}
        for i,j in product(range(q),repeat=2):
            pair=tuple(add(mul(L*i,anchors[r]),mul(L*j,anchors[r+1])) for r in (0,2))
            corrections[pair]=i+q*j
        digits=[]
        for P in small+large:
            target=mul(h*L,P)
            digits.extend([corrections[target,None],corrections[None,target]])
        sat=header([name+'Data','Scale133GenusTwo8192Saturation'])
        sat+=packed('axisDigits'+str(p),digits,8)+['']
        labs=[]
        for big,bound in [('false',len(small)),('true',len(large))]:
            for right in ('false','true'):
                label=f'axis{p}_{big}_{right}';labs.append(label)
                sat+=check_every(f'{D}.axisCheck axisDigits{p} {big} {right}',bound,label,16)
        sat += [f'theorem saturated{p} : {D}.Saturated axisDigits{p} where',
                '  exponent_pos := by decide +kernel',
                f'  recover := ⟨2,{(2*M-1)//h},by decide +kernel⟩',
                '  axes b r := by cases b <;> cases r; exacts ['+','.join(labs)+']',
                '',f'#print axioms saturated{p}']
        save(name+'Saturation',sat+END)
    if only_saturation:return
    body=header(['Scale133GenusTwo8192Split'])
    body+= [f'instance : Fact (Nat.Prime {p}) := ⟨by norm_num⟩','']
    for label,table,bits in [('small',[raw_code(P,p) for P in small],2*width+1),
                             ('large',[raw_code(P,p) for P in large],2*width+1),
                             ('cover',cover,width+2),('cubes',[int(s in cubes) for s in range(p)],1),
                             ('roots',roots,width)]:
        body+=packed(label+str(p),table,bits)+['']
    children={}
    for idx,(key,v) in enumerate(sorted(rejected.items())):
        vname=f'key{p}_{idx}';children[key]=vname
        body.append(f'private def {vname} : Search := '+balanced(sorted(v.items()),'Search'))
    body+=['',f'private def targets{p} : Pairs := '+balanced(sorted(children.items()),'Pairs'),'',
           f'def {D} : Place {p} where',
           f'  k := {k}',f'  modulus := {M}',f'  oddPart := {h}',f'  nonsquare := {ns}',
           f'  width := {width}',f'  smallCount := {len(small)}',f'  largeCount := {len(large)}',
           f'  small := small{p}',f'  large := large{p}',f'  coverage := cover{p}',
           f'  tau₁ := {t1}',f'  tau₂ := {t2}',f'  zeta := {zeta}',f'  lower := {L}',
           f'  cubes := cubes{p}',f'  roots := roots{p}',f'  pairs := targets{p}']
    body += [f'  {nm} := {literal(P)}' for nm,P in zip(('a₁','b₁','a₂','b₂'),anchors)]
    save(name+'Data',body+END)
    tasks=[('Tiles',[(D+'.tileTest false',n,'small'),(D+'.tileTest true',len(large),'large')],16),
           ('Cover',[(D+'.tileCover',p,'cover')],32),
           ('Cubes',[(D+'.cubeTest',p,'cubes')],256),
           ('Rows',[(D+'.rowTest',p,'rows')],32),
           ('Grid',[(D+'.grid',M//L,'grid')],1)]
    for suffix,tasks_,step in tasks:
        body=header([name+'Data'])
        spans={'Cover':1536,'Rows':1280,'Cubes':4096,'Grid':2 if M//L>=16 else 16}
        if p==49297:spans.update(Cover=8192,Rows=6144,Cubes=16384,Grid=8)
        if p in (1999,4789,7393):spans.update(Cover=8192,Rows=8192,Cubes=8192)
        if suffix in spans and len(tasks_)==1 and tasks_[0][1]>spans[suffix]:
            expr,sz,lab=tasks_[0]; span=spans[suffix]; imports=[]; aggregate=[]
            prev='(by rfl)'
            for start in range(0,sz,span):
                length=min(span,sz-start)
                sub=name+suffix+'Part'+str(start//span)
                label=lab+str(p)+'Part'+str(start//span)
                part=header([name+'Data'])+check_every(f'fun i => {expr} ({start}+i)',length,label,step)
                save(sub,part+END); imports.append(sub)
                nm=lab+str(p) if start+length==sz else lab+str(p)+'Through'+str(start+length)
                scope='' if start+length==sz else 'private '
                aggregate += [f'{scope}theorem {nm} : every ({expr}) {start+length}=true :=',
                              f'  block_extend ({expr}) {start} {length} {prev} {label}','']
                prev=nm
            body=header(imports)+aggregate+[f'#print axioms {prev}','']
        else:
            for expr,sz,lab in tasks_:body+=check_every(expr,sz,lab+str(p),step)
        save(name+suffix,body+END)
    body=header([name+s for s,_,_ in tasks])
    body+=[f'theorem valid{p} : {D}.Valid where',
           f'  atlas := ⟨by decide +kernel,by decide +kernel,small{p},large{p},cover{p}⟩',
           '  level := by decide +kernel','  model := by decide +kernel','  embedding := by decide +kernel',
           '  zeta := by decide +kernel','  anchors := by decide +kernel','  infinity := by decide +kernel',
           f'  cubes := cubes{p}',f'  rows := rows{p}',f'  grid := grid{p}','',f'#print axioms valid{p}']
    save(name,body+END)
    print(p,'base modulus',L,'new modulus',M,'pairs',3*(M//L)**2,'row marks by label',counts,
          'tiles',len(small),len(large),'covered abscissae',len(lookup),flush=True)

if __name__=='__main__':
    for p in (map(int,sys.argv[1:]) if sys.argv[1:] else PRIMES):build(p)
