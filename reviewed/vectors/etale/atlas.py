"""Third jets on the cell chart, including transverse intersections at Fermat flexes."""
from random import Random
from jets import p,inv,pairs
from third_jets import ranks,on_cell_chart

def intersections(line):
    a,b,c=line
    pts=[]
    for t in range(p):
        z=-(a*t+b)*inv(c)%p
        if (t**3+1+z**3)%p==0:
            pts.append((t,1,z))
    if a==c:
        pts.append((1,0,p-1))
    if len(pts)!=3:
        return None
    pts.sort(key=lambda v:0 not in v)  # exercise a chart through a flex whenever possible
    chosen=[]
    for pt in pts[:2]:
        turn=next(k for k in range(3) if pt[(k+1)%3]*pt[(k+2)%3]%p)
        X,Y,Z=pt[turn:]+pt[:turn]
        chosen.append((X*inv(Y)%p,Z*inv(Y)%p,turn))
    return chosen

def test(data):
    h,r,s=data
    m=[[((h+i+j)*inv(h))%p for j in s] for i in r]
    val=[m[(1+i+2*j)%3][(i+j)%3] for i in range(3) for j in range(3)]
    if not all(val): return
    roots=[pow(x,67,p) for x in val]
    scale=inv(roots[0])
    roots=[scale*x%p for x in roots]
    points=[]
    for pair in pairs:
        pts=intersections([roots[i]*roots[j]%p for i,j in pair])
        if pts is None: return
        points.append(pts)
    iso=sum(any(t==0 for t,z,k in pts) for pts in points)
    return len(set(val)),iso,roots,points

def examples():
    rand=Random(892)
    got=set()
    for n in range(25000):
        r=[0,rand.randrange(1,p),rand.randrange(1,p)]
        s=[0,rand.randrange(1,p),rand.randrange(1,p)]
        h=rand.randrange(1,p)
        mode=n%7
        if mode==0: r[2]=r[1]; s[2]=s[1]
        if mode in (1,2): r[2]=r[1]
        if mode in (1,3): s[1]=r[1]
        if mode==4: s=r[:]
        if mode==5:
            # m01*m10=m02*m20, solved for h.
            den=(s[1]+r[1]-s[2]-r[2])%p
            if not den: continue
            h=(s[2]*r[2]-s[1]*r[1])*inv(den)%p
        if not h: continue
        ans=test((h,r,s))
        if ans is None: continue
        k,iso,roots,points=ans
        if k not in range(4,10) or (k==9 and not iso) or k in got: continue
        _,rr=ranks(roots,points,on_cell_chart)
        print('distinct, flex lines, h,r,s, fourth rank:',k,iso,h,r,s,rr[-1][1])
        assert rr[-1][1]==35
        got.add(k)
        if len(got)==6: break
    assert got==set(range(4,10))

if __name__=='__main__':
    examples()
