"""Commutant on the reduced E6 representation at a geometrically Fermat surface."""
from itertools import product
from neighbours import kernel, rank, red

matchings = [((0,j),tuple(i for i in range(1,4) if i!=j)) for j in range(1,4)]
lines = [(m,a,b) for m in range(3) for a,b in product(range(3),repeat=2)]
def equations(line):
    m,a,b = line
    return [(u,v,k) for (u,v),k in zip(matchings[m],(a,b))]
def meet(x,y):
    # x_u/x_v = -omega^k. A connected component allows a nonzero
    # coordinate vector iff the ratios around every cycle multiply to one.
    edges = [[] for _ in range(4)]
    for u,v,k in equations(x)+equations(y):
        j = (3+2*k)%6
        edges[u].append((v,-j))
        edges[v].append((u,j))
    visited = {}
    for i in range(4):
        if i in visited:
            continue
        visited[i]=0
        ok = True
        pending=[i]
        while pending:
            u=pending.pop()
            for v,j in edges[u]:
                t=(visited[u]+j)%6
                if v not in visited:
                    visited[v]=t
                    pending.append(v)
                elif visited[v]!=t:
                    ok=False
        if ok:
            return True
    return False
def skew(lines_chosen,rest):
    if len(lines_chosen)==6:
        return lines_chosen
    for i,x in enumerate(rest):
        result=skew(lines_chosen+[x],[y for y in rest[i+1:] if not meet(x,y)])
        if result:
            return result
six=skew([],lines)
classes={}
for line in lines:
    if line in six:
        i=six.index(line)
        classes[line]=(0,*[int(j==i) for j in range(6)])
    else:
        cut=[meet(x,line) for x in six]
        assert sum(cut) in (2,5)
        classes[line]=(1 if sum(cut)==2 else 2,*[-int(a) for a in cut])
line01=next(line for line,c in classes.items() if c==(1,-1,-1,0,0,0,0))
def move(line,perm,phase):
    out=[]
    for u,v,k in equations(line):
        k+=phase[u]-phase[v]
        i,j=perm[u],perm[v]
        out.append((min(i,j),max(i,j),k%3 if i<j else -k%3))
    out.sort()
    return (matchings.index(tuple((i,j) for i,j,k in out)),out[0][2],out[1][2])
def action(c,perm,phase):
    def get(x):
        return classes[move(x,perm,phase)]
    exc=list(map(get,six))
    h=[a+b+d for a,b,d in zip(get(line01),*exc[:2])]
    v=[c[0]*h[j]+sum(c[i+1]*x[j] for i,x in enumerate(exc)) for j in range(7)]
    return red(v[0],v[1:])
def addcheck():
    src=[(1,0,0,0,0,0,-3)]+[(0,*[int(i==j)-int(i==5) for i in range(6)]) for j in range(4)]
    # Only the reduced Picard pairing is used. Each vector satisfies -3h-sum(e)=0 mod 3.
    gs=[]
    for perm in [(1,0,2,3),(1,2,3,0),(0,1,2,3)]:
        ph=(1,0,0,0) if perm==tuple(range(4)) else (0,0,0,0)
        cols=[action(c,perm,ph) for c in src]
        gs.append(list(zip(*cols)))
    eq=[]
    for g in gs:
        for i,j in product(range(5),repeat=2):
            eq.append([int(i==a)*g[b][j]-g[i][a]*int(b==j) for a,b in product(range(5),repeat=2)])
    comm=kernel(eq,25)
    trace=[sum(m[i*6] for i in range(5)) % 3 for m in comm]
    traceless=kernel([trace],len(comm))
    assert len(comm)==2 and len(traceless)==1
    m=[sum(a*v[j] for a,v in zip(traceless[0],comm))%3 for j in range(25)]
    rows=[m[i:i+5] for i in range(0,25,5)]
    assert rank(rows)==1 and all(sum(rows[i][k]*rows[k][j] for k in range(5))%3==0 for i,j in product(range(5),repeat=2))
    print("Flat Fermat commutant dimension 2; traceless generator has rank 1 and square zero.")
if __name__=="__main__":
    addcheck()
