"""Generate bounded one-thread PARI experiments for number fields and heights."""
import itertools as it
import json
import math
import random
import sys
from pathlib import Path


def gp(v):
    if isinstance(v, (tuple, list)):
        return '[' + ','.join(map(gp, v)) + ']'
    return str(v)


def valuation(n, p):
    i = 0
    while n % p == 0:
        i += 1
        n //= p
    return i


def matched(d, rng):
    # Enough extra unit digits for the 2-adic square and 3-adic cube classes.
    modulus = 2**(valuation(d, 2)+3) * 3**(valuation(d, 3)+2) * 7 * 13 * 19
    k = (abs(d)//5)//modulus
    assert k
    step = rng.randrange(1, 2*k+1)-k
    step = step-1 if step <= 0 else step
    return d + modulus*step


COMMON = 'default(nbthreads, 1); default(parisizemax, 384000000);'
ARITHMETIC = r'''
markclasses(b, d, k, marks) = {
  my(nf = b.nf, result = List(), isc = b.cyc);
  for(i = 1, #marks,
    my(u = marks[i][1]/4, L = marks[i][2]/4, t = (L+k*Mod(x, b.pol))/2,
       f = factor(u), J = matid(2), power = 1, K = idealhnf(nf, t));
    for(j = 1, matsize(f)[1],
      my(pp = idealprimedec(nf, f[j,1]));
      for(l = 1, #pp,
        my(v = idealval(nf, K, pp[l]));
        if(v % 3, power = 0);
        if(v\3, J = idealmul(nf, J, idealpow(nf, pp[l], v\3)));
      );
    );
    my(e = if(power, Vec(bnfisprincipal(b, J, 0)), []));
    if(power,
      if(idealpow(nf, J, 3) != K, error("invalid ideal cube root"));
      for(j = 1, #isc, if((3*e[j])%isc[j], error("invalid class order")));
    );
    listput(result, [power, e]);
  );
  Vec(result)
};
fielddata(d, k, marks) = {
  if(d == 1, return([[], []]));
  my(b = bnfinit(x^2-d), cl = if(#marks, markclasses(b,d,k,marks), []));
  [b.cyc, cl]
};
run(a) = {
  my(id=a[1], d=a[2], m=a[3], s=a[4], roots=a[5], lines=a[6], z=a[7], kind=a[8],
     fd=iferr(alarm(3, factor(d)), E, []), fm=[], fs=[], cl1=[], cl2=[], h=[], eo=[], ee=[]);
  if(m,
    fm=factor(m); fs=factor(s);
    if(type(fd)=="t_MAT",
      my(pp=Set(concat([2], concat(select(p->p>1,Vec(fd[,1])), concat(Vec(fm[,1]), Vec(fs[,1]))))));
      for(i=1,#roots, pp=setunion(pp,Set(Vec(factor(roots[i])[,1]))));
      h=vector(#lines+1,j,
        my(n = if(j==1,s,s*lines[j-1]));
        select(p->hilbert(d,n,p)==-1, pp)
      );
    );
  );
  my(et=ellinit([0,16*d]));
  eo=iferr(alarm(2,ellrootno(et)),E,["timeout_or_error"]);
  if(kind,ee=iferr(alarm(1,ellrank(et)[1..2]),E,["timeout_or_error"]));
  print([id,d,m,s,fd,fm,fs,h,eo,ee]);
};
'''
CLASSES = r'''
bounded(s, code) = {
  my(a=iferr(alarm(s,code()),E,["timeout_or_error"]));
  if(type(a)=="t_ERROR",["timeout_or_error"],a)
};
classrun(id, d0, k, z) = {
  my(d1=core(-3*d0));
  my(cl1=bounded(1, ()->fielddata(d0,k,z)));
  my(cl2=bounded(1, ()->fielddata(d1,0,[])));
  print([id,d0,d1,cl1,cl2]);
};
compare(id,d0,k,modulus,steps,z) = {
  my(other=0);
  for(j=1,#steps,
    my(c=d0+modulus*steps[j]);
    if(issquarefree(c), other = c; break)
  );
  classrun(id,d0,k,z);
  if(other,classrun(-id,other,k,[]));
};
'''
HEIGHT = r'''
tri(M) = concat(vector(matsize(M)[1], i, vector(matsize(M)[2]-i+1, j, M[i,i+j-1])));
heights(a,n) = {
  my(id=a[1],d=a[2],s=a[3],z=a[4],r=a[5],rv=a[6],tv=a[7], E=ellinit([0,16*d]), F=ellinit([0,-432*d]),
      zz=ellheightmatrix(E,z), rr=ellheightmatrix(F,r), images=vector(2), trans=vector(2));
  for(i=1,2,
    my(x0=r[i][1],y0=r[i][2],K=16*d);
    images[i]=[(x0^3-108*K)/(9*x0^2),y0*(x0^3+216*K)/(27*x0^3)];
    trans[i]=elladd(E,elladd(E,z[tv[i][1]],z[tv[i][2]]),z[tv[i][3]]);
    if(images[i]!=trans[i],error("isogeny identity"));
  );
  my(H=ellheightmatrix(E,concat(z,images)), scale=log(abs(d)), SB=abs(matdet(zz)/scale^5),
     mres=vecmax(vector(2,i,abs(3*rr[i,i]-H[5+i,5+i]))),
     mixres=abs(3*rr[1,2]-H[6,7]));
  print([id, n, SB, mres, mixres, zz, rr, H, detsign(zz)]);
  my(b=[scale,log(s)], logs=concat(b,apply(log,rv)), basis=concat(tri(zz),logs),
     precision=if(n==45,30,65));
  print(["lll",id,n,lindep(basis,precision),lindep(logs,precision),lindep(concat(tri(zz),b),precision)]);
};
'''


def generate():
    data = json.loads(Path('grids.json').read_text())
    ids = {g['id'] for g in sorted(data,key=lambda g: abs(g['D']))[:15]}
    rng = random.Random(20261202)
    with open('arithmetic.gp', 'w') as f:
        print(COMMON, ARITHMETIC, file=f)
        for g in data:
            roots = [r for r in sum(g['roots'], []) if r is not None]
            print('run(' + gp([g['id'], g['D'], g['m'], g['S'], roots, g['lines'], list(g['Z'].values()), int(g['id'] in ids)]) + ');', file=f)
            print('run(' + gp([-g['id'], matched(g['D'],rng), 0, 0, [], [], [], int(g['id'] in ids)]) + ');', file=f)
        print('quit;', file=f)
    with open('heights.gp', 'w') as f:
        print(COMMON, HEIGHT, file=f)
        print('detsign(m)=sign(matdet(m));', file=f)
        for n in (45, 90):
            print(f'default(realprecision,{n});', file=f)
            for g in data:
                rv = [r for r in sum(g['roots'], []) if r is not None]
                z = list(g['Z'])
                trans = [[1+z.index(str(j)+p[j]) for j in range(3)] for p in g['R']]
                print('iferr(heights(' + gp([g['id'],g['D'],g['S'],list(g['Z'].values()),list(g['R'].values()),rv,trans]) +
                      f',{n}), E, print(["error",{g["id"]},{n},Str(E)]));', file=f)
        print('quit;', file=f)


def generate_classes():
    from tables import read

    data = {g['id']:g for g in json.loads(Path('grids.json').read_text())}
    cores = {}
    for row in read('arithmetic.raw'):
        if row[0] > 0 and row[4]:
            cores[row[0]] = math.prod(p for p, e in row[4] if e % 2)
    rng = random.Random(333)
    with open('classes.gp', 'w') as f:
        print(COMMON, ARITHMETIC[:ARITHMETIC.index('run(a)')], CLASSES, file=f)
        for id, d0 in sorted(cores.items(), key=lambda item: abs(item[1])):
            if abs(d0) >= 10**43:
                continue
            g = data[id]
            k = math.isqrt(g['D']//d0)
            modulus = 8*27*7*13*19 * math.prod(p for p in (7,13,19) if d0 % p == 0)
            limit = (abs(d0)//5)//modulus
            assert k*k*d0 == g['D'] and limit
            steps = rng.sample(range(-limit,limit), min(64,2*limit)) if limit < 10**17 else [
                rng.randrange(-limit,limit) for _ in range(64)]
            steps = [t for t in steps if t]
            print('compare(' + ','.join(map(gp, [id,d0,k,modulus,steps,list(g['Z'].values())])) + ');',file=f)
        print('quit;', file=f)


def generate_mirrored():
    from tables import read

    data = {g['id']:g for g in json.loads(Path('grids.json').read_text())}
    with open('mirrored_ideals.gp','w') as f:
        print(COMMON, ARITHMETIC[:ARITHMETIC.index('run(a)')].replace(
            'marks[i][1]/4, L = marks[i][2]/4, t = (L+k*Mod(x, b.pol))/2',
            'marks[i][1], L = marks[i][2], t = L+k*Mod(x, b.pol)'), CLASSES, file=f)
        for id, d0, d1, cl, mirror in read('classes.raw'):
            if id<=0 or mirror[0]=='timeout_or_error':
                continue
            g=data[id]
            k=math.isqrt((-432*g['D'])//d1)
            assert k*k*d1==-432*g['D']
            print(f'print([{id},{d1},bounded(2, ()->fielddata({d1},{k},{gp(list(g["R"].values()))}))]);',file=f)
        print('quit;',file=f)


if __name__ == '__main__':
    if len(sys.argv)==1:
        generate()
    elif sys.argv[1]=="classes":
        generate_classes()
    else:
        generate_mirrored()
