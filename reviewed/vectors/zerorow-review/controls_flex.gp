\\ Referee check 3e: direct test of the "discriminant digit" criterion on rational lines that are forced
\\ to reduce to a flex tangent at p (triple collision).  For such a line with p-unit sextic class d' and
\\ p unramified in N', the criterion predicts: if the three leading logarithm digits of the line point P are
\\ distinct, then delta(P)/d' is a sixth power residue mod p.  Uses only flexallowed() from mysieve.gp
\\ (EDS logarithm) and, for comparison, the authors' formal()/flexok().
sixfree(D)={my(f=factor(abs(D)),r=sign(D));for(i=1,matsize(f)[1],r*=f[i,1]^(f[i,2]%6));r};
one(a,b,c,p)={my(A=a^3,B=b^3,C=c^3,D=(A+B-C)^2-4*A*B,d=sixfree(D),F=c^3*(x^3+1)-(a*x+b)^3);
  if(D==0 || d%p==0 || a==b || b==c || a==c || poldegree(F)<3 || !polisirreducible(F),return(0));
  my(g=polredabs(subst(F,x,y)));if(poldisc(g)%p==0,return(0));
  my(K=nfinit(g),r=Mod(nfroots(g,F)[1],g),s=-(a*r+b)/c,P=[-3*s/(r+1),(-9*(r-1)/(r+1)-1)/2],G=[4*P[1],8*P[2]+4]);
  my(fa=factormod(g,p),f=vecmax(apply(poldegree,fa[,1]~)),fl=flexallowed(d,g,K,G,p),theirs);
  \\ the authors' split/mixed routine needs a p-integral witness: translate by rational torsion (same logarithm)
  my(E0=ellinit([0,0,1,0,-7],K),T0=[Mod(3,g),Mod(4,g)],bad=(Q->denominator(content(concat(Vec(lift(Q[1])),Vec(lift(Q[2])))))%p==0));
  if(f<3 && bad(P),P=elladd(E0,P,T0);if(bad(P),P=elladd(E0,P,T0));if(bad(P),return(0)));
  \\ authors' test
  if(f==3,my(t=ffgen(Mod(1,p)*g,'a),L=ellinit([0,-432],t));theirs=iferr((formal(P,g,p,t,L)/d)^((p-1)/6)==1,EE,Str(EE)),
    my(t=ffgen(ffinit(p,f,'b),'c),rs=Vec(polrootsff(t^0*subst(g,y,x))),L=ellinit([0,-432],t));
    if(f==2,rs=concat(Vec(select(s->s^p==s,rs)),Vec(select(s->s^p!=s,rs))));
    theirs=iferr(flexok(d,g,apply(lift,P),p,t,rs,L),EE,Str(EE)));
  print([a,b,c],"|p=",p,"|v_p(D)=",valuation(D,p),"|d'=",d,"|type=",f,"|mine=",fl,"|authors=",theirs);
  [f,fl[1],type(fl[2])!="t_STR",theirs]};
tally(L,p)={my(r=iferr(one(L[1],L[2],L[3],p),EE,print("ERR ",L," ",p," ",EE);0));if(r,cnt[r[1]]++;if(r[3],det[r[1]]++);if(r[2]!=1 || r[4]!=1,bad++;print("VIOLATION ",L," ",p)))};
cnt=vector(3);det=vector(3);bad=0;
{foreach([7,13,19],p,
   my(z=lift(Mod(znprimroot(p^3),p^3)^(eulerphi(p^3)/3)),zs=[1,z,lift(Mod(z,p^3)^2)]);
   for(a=1,6,for(m=1,4,for(k=0,3,for(iz=1,3,
     my(b=lift(Mod(a*zs[iz],p^3))+k*p^3,c=m*p^2);
     if(gcd([a,b,c])==1,
       tally([a,b,c],p);tally([c,a,b],p);tally([b,c,a],p);tally([a,c,b],p)))))))}
print("triple-collision lines tested by residue type [split,mixed,inert]: ",cnt," with determined distinct digits: ",det," violations: ",bad);
quit
