\\ Referee check 3: an independently written version of the scale-free sieve of section 3.
\\ Differences from the authors' code (inert.gp, other.gp, log.gp, maximal.gp):
\\  * candidates are enumerated by ALL lines (a:b:c) in P^2(F_p), with no use of the S_3 symmetry and no
\\    normalisation a=1; the points come from the line, the discriminant from the line coefficients;
\\  * double and triple collisions are generated directly from the points of C(F_p);
\\  * the p-adic logarithm of the witness is computed with an elliptic divisibility sequence
\\    (division polynomials psi_n evaluated in (Z/p^k)[y]/(g)) at n = #C(F_{p^f}), one common n for
\\    all embeddings, instead of step-by-step chord additions with a separate order in each embedding.
\\ Model: E : Y^2 = X^3 - 432, rational torsion T = <(12,36)>, Fermat (r:s:z) -> (-12z/(r+s), -36(r-s)/(r+s)).
default(parisizemax,"2G");

tmul(E,V,n)=apply(P->ellmul(E,P,n),V);
tadd(E,V,W)=vector(#V,i,elladd(E,V[i],W[i]));
tsub(E,V,W)=vector(#V,i,ellsub(E,V[i],W[i]));
isdiagtors(V,T)={my(P=V[1]);for(i=2,#V,if(V[i]!=P,return(0)));P==[0] || P==T || P==[T[1],-T[2]]};
\\ order of the tuple V modulo the diagonal copy of T (|T|=3, so it is n or n/3)
qord(E,V,T)={my(n=lcm(apply(P->ellorder(E,P),V)));if(n%3==0 && isdiagtors(tmul(E,V,n/3),T),n/3,n)};
\\ <V,G> cyclic modulo diag(T)  <=>  for every prime l the subgroups of order l^min(v_l(h),v_l(g)) agree
cyccompat(E,V,h,G,g,T)={my(fa=factor(gcd(h,g)));
  for(i=1,matsize(fa)[1],my(q=fa[i,1]^fa[i,2],A=tmul(E,V,h/q),B=tmul(E,G,g/q),C=B,ok=0);
    for(j=1,q-1,if(isdiagtors(tsub(E,A,C),T),ok=1;break);C=tadd(E,C,B));
    if(!ok,return(0)));
  1};
tow(F)=if(F[1]+F[2]==0,[0],[-12*F[3]/(F[1]+F[2]),-36*(F[1]-F[2])/(F[1]+F[2])]);

\\ ---------------- p-adic logarithm digits of a point via an elliptic divisibility sequence
ringinv(a,g,pk)={my(b=lift(1/Mod(centerlift(lift(a)),g)),dn=denominator(content(b)));
  if(gcd(dn,pk)!=1,error("non-unit"));Mod(Mod(1,pk)*b,Mod(1,pk)*g)};
edsblock(V,inv2,bit)={my(o=(i->V[i+4]),od=(i->o(i+2)*o(i)^3-o(i-1)*o(i+1)^3),ev=(i->o(i)*(o(i+2)*o(i-1)^2-o(i-2)*o(i+1)^2)*inv2));
  if(bit,[ev(-1),od(-1),ev(0),od(0),ev(1),od(1),ev(2),od(2)],[od(-2),ev(-1),od(-1),ev(0),od(0),ev(1),od(1),ev(2)])};
\\ z([n]P) = -X/Y of [n]P in (Z/p^k)[y]/(g), P=[X,Y] with Y a unit above p
zmult(P,g,p,k,n)={my(pk=p^k,R=(a->Mod(Mod(1,pk)*lift(a),Mod(1,pk)*g)),X=R(P[1]),Y=R(P[2]));
  my(inv2=ringinv(2*Y,g,pk),W2=2*Y,W3=3*X^4-5184*X,W4=4*Y*(X^6-8640*X^3-1492992),W5=W4*W2^3-W3^3);
  my(V=[-W2,-1+0*X,0*X,1+0*X,W2,W3,W4,W5],b=binary(n));
  for(i=2,#b,V=edsblock(V,inv2,b[i]));
  my(psi=V[4],phi=X*psi^2-V[5]*V[3],num=V[6]*V[3]^2-V[2]*V[5]^2);
  -4*Y*phi*psi*ringinv(num,g,pk)};
\\ Decide whether a triple collision at a flex is compatible with the sextic class d.
\\ Returns [allowed, delta or text].  K=nfinit(g), G a nontorsion point of E(K) (short model).
flexallowed(d,g,K,G,p,k=8)={
  my(EK=ellinit([0,-432],K),TK=[Mod(12,g),Mod(36,g)],cands=[G,elladd(EK,G,TK),ellsub(EK,G,TK)],P=0,gp_=Mod(1,p)*g);
  cands=concat(cands,apply(Q->ellmul(EK,Q,2),cands));
  for(i=1,#cands,my(Q=cands[i]);if(#Q<2,next);
    if(denominator(content(concat(Vec(lift(Q[1])),Vec(lift(Q[2])))))%p==0,next);
    if(poldegree(gcd(Mod(1,p)*lift(Q[2]),gp_))>0,next);
    P=Q;break);
  if(!P,return([1,"no usable multiple"]));
  my(fa=factormod(g,p),degs=fa[,1]~,f=vecmax(apply(poldegree,degs)),n=ellcard(ellinit([0,-432],ffgen([p,f]))));
  my(z=lift(lift(zmult(P,g,p,k,n))),c);
  if(f==3,
    my(e=valuation(content(z),p));if(e<1,error("not in the formal group"));if(e>=k,return([1,"depth beyond precision"]));
    my(t=ffgen(gp_,'a),c1=subst(z/p^e,y,t));c=[c1,c1^p,c1^(p^2)];
    if(c[1]+c[2]+c[3]!=0 || c[1]==c[2],error("trace"));
  ,f==1,
    my(rs=polrootspadic(g,p,k),zs=apply(r->subst(z,y,r)+O(p^k),rs),es=apply(a->valuation(a,p),zs),e=vecmin(es));
    if(e<1,error("not in the formal group"));if(e>=k,return([1,"depth beyond precision"]));
    c=vector(3,i,if(es[i]==e,Mod(lift(zs[i]/p^e),p),Mod(0,p)));
    if(vecsum(c)!=0,error("trace"));
  ,
    my(fp=factorpadic(g,p,k)[,1]~,lin=select(h->poldegree(h)==1,fp)[1],qu=select(h->poldegree(h)==2,fp)[1]);
    my(r=-polcoef(lin,0),z1=subst(z,y,r)+O(p^k),zq=(z*(1+O(p^k)))%qu,e1=valuation(z1,p),e2=min(valuation(polcoef(zq,0),p),valuation(polcoef(zq,1),p)),e=min(e1,e2));
    if(e<1,error("not in the formal group"));if(e>=k,return([1,"depth beyond precision"]));
    my(u=ffgen(Mod(1,p)*lift(qu),'u),c2=if(e2==e,lift(polcoef(zq,0)/p^e)+lift(polcoef(zq,1)/p^e)*u,0*u));
    c=[if(e1==e,lift(z1/p^e),0)*u^0,c2,c2^p];
    if(vecsum(c)!=0,error("trace"));
  );
  if(#Set(c)<3,return([1,"digits not distinct"]));
  my(delta=-((c[1]-c[2])*(c[2]-c[3])*(c[3]-c[1]))^2/27);
  [(delta/d)^((p-1)/6)==1,delta]};

\\ ---------------- the sieve row at one prime
\\ returns [type f, flex flag, g, sorted list of possible orders h, number of admissible separable lines]
sieverow(d,g0,Gw,p)={
  my(g=polredabs(g0),K=nfinit(g));
  if(p%3!=1 || d%p==0 || poldisc(g)%p==0,return("skip"));
  my(G=[4*Gw[1],8*Gw[2]+4],fa=factormod(g,p),f=vecmax(apply(poldegree,fa[,1]~)));
  my(dn=denominator(content(concat(Vec(lift(G[1])),Vec(lift(G[2]))))));
  if(f<3 && dn%p==0,return("skip"));
  my(t=if(f==3,ffgen(Mod(1,p)*g,'a),ffgen([p,f],'a)),E=ellinit([0,-432],t),T=[12*t^0,36*t^0],one=t^0);
  my(rs=if(f==3,[t],polrootsmod(g,t)));
  if(f==2,rs=concat(select(s->s^p==s,rs),select(s->s^p!=s,rs)));
  my(GG=if(f==3 && dn%p==0,[[0]],apply(s->[subst(lift(G[1]),y,s),subst(lift(G[2]),y,s)],rs)));
  for(i=1,#GG,if(!ellisoncurve(E,GG[i]),error("witness reduction")));
  my(gord=qord(E,GG,T),fl=flexallowed(d,g,K,G,p),orders=[],nlines=0,hh);
  my(chk=(V->my(h=qord(E,V,T));if(cyccompat(E,V,h,GG,gord,T),h,0)));
  \\ separable lines
  my(lines=List());
  for(b=0,p-1,for(c=0,p-1,listput(lines,[1,b,c])));for(c=0,p-1,listput(lines,[0,1,c]));listput(lines,[0,0,1]);
  for(i=1,#lines,my(l=lines[i]*Mod(1,p),A=l[1]^3,B=l[2]^3,C=l[3]^3,D=(A+B-C)^2-4*A*B);
    if(D==0 || (D/d)^((p-1)/6)!=1,next);
    my(U,V);
    if(l[3]!=0,U=[l[3],0,-l[1]];V=[0,l[3],-l[2]],l[2]!=0,U=[l[2],-l[1],0];V=[0,0,1],U=[0,1,0];V=[0,0,1]);
    my(fl3=sum(j=1,3,(x*U[j]+V[j])^3),pts=List(),rat=List(),nonrat=List());
    if(poldegree(fl3)<2,error("degree"));
    if(f==3,
      if(poldegree(fl3)<3 || !polisirreducible(fl3),next);
      nlines++;
      my(ro=Vec(polrootsmod(lift(fl3),t)));if(#ro!=3,error("roots"));
      for(j=1,3,hh=chk([tow(vector(3,m,(ro[j]*lift(U[m])+lift(V[m]))*one))]);if(hh,orders=setunion(orders,[hh])));
    ,
      my(ro=Vec(polrootsmod(lift(fl3),t)));
      if(#ro+(poldegree(fl3)==2)!=3,next);
      my(P3=apply(r->tow(vector(3,m,(r*lift(U[m])+lift(V[m]))*one)),ro));
      if(poldegree(fl3)==2,P3=concat(P3,[tow(apply(z->lift(z)*one,U))]));
      for(j=1,3,if(!ellisoncurve(E,P3[j]),error("line point")));
      if(elladd(E,elladd(E,P3[1],P3[2]),P3[3])!=[0],error("collinear sum"));
      my(isr=apply(Q->#Q==1 || (Q[1]^p==Q[1] && Q[2]^p==Q[2]),P3),nr=vecsum(isr));
      if(f==1,
        if(nr!=3,next);
        nlines++;forperm(3,s,hh=chk([P3[s[1]],P3[s[2]],P3[s[3]]]);if(hh,orders=setunion(orders,[hh])));
      ,
        if(nr!=1,next);
        nlines++;my(R=select(j->isr[j],[1,2,3])[1],o=select(j->!isr[j],[1,2,3]));
        hh=chk([P3[R],P3[o[1]],P3[o[2]]]);if(hh,orders=setunion(orders,[hh]));hh=chk([P3[R],P3[o[2]],P3[o[1]]]);if(hh,orders=setunion(orders,[hh]));
      );
    );
  );
  \\ collisions: points of C(F_p)
  my(Cp=List([[0]]));
  for(xx=0,p-1,my(w=Mod(xx,p)^3-432);if(w==0,listput(Cp,[xx*one,0*one]),issquare(w),my(s=lift(sqrt(w)));listput(Cp,[xx*one,s*one]);listput(Cp,[xx*one,-s*one])));
  if(#Cp!=ellcard(ellinit([0,-432],ffgen([p,1]))),error("point count"));
  for(i=1,#Cp,my(Q=Cp[i],Q3=ellmul(E,Q,3));
    if(Q3==[0],
      if(fl[1],hh=chk(if(f==3,[Q],[Q,Q,Q]));if(hh,orders=setunion(orders,[hh]))),
      if(f==1,my(M=ellmul(E,Q,-2));hh=chk([Q,Q,M]);if(hh,orders=setunion(orders,[hh]));hh=chk([Q,M,Q]);if(hh,orders=setunion(orders,[hh]));hh=chk([M,Q,Q]);if(hh,orders=setunion(orders,[hh])));
      if(f==2,hh=chk([ellmul(E,Q,-2),Q,Q]);if(hh,orders=setunion(orders,[hh])));
    ));
  [f,fl[1],gord,orders,nlines]};
