\\ Referee: independent recomputation of the direction-2 argument for d=68 at 373 (and 463 as control).
\\ All 3N tuples jG+diag(tau) are listed (no sign or torsion reduction); the zero-class test is the cube test
\\ on (l+sqrt(68))/2 in F_p as well as the trace cubic; all six sixth-root scales are used.
default(nbthreads,1);
g=y^3-y^2+y-3;
fv(P)=if(#P==1,[1,-1,0],[36-P[2],36+P[2],-6*P[1]]);
cross(a,b)=[a[2]*b[3]-a[3]*b[2],a[3]*b[1]-a[1]*b[3],a[1]*b[2]-a[2]*b[1]];
dsc(a)={my(A=a[1]^3,B=a[2]^3,C=a[3]^3);(A+B-C)^2-4*A*B};
chk(p)={
  my(rs=polrootsmod(g,p),Ep=ellinit([0,-432],p),T=[[0],[Mod(12,p),Mod(36,p)],[Mod(12,p),Mod(-36,p)]]);
  if(#rs!=3,error("not split"));
  my(G=apply(r->[4*(r^2-r+1),8*(-r^2+r)+4],rs));
  for(i=1,3,if(!ellisoncurve(Ep,G[i]),error("point")));
  my(N=lcm(apply(Q->ellorder(Ep,Q),G)),ex=ellgroup(Ep)[1]);
  \\ order modulo diagonal torsion
  my(e=0);for(j=1,N,my(X=apply(Q->ellmul(Ep,Q,j),G));if(#Set(X)==1&&#select(t->t==X[1],T),e=j;break));
  my(s68=sqrt(Mod(68,p)),k6=polrootsmod(x^6-1,p));
  my(reg=Set(),nreg=0,rooted=0,rooted2=0,dbl=Set(),tri=Set(),badclass=0);
  for(j=0,N-1,my(X=apply(Q->ellmul(Ep,Q,j),G));
    if(elladd(Ep,elladd(Ep,X[1],X[2]),X[3])!=[0],next);
    for(ti=1,3,my(P=apply(Q->elladd(Ep,Q,T[ti]),X),ns=#Set(P));
      if(ns==1,tri=setunion(tri,[min(j%e,(e-j)%e)]);next);
      if(ns==2,dbl=setunion(dbl,[min(j%e,(e-j)%e)]);next);
      my(L=cross(fv(P[1]),fv(P[2])),D=dsc(L));
      \\ the third point must be on the line
      if(L*(fv(P[3])~)!=0,error("collinear"));
      if(D==0,error("regular line with D=0"));
      if(lift((68/D)^((p-1)/6))!=1,next);
      nreg++;reg=setunion(reg,[min(j%e,(e-j)%e)]);
      my(k0=polrootsmod(x^6-lift(68/D),p)[1]);
      for(q=1,6,my(a=L*k0*k6[q],c=apply(z->z^3,a));if(dsc(a)!=68,error("scale"));
        for(i=1,3,my(u=a[i%3+1]*a[(i+1)%3+1],l=2*c[i]-vecsum(c));
          if(l^2-4*u^3!=68,error("mark"));
          my(r1=#polrootsmod(x^3-3*lift(u)*x-lift(l),p)>0,w=(l+s68)/2,r2);
          if(w==0,w=(l-s68)/2);r2=(w^((p-1)/3)==1);
          if(r1!=r2,badclass++);rooted+=r1;rooted2+=r2))));
  print([p,"N",N,"order mod diag torsion",e,"exponent",ex,"regular tuples",nreg,"index residues up to sign",reg,"rooted arms (trace cubic)",rooted,"rooted arms (cube test)",rooted2,"disagreements",badclass,"double",dbl,"triple",tri]);
};
chk(373);chk(463);
\\ leading digits of the logarithm at 373 and the triple-collision test
{my(p=373,rs=polrootspadic(g,p,12),E=ellinit([0,-432]),Ep=ellinit([0,-432],p));
 my(G=apply(r->[4*(r^2-r+1),8*(-r^2+r)+4],rs),N=lcm(apply(P->ellorder(Ep,[Mod(truncate(P[1]),p),Mod(truncate(P[2]),p)]),G)));
 \\ method 1: z(N*G); method 2: reciprocal chord slope between (N+1)G and -G
 my(z1=apply(P->my(Q=ellmul(E,P,N));-Q[1]/Q[2],G));
 my(z2=apply(P->my(Q=ellmul(E,P,N+1));(Q[1]-P[1])/(Q[2]+P[2]),G));
 my(v=vecmin(apply(w->valuation(w,p),z1)),c1=apply(w->lift(Mod(truncate(w/p^v),p)),z1),c2=apply(w->lift(Mod(truncate(w/p^v),p)),z2));
 my(dl=Mod(-((c1[1]-c1[2])*(c1[2]-c1[3])*(c1[3]-c1[1]))^2,p)/(27*68));
 print([p,"depth",v,"digits z(NG)",c1,"digits from slope of (N+1)G,G",c2,"trace",(c1[1]+c1[2]+c1[3])%p,"sixth-power test of -V^2/(27*68)",lift(dl^((p-1)/6))]);}
quit
