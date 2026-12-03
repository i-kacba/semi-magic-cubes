/* Exact projective symmetries and a boundary phase translate of the quartic. */
a=Mod(y,3*y^2+3*y+2);
p0=86*x^4-52*x^3+54*x^2-8*x+1;
p1=55*x^4-60*x^3+5*x;
p2=(77*x^4+136*x^3-42*x^2-11*x+2)/3;
v0(b)=(40*b-23)*x^4+(-148*b-48)*x^3+(42*b-6)*x^2+(-16*b-4)*x+b;
v1(b)=(-110*b-22)*x^4+(32*b+35)*x^3+(-3*b-12)*x^2+(-b-2)*x+b+1;
v2(b)=(110*b+308/3)*x^4+(-32*b-149/3)*x^3+(3*b-2)*x^2+(b+10/3)*x-b-1/3;
P=[p0,v0(a),v0(-1-a),p1,v1(a),v1(-1-a),p2,v2(a),v2(-1-a)];
perm=[1,3,2,4,6,5,7,9,8];
for(i=1,9,if((1-10*x)^4*subst(P[i],x,(1-x)/(1-10*x))!=81*P[perm[i]],error("reflection")));
if(vecsum(apply(v->v^3,P))==0,error("zero total"));
colgap=P[2]^3-P[3]^3;
gf=(11*x^2-x-1)^4*(4*x^2-14*x+1)*(10*x^2-2*x+1);
if(colgap!=pollead(colgap,x)/pollead(gf,x)*gf,error("boundary factorization"));
R=vector(3,i,P[3*i-2]^3); Q=vector(3,i,P[1]^3-P[i]^3);
e2(z)=z[1]*z[2]+z[1]*z[3]+z[2]*z[3];
DD=(e2(Q)-e2(R))^2-4*(vecsum(R)-vecsum(Q))*(vecprod(R)-vecprod(Q));
dpol=lift(DD); fac=factor(dpol); print("D degree, factor degree/multiplicity ",[poldegree(dpol),vector(matsize(fac)[1],i,[poldegree(fac[i,1]),fac[i,2]])]);
six=prod(j=1,matsize(fac)[1],if(fac[j,2]==6,fac[j,1],1));if(six/pollead(six)!=x^2-x/11-1/11,error("six-points"));
e=Mod(y,y^2-5);r=(1+3*e)/22;rr=(1-3*e)/22;
dbl=prod(i=1,matsize(fac)[1],if(fac[i,2]==2,fac[i,1],1));
T=(x*rr-r)/(x-1); fl=(x-1)^12*subst(dbl,x,T);
if(select(j->polcoef(fl,j,x)!=0,vector(13,i,i-1))!=[0,6,12],error("rotation bound"));
th=Mod(y,y^4-4*y^2+64);five=(th+8/th)/2; neg=(th-8/th)/2; a=(-3+five*neg)/6;
r=(1+3*five)/22; rr=(1-3*five)/22; zzeta=(1+neg)/2;
P=[p0,v0(a),v0(-1-a),p1,v1(a),v1(-1-a),p2,v2(a),v2(-1-a)];
rot(k)={
  my(z=zzeta^k,u=z*(x-r),v=x-rr,T=(rr*u-r*v)/(u-v));
  my(B=vector(9,i,(u-v)^4*subst(P[i],x,T)),slot=vector(9),sc=vector(9));
  for(i=1,9,for(j=1,9,
    my(h=pollead(B[i],x)/pollead(P[j],x));
    if(B[i]==h*P[j],slot[i]=j;sc[i]=h;break)
  ));
  if(!vecprod(slot) || #Set(sc)!=1,error("rotation"));
  if(k==1 && slot!=[2,3,1,8,9,7,5,6,4],error("generator"));
  print(k," permutation ",slot)
};
for(k=0,5,rot(k));
om3=zzeta^2; nf=nfinit(y^4-4*y^2+64);
con(b,c,d)=3*c^2+3*d^2+2*c*d-2*b*(c+d);
cand=(11*x^2-x-1)*(4*x^2-14*x+1)*(10*x^2-2*x+1);
for(u=0,2,for(v=0,2,if(u||v,cand=lcm(cand,con(p0,om3^u*p1,om3^v*p2)))));
cand=cand/gcd(cand,deriv(cand,x)); FF=nffactor(nf,cand); Vreal=Set([]);
masks=List();
boundary_factor(f)={
  if((p0%f)==0,return());
  my(v=vector(9,i,lift(Mod(P[i],f)^3/Mod(p0,f)^3)),v0=apply(q->simplify(liftall(q)),v));
  if(vecmin(apply(q->type(q)=="t_INT" || type(q)=="t_FRAC",v0)),
    Vreal=setunion(Vreal,[v0]);
    my(mask=vector(9,i,-1));
    for(i=1,9,if(v0[i],
      my(q=sign(v0[i])*sqrtnint(abs(numerator(v0[i])),3)/sqrtnint(denominator(v0[i]),3));
      if(q^3!=v0[i],error("noncube"));
      for(k=0,2,if((om3^k*P[i]-q*p0)%f==0,mask[i]=k;break));
      if(mask[i]<0,error("missing phase"))
    ));
    listput(masks,[mask,v0]);
    return()
  );
  my(lin=sum(i=1,9,i^3*v[i]),g=polresultant(f,'z-lin,x));
  my(np=polresultant(y^4-4*y^2+64,liftpol(g),y));
  if(np==0 || poldegree(np,'z)<1 || polsturm(np)!=0,error("unresolved real root"))
};
for(j=1,matsize(FF)[1],boundary_factor(FF[j,1]));
print("real cube values ",Vreal);
real_tags(n)={
  my(tags=Set([]));
  for(j=1,#masks,
    my(v=masks[j][1]);
    if(vecmin(vector(8,i,v[1+i]<0 || v[1+i]==(n\3^(i-1))%3)),tags=setunion(tags,[masks[j][2]]))
  );
  tags
};
stats=vector(5);for(n=0,3^8-1,stats[1+#real_tags(n)]++);
if(stats!=[5097,1464,0,0,0],error("phase count"));
print("phase translates by 0 to 4 real points ",stats);
if(apply(p->hilbert(-1,-15,p),[0,2,3,5])!=[-1,1,-1,1],error("quaternion invariants"));
quit
