/* Extract a small Cardano representative in a quadratic field. */
default(nbthreads,1);
default(parisizemax,"320M");
setrand(6712301);
parameters(d,f)={
  my(a=polcoef(f,2),b=polcoef(f,1),c=polcoef(f,0),A=(-2*a^3+9*a*b-27*c)/2,n=a^2-3*b);
  my(B);if(!issquare((A^2-n^3)/d,&B),error("quadratic character"));
  my(K=nfinit(y^2-d),alpha=Mod(A+B*y,K.pol),bas=nfalgtobasis(K,alpha),scale=1,fac=factor(content(bas)));
  for(i=1,matsize(fac)[1],scale*=fac[i,1]^(fac[i,2]\3));
  [A/scale^3,B/scale^3,n/scale^2]
};
params(row)={
  my(d=row[1],u=parameters(d,row[3]),v=parameters(d,polredabs(row[3])));
  if(abs(u[1])+sqrt(abs(d))*u[2]<abs(v[1])+sqrt(abs(d))*v[2],u,v)
};
tracepoint(row,par,P,plus)={
  my(d=row[1],A=par[1],B=par[2],n=par[3],g=polredabs(row[3]),K=nfinit(g));
  my(q=nfroots(K,x^3-3*n*x-2*A)[1],s=Mod(x,x^2-d),al=A+B*s,v=(q+2*B*s/(q^2-n))/2);
  if(v^3!=al,error("Cardano"));
  my(X=4*subst(lift(P[1]),y,s)/v^2,Y=8*subst(lift(P[2]),y,s)/al+4);
  if(plus,my(xx=(X^3+64)/X^2);Y=Y*(X^3-128)/X^3;X=xx);
  if(Y^2!=X^3-432,error("scaled point"));
  my(Xc=subst(lift(X),x,-s),Yc=subst(lift(Y),x,-s));
  if(X==Xc,error("exceptional slope"));
  my(m=(Y-Yc)/(X-Xc),xt=m^2-X-Xc,yt=m*(X-xt)-Y);
  if(poldegree(lift(xt),x)>0 || poldegree(lift(yt),x)>0,error("trace not fixed"));
  my(W=[polcoef(lift(xt),0,x)/4,(polcoef(lift(yt),0,x)-4)/8],E=ellinit([0,0,1,0,-7],K));
  if(!ellisoncurve(E,W) || ellmul(E,W,18)==[0],error("invalid trace"));
  apply(lift,W)
};
searchtwist(row,plus,lim)={
  my(d=row[1],K=bnfinit(y^2-d),par=params(row),a=Mod(par[1]+par[2]*y,K.pol),v=[0,0,a,0,if(plus,0,-7*a^2)]);
  DEBUGLEVEL_ell=0;LIM1=3;LIM3=lim;LIMTRIV=2;MAXPROB=25;LIMBIGPRIME=30;
  print("start|",d,"|",row[2],"|",plus,"|",par);
  my(out=bnfellrank(K,v));print("simon|",d,"|",plus,"|",out[1..2]);
  for(i=1,#out[3],my(P=out[3][i]);if(#P==2 && P[1]!=0,print("point|",d,"|",row[2],"|",plus,"|",apply(lift,P),"|",tracepoint(row,par,P,plus))));
};
