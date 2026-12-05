/* For each of the 800 genuine lines take its actual cubic point as the witness. */
checkline(v,p)={
 my(a=v[5],b=v[6],c=v[7],D=(a^3+b^3-c^3)^2-4*a^3*b^3,
 f=c^3*(x^3+1)-(a*x+b)^3,n=a*b^2*c,T=b^3*(a^3+c^3)-(a^3-c^3)^2);
 my(red=polredabs(f,1),g=subst(red[1],x,y),r=Mod(subst(lift(red[2]),x,y),g),s=-(a*r+b)/c,
 G=[-3*s/(r+1),(-9*(r-1)/(r+1)-1)/2]);
 my(t0=((c^3-a^3)*r-a^2*b)/c);
 if(t0^3-3*n*t0-T || !polisirreducible(f) || r^3+s^3+1 || !ellisoncurve(ellinit([0,0,1,0,-7],nfinit(g)),G),error("line control"));
 if(!polisirreducible(Mod(1,p)*g),
   if(poldisc(g)%p==0 || denominator(content(concat(Vec(lift(G[1])),Vec(lift(G[2])))))%p==0,return(0));
   my(f=if(matsize(factor(Mod(1,p)*g))[1]==3,1,2),t=ffgen(ffinit(p,f,'b),'c),rs=Vec(polrootsff(t^0*subst(g,y,x))),L=ellinit([0,-432],t),TT=[12*t^0,36*t^0]);
   my(P=apply(r->[4*subst(lift(G[1]),y,r),8*subst(lift(G[2]),y,r)+4],rs),eq=(P[1]==P[2])+(P[2]==P[3])+(P[3]==P[1]));
   my(unit=D/p^valuation(D,p),e=valuation(D,p)-6*valuation(gcd([a,b,c]),p));
   my(W=apply(Q->elladd(L,ellmul(L,Q,6),TT),P),h=ord3(L,P,TT),h6=ord3(L,W,TT));
   if(!comp3(L,W,P,TT,h6,h) || h6!=h/gcd(h,6),error("tuple index"));
   if(eq==3 && e%6==0 && !flexok(unit,g,apply(lift,G),p,t,rs,L),error("tuple flex"));
   if(!eq && (!allowd(P,unit,p,1) || e),error("tuple regular"));
   if(!eq && f==1 && h==ellgroup(L)[1],if(!setsearch(allowedindices(L,P,TT,unit,p,1,h,h),1%h),error("maximal-index control"));maxchecks++);
   return(if(eq==3,5,if(eq==1,4,3)))
 );
 my(t=ffgen(Mod(1,p)*subst(g,y,'t),'a),L=ellinit([0,-432],t),delta=formal(G,g,p,t,L));
 my(e=valuation(D,p)-6*valuation(gcd([a,b,c]),p));
 if(e,if(e%6 || (delta/(D/p^valuation(D,p)))^((p-1)/6)!=1,error("collision control"));return(2));
 my(h=gcd([a,b,c]),raw=[a/h,b/h,c/h],v0=select(x->x%p!=0,raw)[1],u=raw/v0);
 my(Q=if(valuation(content(lift(G[1])),p)<0,[0],[4*redff(G[1],t),8*redff(G[2],t)+4]),TT=[12*t^0,36*t^0]);
 if(Q==[0] || Q[1]^p==Q[1] && Q[2]^p==Q[2],error("regular control"));
 my(W=elladd(L,ellmul(L,Q,6),TT),ord=quotord(L,Q,TT));
 if(!compat(L,W,Q,TT) || quotord(L,W,TT)!=ord/gcd(ord,6),error("relative index control"));
 if(!setsearch(regular(D/h^6,p,t,L,W,TT)[3],ord),error("regular line omitted"));1
};
counts=matrix(2,6);maxchecks=0;
for(i=1,#inputs,for(j=1,2,my(k=checkline(inputs[i],[7,13][j]));counts[j,k+1]++));
print("800 lines; columns: skipped, regular inert, singular inert, regular split/mixed, double split/mixed, triple split/mixed. Rows 7,13: ",counts);
print("Regular maximal-exponent split checks: ",maxchecks);
quit
