/* Inert-prime test on a cubic Fermat field of rational Mordell-Weil rank one. */
truncNF(a,g,p,k)=Mod(centerlift(lift(a)*Mod(1,p^k)),g);
redff(a,t)=subst(lift(a),y,t);
formal(G,g,p,t,L)={
 my(X=4*G[1],Y=8*G[2]+4,k=7,val=valuation(content(lift(X)),p),z);
 if(val<0,z=-X/Y,
   X=truncNF(X,g,p,k);Y=truncNF(Y,g,p,k);
   my(R=[redff(X,t),redff(Y,t)],n=ellorder(L,R),s,xk,yk,nx);
   if(n==2,z=2*Y/(3*X^2),
     s=truncNF(3*X^2/(2*Y),g,p,k);xk=truncNF(s^2-2*X,g,p,k);yk=truncNF(s*(X-xk)-Y,g,p,k);
     for(j=3,n-1,s=truncNF((yk-Y)/(xk-X),g,p,k);nx=truncNF(s^2-xk-X,g,p,k);yk=truncNF(s*(X-nx)-Y,g,p,k);xk=nx);
     z=(xk-X)/(yk-Y);
   );
 );
 my(e=valuation(content(lift(z)),p));if(e<1 || e>=k,error("increase p-adic precision"));
 my(c=redff(z/p^e,t),b=c^p,h=b^p);if(c+b+h || c==b,error("leading trace"));
 -(c-b)^2*(b-h)^2*(h-c)^2/27
};
inT(P,T)=P==[0] || P==T || (#P==2 && P[1]==T[1] && P[2]==-T[2]);
quotord(L,P,T)={my(m=ellorder(L,P));if(m%3==0 && inT(ellmul(L,P,m/3),T),m/3,m)};
compat(L,G,P,T)={
 my(m=quotord(L,P,T),n=quotord(L,G,T),h=gcd(m,n));if(h==1,return(1));
 my(A=ellmul(L,P,m/h),B=ellmul(L,G,n/h),C=[0]);
 for(i=1,h,C=elladd(L,C,B);if(inT(ellsub(L,A,C),T),return(1)));0
};
regular(d,p,t,L,G,T)={
 my(A=1,cnt=0,ok=0,ords=List());
 /* An irreducible line has every chart available after a coordinate permutation, except a=0, covered by permuting a nonzero coefficient first. Coordinate permutations translate by rational torsion or negate, preserving compatibility. */
 for(b=0,p-1,for(c=b,p-1,
   my(B=Mod(b,p)^3,C=Mod(c,p)^3,D=(1+B-C)^2-4*B);
   if(!D || (D/d)^((p-1)/6)!=1,next);
   my(f=(t^0)*((1-b^3)*x^3 -3*b^2*c*x^2-3*b*c^2*x+1-c^3));
   /* Fermat coordinates (r:s:1), with r=-(b*s+c). */
   if(poldegree(f)!=3,next);
   my(roots=polrootsff(f));if(#roots!=3||roots[1]^p==roots[1],next);cnt++;
   for(i=1,3,my(s=roots[i],r=-(b*s+c),P=[-12/(r+s),-36*(r-s)/(r+s)]);
     if(!ellisoncurve(L,P),error("regular point"));if(compat(L,G,P,T),ok++;listput(ords,quotord(L,P,T));break)
   )
 ));[cnt,ok,Set(Vec(ords))]
};
probe(row,G,p)={
 my(d=row[1],g=polredabs(row[3]));if(d%p==0 || !polisirreducible(Mod(1,p)*g),return());
 my(t=ffgen(Mod(1,p)*subst(g,y,'t),'a),L=ellinit([0,-432],t),T=[12*t^0,36*t^0]);
 G=apply(z->Mod(z,g),G);my(delta=formal(G,g,p,t,L));
 my(ok=(delta/d)^((p-1)/6)==1,R=if(valuation(content(lift(G[1])),p)<0,[0],[4*redff(G[1],t),8*redff(G[2],t)+4]));
 my(reg=regular(d,p,t,L,R,T),orders=reg[3]);
 if(ok,my(flex=List([[0]]),rs=polrootsff((x^3-1)*t^0),ys=polrootsff((x^2+432)*t^0));
   for(i=1,#rs,listput(flex,[12*rs[i],36*t^0]);listput(flex,[12*rs[i],-36*t^0]));
   for(i=1,#ys,listput(flex,[0*t^0,ys[i]]));
   for(i=1,#flex,if(compat(L,R,flex[i],T),orders=setunion(orders,[quotord(L,flex[i],T)]))));
 print(d,"|",row[2],"|",p,"|",reg[1..2],"|",delta,"|",ok,"|",quotord(L,R,T),"|",orders);
};
