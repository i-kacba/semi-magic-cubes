\\ Probe the regular rank-one lines of direction 2, at split maximal-order primes.
default(nbthreads,1);
g=y^3-y^2+y-3; h=y^3-6*y-10; E=ellinit([0,-432]);
fv(P)=if(#P==1,[1,-1,0],[36-P[2],36+P[2],-6*P[1]]);
cross(a,b)=vector(3,i,a[i%3+1]*b[(i+1)%3+1]-a[(i+1)%3+1]*b[i%3+1]);
disc(a)={my(C=apply(z->z^3,a));2*vecsum(apply(z->z^2,C))-vecsum(C)^2};
row(p)={
 if(p%3!=1 || (6*68)%p==0 || poldisc(g)%p==0,return());
 my(rs=polrootspadic(g,p,14));if(#rs!=3,return());
 my(typ=#polrootsmod(h,p));if(typ!=0 && p!=463,return());
 my(G=apply(r->[4*(r^2-r+1),8*(-r^2+r)+4],rs),Ep=ellinit([0,-432],p),T=[Mod(12,p),Mod(36,p)]);
 my(R=apply(P->[Mod(truncate(P[1]),p),Mod(truncate(P[2]),p)],G),N=lcm(apply(Q->ellorder(Ep,Q),R)),e=N);
 if(N%3==0,my(X=apply(Q->ellmul(Ep,Q,N/3),R));if(#Set(X)==1 && (X[1]==[0] || X[1]==T || X[1]==ellneg(Ep,T)),e=N/3));
 if(e!=ellgroup(Ep)[1] || e>1300,return());
 my(GN=apply(P->ellmul(E,P,N),G),z=apply(Q->-Q[1]/Q[2],GN),v=vecmin(apply(w->valuation(w,p),z)),c=apply(w->Mod(truncate(w/p^v),p),z));
 my(flex=(#Set(c)<3 || (-((c[1]-c[2])*(c[2]-c[3])*(c[3]-c[1]))^2/(27*68))^((p-1)/6)==1));
 my(dbl=[],P=vector(3,i,[0]),regs=List());
 for(j=0,e\2,if(elladd(Ep,elladd(Ep,P[1],P[2]),P[3])==[0],
   if(#Set(P)==2,dbl=concat(dbl,j));
   if(#Set(P)==3,my(l=cross(fv(P[1]),fv(P[2])),D=disc(l),sc=polrootsmod(x^6-lift(68/D),p));
     if(#sc,my(a=l*sc[1],b=apply(z->z^3,a),ls=vector(3,i,2*b[i]-vecsum(b)),us=vector(3,i,a[i%3+1]*a[(i+1)%3+1]),rooted=vector(3,i,#polrootsmod(x^3-3*lift(us[i])*x-lift(ls[i]),p)>0));
       listput(regs,[j,lift(a),rooted]))));P=vector(3,i,elladd(Ep,P[i],R[i])));
 print([p,e,typ,lift(c),flex,dbl,Vec(regs)]);
};
row(373);row(463);
quit
