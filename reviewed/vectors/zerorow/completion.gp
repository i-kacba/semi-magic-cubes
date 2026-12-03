/* The quotient maps of the genus-four completion curve on a zero cell. */
default(nbthreads,1);
zet3=Mod(w,w^2+w+1);
K=nfinit(w^2+w+1);
phi(a,s,t,n)=[12*n*a/(s+t),72*n^2/(s+t)-36*n*t];
cm(E,P)=if(P==[0],P,[zet3*P[1],P[2]]);
sqrtm3(E,P)=elladd(E,P,ellmul(E,cm(E,P),2));
conjpoint(P)=apply(z->subst(lift(z),w,zet3^2),P);
checkzero(d,a,b,c)={
 my(u=b*c,l=a^3-b^3-c^3,roots=nfroots(,x^3-3*u*x-l));
 if(l^2-4*u^3!=d,error("discriminant"));
 if(!#roots,return(0));
 my(t=roots[1],n=t^2-u,E=ellinit([0,-432*d],K));
 my(S=[b+c,zet3*b+zet3^2*c,zet3^2*b+zet3*c]);
 my(P=apply(s->phi(a,s,t,n),S));
 if(vecmin(apply(Q->ellisoncurve(E,Q),P))!=1 || P[2]!=conjpoint(P[3]),error("quotient points"));
 if(elladd(E,elladd(E,P[1],P[2]),P[3])!=[0],error("orbit sum"));
 my(R=sqrtm3(E,ellsub(E,P[2],P[3])));
 if(R!=conjpoint(R) || R!=ellneg(E,sqrtm3(E,ellsub(E,P[3],P[2]))),error("anti-invariant map"));
 if((a*b)^3!=b^6+l*b^3+u^3 || (b^3-c^3)^2!=a^6-2*l*a^3+d,error("completion curves"));
 [t,n,P[1],apply(z->lift(z),R)]
};
linecheck(d,v,a,b,c)={
 my(cf=[a,b,c]/v,count=0);
 for(i=1,3,my(q=checkzero(d,cf[i],cf[i%3+1],cf[(i+1)%3+1]));
  if(q,count++;print(d,"|",cf[i],"|",q)));
 if(count!=1,error("one zero mark"))
};
linecheck(-23,1,2,3,4);
linecheck(-107,2,3,11,12);
linecheck(96,3,1,9,10);
repeated(h,b)={
 my(roots=[b,h,h],d=h^12-4*h^9*b^3,k=0);
 forperm(3,v,my(cf=vector(3,i,roots[v[i%3+1]]*roots[v[(i+1)%3+1]]));
   for(i=1,3,if(!checkzero(d,cf[i],cf[i%3+1],cf[(i+1)%3+1]),error("repeated zero"));k++));
 print("repeated ",d,"|",k," zero marks passed")
};
repeated(3,2);
repeated(36,19);
hpoly=x^6+90*x^3-23;
pts=hyperellratpoints(hpoly,1000);
bounds=Set(apply(P->P[1],select(P->P[1]>0,pts)));
direct=List();
for(q=1,1000,my(v=q^3);for(j=1,1000,if(gcd(j,q)==1 && issquare(j^6+90*j^3*v-23*v^2),listput(direct,j/q))));
if(bounds!=[3] || Set(Vec(direct))!=bounds,error("bounded genus-two search"));
print("d=-23, l=-45, positive abscissae of height <=1000: ",bounds);
quit
