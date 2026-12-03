/* Reduce the two global x-T classes over each residue disk of good reduction. */
diskclass(f,v,p,fac)={
 my(x0=Mod(v,p),u=vector(#fac,i,my(g=fac[i],a=ffgen(g,'t),z=x0-a);if(!z,z=subst(deriv(f),x,x0)*a^0);z^((p^poldegree(g)-1)/2)!=1));
 my(scale=vector(#fac,i,poldegree(fac[i])%2));
 if(lex(u,lift(Mod(1,2)*(u+scale)))>0,lift(Mod(1,2)*(u+scale)),u)
};
disks(d,v,a,b,c,p)={
 my(l=a^3-b^3-c^3,f=x^6-2*l*x^3+d*v^6);if(p<5||poldisc(f)%p==0,return());
 my(fac=Vec(factor(Mod(1,p)*f)[,1]),C=diskclass(f,a,p,fac),S=List());
 for(j=0,p-1,if(kronecker(subst(f,x,j),p)>=0,my(t=diskclass(f,j,p,fac));if(t==C||!vecmax(t),listput(S,j))));
 if(#S<=4,print(d,"|",p,"|",Vec(S),"|",a%p,"|",C));
};
cases=[[-23,1,3,2,4],[-107,2,12,3,11],[96,3,9,1,10]];
for(i=1,#cases,forprime(p=5,1800,disks(cases[i][1],cases[i][2],cases[i][3],cases[i][4],cases[i][5],p)));
quit
