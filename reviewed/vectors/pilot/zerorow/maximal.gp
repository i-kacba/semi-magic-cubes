/* Split reduction of maximal exponent. Every allowed tuple is j*G modulo rational torsion. */
allowedindices(L,GG,T,d,p,flex,n,M)={
 my(P=[[0],[0],[0]],S=List());
 for(j=0,n-1,
   if(elladd(L,elladd(L,P[1],P[2]),P[3])==[0] && allowd(P,d,p,flex),listput(S,j%M));
   P=vector(3,i,elladd(L,P[i],GG[i]))
 );
 if(!diagT(P,T),error("quotient order"));
 Set(Vec(S))
};
maximal(row,G,p,M)={
 my(d=row[1],g=polredabs(row[3]));
 if(!isprime(p) || p%3!=1 || d%p==0 || poldisc(g)%p==0,error("prime hypotheses"));
 if(denominator(content(concat(Vec(G[1]),Vec(G[2]))))%p==0,error("integral witness chart"));
 my(t=ffgen(ffinit(p,1,'b),'c),rs=Vec(polrootsff(t^0*subst(g,y,x))));
 if(#rs!=3,error("split prime required"));
 my(L=ellinit([0,-432],t),T=[12*t^0,36*t^0],GG=apply(s->[4*subst(G[1],y,s),8*subst(G[2],y,s)+4],rs));
 if(vecmin(apply(P->ellisoncurve(L,P),GG))!=1,error("reduction"));
 my(n=ord3(L,GG,T),ex=ellgroup(L)[1]);
 if(n!=ex || n%M,error("maximal order / modulus"));
 my(flex=flexok(d,g,G,p,t,rs,L));
 print(d,"|",row[2],"|",p,"|",ex,"|",n,"|",M,"|",flex,"|",allowedindices(L,GG,T,d,p,flex,n,M))
};
