/* Reduction at unramified split and mixed primes. Singular lines are retained. */
pointseq(L,t)={my(G=ellgroup(L,,1),A=List([[0]]));for(j=1,#G[2],my(base=Vec(A),R=[0]);for(i=1,G[2][j]-1,R=elladd(L,R,G[3][j]);for(k=1,#base,listput(A,elladd(L,base[k],R)))));Vec(A)};
diagT(W,T)=W[1]==W[2] && W[1]==W[3] && inT(W[1],T);
mul3(L,V,n)=apply(P->ellmul(L,P,n),V);
ord3(L,V,T)={my(n=lcm(apply(P->ellorder(L,P),V)));if(n%3==0 && diagT(mul3(L,V,n/3),T),n/3,n)};
comp3(L,G,P,T,n,m)={my(h=gcd(n,m));if(h==1,return(1));my(A=mul3(L,P,m/h),B=mul3(L,G,n/h),C=[[0],[0],[0]]);for(j=1,h,C=vector(3,i,elladd(L,C[i],B[i]));if(diagT(vector(3,i,ellsub(L,A[i],C[i])),T),return(1)));0};
ferm(P)=if(#P==1,[1,-1,0],[36-P[2],36+P[2],-6*P[1]]);
allowd(P,d,p,flex)={
 if(P[1]==P[2] && P[2]==P[3],return(flex));
 if(P[1]==P[2] || P[2]==P[3] || P[1]==P[3],return(1));
 my(u=ferm(P[1]),v=ferm(P[2]),l=vector(3,i,u[i%3+1]*v[(i+1)%3+1]-v[i%3+1]*u[(i+1)%3+1]));
 my(a=select(x->x!=0,l)[1],b=apply(x->(x/a)^3,l),D=(b[1]+b[2]-b[3])^2-4*b[1]*b[2]);
 if(!D,error("separable determinant"));(D/d)^((p-1)/6)==1
};
other(row,G,p)={
 my(g=polredabs(row[3]),d=row[1],fac=factor(Mod(1,p)*g));
 if(d%p==0 || denominator(content(concat(Vec(G[1]),Vec(G[2]))))%p==0 || poldisc(g)%p==0 || matsize(fac)[1]==1,return());
 my(f=if(matsize(fac)[1]==3,1,2),t=ffgen(ffinit(p,f,'b),'c),rs=Vec(polrootsff(t^0*subst(g,y,x))));
 if(f==2,rs=concat(Vec(select(s->s^p==s,rs)),Vec(select(s->s^p!=s,rs))));
 my(L=ellinit([0,-432],t),T=[12*t^0,36*t^0],GG=apply(s->[4*subst(G[1],y,s),8*subst(G[2],y,s)+4],rs));
 if(vecmin(apply(P->ellisoncurve(L,P),GG))!=1,error("reduction"));
 my(flex=flexok(d,g,G,p,t,rs,L));
 my(n=ord3(L,GG,T),pts=pointseq(L,t),orders=[],reg=0,all=0,P);
 if(f==1,
   for(i=1,#pts,for(j=1,#pts,P=[pts[i],pts[j],ellneg(L,elladd(L,pts[i],pts[j]))];
     if(allowd(P,d,p,flex),all++;my(m=ord3(L,P,T));if(!setsearch(orders,m) && comp3(L,GG,P,T,n,m),orders=setunion(orders,[m])))));
 ,
   for(i=1,#pts,my(Q=pts[i],R=apply(z->z^p,Q));P=[ellneg(L,elladd(L,Q,R)),Q,R];
     if(allowd(P,d,p,flex),all++;my(m=ord3(L,P,T));if(!setsearch(orders,m) && comp3(L,GG,P,T,n,m),orders=setunion(orders,[m]))));
 );
 print(d,"|",row[2],"|",p,"|",f,"|",all,"|",flex,"|",n,"|",orders)
};
