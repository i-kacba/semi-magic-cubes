/* Relative polynomial identity on both full input grids. */
full(P,Q,C,F)={
 my(cnt=0,pairs=0,records=List(),allprod=prod(i=1,3,prod(j=1,3,P[i]-Q[j])));
 for(i=1,3,for(j=1,3,if(C[i,j]^3!=P[i]-Q[j],error("grid"))));
 forperm(3,v,
  my(a=C[2,v[3]]*C[3,v[2]],b=C[1,v[3]]*C[3,v[1]],c=C[1,v[2]]*C[2,v[1]],A=a^3,B=b^3,H=c^3);
  my(L=H*(x^3+1)-(a*x+b)^3,t=((H-A)*x-a^2*b)/c,n=a*b^2*c,T=B*(A+H)-(A-H)^2);
  if(t^3-3*n*t-T!=(H-A)^2/H*L || poldegree(L)!=3 || matsize(nffactor(F,L))[1]!=1,error("relative Cardano"));cnt++;
  my(D=(A+B-H)^2-4*A*B,pr=A*B*H,V=prod(i=1,3,P[i]-Q[v[i]]),J=[B*H,A*H,A*B]/D);
  if(pr*V!=allprod,error("complement"));
  for(i=1,3,my(cf=[a,b,c],aa=cf[i],bb=cf[i%3+1],cc=cf[(i+1)%3+1],u=bb*cc,l=aa^3-bb^3-cc^3);
   if((aa*bb)^3!=bb^6+l*bb^3+u^3 || (bb^3-cc^3)^2!=aa^6-2*l*aa^3+D,error("completion curves")));
  for(j=1,#records,
   my(old=records[j],common=select(i->v[i]==old[1][i],[1,2,3]));
   if(D!=old[2],error("common discriminant"));
   if(#common==1,
    my(i=common[1]);
    if(J[i]!=old[3][i] || pr==old[4],error("shared arm or distinct product"));pairs++));
  listput(records,[v,D,J,pr]));
 if(pairs!=9,error("transversal pairs"));
 print(F.pol,": ",cnt," irreducible relative line cubics and Cardano identities, ",pairs," shared-arm equalities and distinct products, 18 completion identities on each curve");
};
J=543202659; P=[0,1147627,307173627]; Q=[-373248,-4492125,-236029032];
C=matrix(3,3,i,j,if(P[i]-Q[j]==J,Mod(t,t^3-J),sqrtnint(P[i]-Q[j],3)));
full(P,Q,C,nfinit(t^3-J));
e=Mod(t,t^2+t+1); P=[0,297-216*e,513+216*e]; Q=[1000,489+168*e,321-168*e];
r=[-10,-2+2*e,2-2*e,4-4*e,-7+e,-8+e,-4+4*e,1-8*e,1-7*e];
C=matrix(3,3,i,j,select(a->a^3==P[i]-Q[j],r)[1]);
full(P,Q,C,nfinit(t^2+t+1));
quit
