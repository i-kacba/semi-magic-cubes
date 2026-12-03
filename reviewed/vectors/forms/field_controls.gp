\\ Exact cubic translates and slice determinants on both full-field controls.
checkfull(P,Q,C)={
  my(S=vecsum(P)-vecsum(Q),M=matrix(3,3,i,j,P[i]-Q[j]),disc=0);
  for(i=1,3, for(j=1,3, if(C[i,j]^3!=M[i,j],error("cube"))));
  for(i=1,3, for(j=1,3,
    my(k=i%3+1,h=k%3+1,l=j%3+1,n=l%3+1);
    my(v=C[i,l]*C[i,n],w=C[k,j]*C[h,j],u=v*w,L=v^3+w^3-S*M[i,j]);
    my(f=x^3-3*u*x-L,d=L^2-4*u^3);
    if(!disc,disc=d); if(d!=disc||subst(f,x,v+w)!=S*M[i,j],error("cell"));
    my(a=C[i,l]*C[k,j],b=C[i,n]*C[h,j],c=C[k,n]*C[h,l]);
    my(A=C[i,l]*C[h,j],B=C[i,n]*C[k,j],E=C[k,l]*C[h,n]);
    if(subst(f,x,-a-b)!=-c^3||subst(f,x,-A-B)!=-E^3||a+b==A+B,error("translates"));
  )); print("9 pairs of distinct cubic translates; D = ",lift(disc));
}
P=[0,1147627,307173627]; Q=[-373248,-4492125,-236029032]; J=543202659;
C=matrix(3,3,i,j,if(P[i]-Q[j]==J,Mod(t,t^3-J),sqrtnint(P[i]-Q[j],3)));
checkfull(P,Q,C);
{for(i=1,3,for(j=1,3,if((i<3&&j<3)||(i==3&&j==3),my(v=C[i,j%3+1]*C[i,(j+1)%3+1],w=C[i%3+1,j]*C[(i+1)%3+1,j],L=v^3+w^3-(vecsum(P)-vecsum(Q))*(P[i]-Q[j]),f=x^3-3*v*w*x-L); print("cell ",[i,j]," field discriminant ",nfdisc(f)))));}
e=Mod(t,t^2+t+1); P=[0,297-216*e,513+216*e]; Q=[1000,489+168*e,321-168*e];
r=[-10,-2+2*e,2-2*e,4-4*e,-7+e,-8+e,-4+4*e,1-8*e,1-7*e];
C=matrix(3,3,i,j,select(a->a^3==P[i]-Q[j],r)[1]); checkfull(P,Q,C);
