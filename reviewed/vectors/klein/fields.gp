bounds = [[1,2], [1,3], [2,3]];
ell(A) = (A[1]+A[2]-A[3])^2-4*A[1]*A[2];
trip(M,p)=vector(3,k,my(i=bounds[k][1],j=bounds[k][2]);M[i,p[j]]*M[j,p[i]]);
rowprod(R,i,j)=vector(3,k,R[i,k]*R[j,k]);

check_grid(R,M)={
  my(D=ell(trip(M,[1,2,3])),A,B,E,N,RN,p,q,count=0,adjacent=0);
  if(M != matrix(3,3,i,j,R[i,j]^3), error("cube cells"));
  for(i=1,3, for(j=1,3,
    if(M[i,j]+M[1,1]!=M[i,1]+M[1,j],error("grid"))
  ));
  forperm(3,p,
    if(ell(trip(M,p))!=D || trip(M,p)!=vector(3,i,trip(R,p)[i]^3),error("transversal"));
  );
  forperm(3,p,
    for(i=1,3,
      my(j=i%3+1,k=j%3+1);
      if(p[j]<p[k],
        my(X=M[i,p[j]],Y=M[i,p[k]],Z=M[j,p[i]],W=M[k,p[i]]);
        my(alpha=W/Z,beta=Y/X,gamma=M[j,p[k]]*M[k,p[j]]/(X*Z));
        my(v=R[j,p[k]]/R[i,p[j]], z=R[j,p[i]]/R[i,p[j]]);
        my(u=R[j,p[j]]/R[i,p[j]], m=R[i,p[i]]/R[i,p[j]]);
        if(u^3!=v^3+1-beta || (z/v)^3*((1-alpha)*v^3+gamma)!=u^3
            || m^3!=z^3+beta-v^3, error("adjacent fibre"));
        if((1-alpha*beta-gamma)^2-4*alpha*beta*gamma!=D/(X*Z)^2,error("pivot discriminant"));
        adjacent++;
      );
    )
  );
  N=matrix(3,3,i,j,R[1+((1+(i-1)+2*(j-1))%3),1+((i+j-2)%3)]);
  for(k=1,2,
    for(i=1,3,
      j=i%3+1;
      l=j%3+1;
      A=rowprod(N,i,j); B=rowprod(N,i,l);
      p=vector(3,v,A[v]^3+B[v]^3);
      E=vector(3,v,(vecsum(p)-2*p[v])/2);
      q=vector(3,v,N[i,v%3+1]*N[i,(v+1)%3+1]);
      if(E!=vector(3,v,q[v]^3),error("complementary products"));
      if(ell(vector(3,v,A[v]^3))!=D, error("row pair"));
      RN=matrix(3,3,w,v,if(w==1,q[v%3+1]*q[(v+1)%3+1],if(w==2,q[v]*A[v],q[v]*B[v])));
      if(RN != matrix(3,3,w,v,N[[i,j,l][w],v]) * prod(v=1,3,N[i,v]),error("inverse"));
      count++;
    );
    N=N~;
  );
  print("D=",D,", checked 6 transversals, ",count," disjoint inverses, ",adjacent," adjacent full fibres");
}

P=[0,1147627,307173627]; T=[-373248,-4492125,-236029032];
M=matrix(3,3,i,j,P[i]-T[j]); h=Mod(x,x^3-543202659);
R=matrix(3,3,i,j,if(M[i,j]==543202659,h,sqrtnint(M[i,j],3)));
check_grid(R,M);

w=Mod(x,x^2+x+1);
U=[-10,-2+2*w,2-2*w;4-4*w,-7+w,-8+w;-4+4*w,1-8*w,1-7*w];
\\ The indexing map (r,s) -> (1+r+2s,r+s) is an involution only up to translations.
R=matrix(3,3,i,j,U[1+((2*j-i)%3), 1+((i-j-1)%3)]);
M=matrix(3,3,i,j,R[i,j]^3);
check_grid(R,M);

 \\ Each of the six matchings of the torus family has a square-free sextic E_i.
aa=x^2+16*x-5; bb=x^2-16*x-5; cc=x^2+14*x+5; dd=x^2-14*x+5;
AA=[(2*aa)^3,bb^3,(2*cc)^3]; BB=[aa^3,(2*bb)^3,(2*dd)^3];
{forperm(3,p,
  my(ts=AA+vector(3,i,BB[p[i]]), good=[]);
  for(i=1,3,
    my(f=(vecsum(ts)-2*ts[i])*Mod(1,37));
    if(poldegree(f)==6 && poldegree(gcd(f,deriv(f)))==0,good=concat(good,i))
  );
  if(!#good,error("square-free sextic test"));
  print("matching ",p," square-free sextic indices ",good)
);}
