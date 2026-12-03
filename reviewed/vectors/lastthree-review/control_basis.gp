\\ Referee control: classes with a known rational line. Basis with class(iA+jB)=i-j mod 3, and the coordinates of the line's marks.
default(nbthreads,1); default(realprecision,38);
zero(P)=#nfroots(,T^3-3*P[1]*T-2*P[2])>0;
ctl(d,abc,v)={
  my(E=ellinit([0,16*d]),R=ellrank(E),G=R[4]);
  if(R[1]!=2||R[2]!=2||#G!=2||elltors(E)[1]!=1,error("rank"));
  G=ellsaturation(E,G,500);
  \\ index bound from Hermite: det >= 3/4 mu^2, mu >= min over small combos (numerical, control only)
  my(M=ellheightmatrix(E,G)/2,mu=vecmin(concat(vector(13,i,vector(13,j,if(i==7&&j==7,10^9,my(v=[i-7,j-7]);v*M*v~))))));
  print("d=",d," generators ",G," regulator ",precision(matdet(M),9)," min height on box ",precision(mu,9)," Hermite index bound ",precision(sqrt(matdet(M)/(3/4*mu^2)),6));
  \\ unimodular change so that A has nonzero class and A+B has zero class
  my(A,B,ok=0);
  forvec(u=[[-2,2],[-2,2],[-2,2],[-2,2]],if(abs(u[1]*u[4]-u[2]*u[3])!=1,next);
    my(a=elladd(E,ellmul(E,G[1],u[1]),ellmul(E,G[2],u[2])),b=elladd(E,ellmul(E,G[1],u[3]),ellmul(E,G[2],u[4])));
    if(#a==1||#b==1,next);
    if(!zero(a)&&!zero(b)&&zero(elladd(E,a,b)),A=a;B=b;ok=1;break));
  if(!ok,error("basis"));
  my(a=abc/v,c=apply(z->z^3,a),mk=vector(3,i,[4*a[i%3+1]*a[(i+1)%3+1],4*(2*c[i]-vecsum(c))]),co=vector(3));
  for(i=1,3,if(!ellisoncurve(E,mk[i]),error("mark")));
  for(i=1,3,for(m=-30,30,for(n=-30,30,if(elladd(E,ellmul(E,A,m),ellmul(E,B,n))==mk[i],co[i]=[m,n]))));
  print("  basis A=",A," B=",B);
  print("  marks ",mk," coordinates ",co," zero classes ",apply(zero,mk));
  print("PY ",d," ",[numerator(A[1]),denominator(A[1]),numerator(A[2]),denominator(A[2])]," ",[numerator(B[1]),denominator(B[1]),numerator(B[2]),denominator(B[2])]," ",co);
};
ctl(-23,[2,3,4],1);
ctl(96,[1,9,10],3);
quit
