default(nbthreads,1);
default(parisizemax,"160M");
{
  my(N=18,U=vector(N),V=vector(N),s,words=0,roots=0,positive=0);
  U[1]=V[1]=1;
  for(i=1,N-1, s=if(i==1,3*x/(2*(1+x)),(V[i]-1)/(U[i]-1));
    U[i+1]=(1+x)/x*s^2-U[i]-1; V[i+1]=s*(1-U[i+1])-1);
  for(a=1,N,for(b=a+1,N,for(c=b+1,N,forstep(i=-1,1,2,forstep(j=-1,1,2,
    words++; my(f=(1+x)*(i*V[a]*V[b]+j*V[a]*V[c]+i*j*V[b]*V[c])+1);
    if(f==0,error("identical word"));
    foreach(Vec(nfroots(,numerator(f))),t,
      if(t==0||t==-1||subst(denominator(f),x,t)==0,next);
      my(X=t*(t+1), Y=t*(t+1)^2, k=t^2*(t+1)^3,E=ellinit([0,k]),G=[X,Y]);
      my(A=ellmul(E,G,a),B=ellmul(E,G,i*b),C=ellmul(E,G,j*c));
      if(#A==1||#B==1||#C==1||ellorder(E,G)!=0,next);
      if(A[2]*B[2]+A[2]*C[2]+B[2]*C[2]!=-k,error("root check"));
      roots++; my(pos=vecmin([A[1],B[1],C[1]])>0); positive+=pos;
      print("indices ",[a,i*b,j*c]," t=",t," positive_abscissae=",pos);
    );
  )))));
  print("N=",N," words=",words," nontorsion rational roots=",roots," positive triples=",positive);
}
quit
