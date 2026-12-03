default(nbthreads,1);
{
  my(f=x^3+1, l=3*x^2/(2*f), x2=l^2*f-2*x, r2=l*(x-x2)-1);
  my(s=(r2-1)/(x2-x), x3=s^2*f-x-x2, r3=s*(x-x3)-1);
  forstep(i=-1,1,2, forstep(j=-1,1,2,
    my(F=f*(i*r2+j*r3+i*j*r2*r3)+1, A=numerator(F));
    my(t='T, B=sum(k=0,poldegree(A)\3,polcoef(A,3*k)*t^k));
    if(subst(B,t,x^3)!=A,error("weight"));
    print([i,j]," ", factor(B)," rational roots ",nfroots(,B));
  ));
}
quit
