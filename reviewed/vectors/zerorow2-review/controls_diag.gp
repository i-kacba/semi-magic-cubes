\\ Diagnostic for S4: which arms have a non-unit derivative, and more primes.
prim(v)=my(c=content(v));v/c;
lemma2(v,p,prec=50)={my(A=prim(v[5..7]),a=A[1],b=A[2],c=A[3]);
  if(Dl(A)%p==0 || c%p==0,return(0));
  my(f=c^3*(x^3+1)-(a*x+b)^3);if(poldegree(f)!=3 || pollead(f)%p==0 || #polrootsmod(f,p)!=3,return(0));
  my(rs=polrootspadic(f,p,prec),P=apply(r->my(s=-(a*r+b)/c);if(valuation(r+1,p)>0,0,[-12*s/(r+1),-36*(r-1)/(r+1)]),rs));
  if(#select(z->z===0,P),return(0));
  my(Ep=ellinit([0,-432],p),N=lcm(apply(Q->ellorder(Ep,redpt(Q,p)),P)),NP=apply(Q->ellmul(EQ,Q,N),P));
  my(vz=apply(Q->valuation(-Q[1]/Q[2],p),NP),dl=vecmin(vz));
  my(J0=linedata(P,p)[3],M=p+2,res=vector(3));
  my(J1=linedata(apply(Q->ellmul(EQ,Q,1+N),P),p)[3],unit=vector(3,k,J1[k]!=J0[k] && valuation(J1[k]-J0[k],p)==dl));
  for(m=2,M,my(Jm=linedata(apply(Q->ellmul(EQ,Q,1+m*N),P),p)[3]);
    for(k=1,3,if(unit[k] && (Jm[k]==J0[k] || valuation(Jm[k]-J0[k],p)!=dl+valuation(m,p)),res[k]=1)));
  \\ arms whose J involves a coefficient divisible by p: arm k uses coefficients k+1,k+2
  my(zc=vector(3,k,(A[k%3+1]*A[(k+1)%3+1])%p==0));
  [vecsum(unit),3-vecsum(unit),vecsum(res),#Set(vz)>1,sum(k=1,3,!unit[k] && zc[k]),sum(k=1,3,unit[k] && zc[k])]};
{foreach([19,31,37,43,61,67],p,my(n=0,u=0,nu=0,bad=0,dd=0,ex=0,un=0);for(i=1,#inputs,my(r=lemma2(inputs[i],p));if(r,n++;u+=r[1];nu+=r[2];bad+=r[3];dd+=r[4];ex+=r[5];un+=r[6]));
  print("S4|p=",p,"|split regular control lines: ",n,"|arms with unit derivative: ",u,"|non-unit: ",nu,"|of the non-unit arms, those whose J contains a coefficient divisible by p: ",ex,"|unit arms with such a coefficient: ",un,"|violations of v=delta+v_p(m), m<=p+2: ",bad,"|lines with unequal depths in the three embeddings: ",dd))}
quit
