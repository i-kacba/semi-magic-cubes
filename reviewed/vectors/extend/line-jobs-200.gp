/* Exact rank bounds for square directions and exact symbols for cyclic ones. */
default(nbthreads,1);
default(parisizemax,256000000);
w=Mod(x,x^2+x+1);
MS=msfromell(ellinit([0,0,1,0,-7]),1);
if(mseval(MS[1],MS[2],[oo,0])!=1/3,error("untwisted modular symbol"));

twistbounds(m) = {
  my(k=16*m^2, A=ellrank(ellinit([0,k]),2), B=ellrank(ellinit([0,-27*k]),2));
  [max(A[1],B[1]),min(A[2],B[2])];
};

charvalue(a,mods,roots,signs) = {
  my(e=0);
  for(i=1,#mods,
    my(l=mods[i], v);
    if(l==9, v=znlog(Mod(a,9),Mod(2,9),6)%3,
      v=lift(Mod(a,l)^((l-1)/3));
      v=if(v==1,0,if(v==roots[i],1,2));
    );
    e+=signs[i]*v;
  );
  e%3;
};

cyclicsymbol(P) = {
  if(!polisirreducible(P) || !issquare(poldisc(P)),error("not cyclic",P));
  my(T=polredabs(P), D=poldisc(T), f=sqrtint(nfdisc(T)), fa=factor(f),
     mods=vector(matsize(fa)[1],i,fa[i,1]^fa[i,2]), roots, candidates, exponents, S=0);
  if(f^2!=nfdisc(T) || !#mods,error("bad conductor",P));
  for(i=1,#mods,if(mods[i]!=9 && (!isprime(mods[i]) || mods[i]%3!=1),error("non-cubic conductor",f)));
  roots=apply(l->if(l==9,0,lift(znprimroot(l)^((l-1)/3))),mods);
  candidates=vector(2^(#mods-1),i,vector(#mods,j,if(j==1,1,1+bittest(i-1,j-2))));
  forprime(p=2,10000,
    if(#candidates==1,break);
    if(D%p==0,next);
    my(split=matsize(factormod(T,p))[1]==3);
    candidates=select(signs->(charvalue(p,mods,roots,signs)==0)==split,candidates);
  );
  if(#candidates!=1,error("character did not separate",T,candidates));
  exponents=candidates[1];
  for(a=1,f-1,if(gcd(a,f)==1,
    S+=w^charvalue(a,mods,roots,exponents)*mseval(MS[1],MS[2],[oo,a/f]);
  ));
  [f, exponents, lift(S)];
};

print("square\t2\t",twistbounds(2));
print("square\t3\t",twistbounds(3));
print("square\t4\t",twistbounds(4));
print("square\t6\t",twistbounds(6));
print("square\t7\t",twistbounds(7));
print("square\t9\t",twistbounds(9));
print("square\t12\t",twistbounds(12));
print("square\t13\t",twistbounds(13));
print("square\t18\t",twistbounds(18));
print("square\t36\t",twistbounds(36));
print("square\t49\t",twistbounds(49));
print("square\t169\t",twistbounds(169));
print("cyclic\t-147:0\t",cyclicsymbol(x^3-(84)*x-(280)));
