default(nbthreads,1);
default(realprecision,30);
default(parisizemax,"500M");
read("inputs.gp");
E0 = ellinit([0,0,1,0,-7]);
\\ The mu3-kernel isogeny E -> E1 has differential 3.
rootno_local(nf,E)={
  my(E1=ellinit([0,0,1,0,0],nf), primes=idealprimedec(nf,3));
  my(parity=nf.sign[1]+nf.sign[2]);
  for(j=1,#primes,
    my(p=primes[j],r=elllocalred(E,p),s=elllocalred(E1,p));
    parity+=p.f*(2*p.e-idealval(nf,r[3][1],p)+idealval(nf,s[3][1],p))+valuation(s[4]/r[4],3);
  );
  (-1)^parity
};
lam(A,B,C)=A^2+B^2+C^2-2*(A*B+A*C+B*C);
line(a,b,c)=c^3*(x^3+1)-(a*x+b)^3;
point(r,s)=[-3*s/(r+1),(-9*(r-1)/(r+1)-1)/2];
audit(v)={
  my(a=v[5],b=v[6],c=v[7],D=lam(a^3,b^3,c^3),g0=line(a,b,c),d=quaddisc(D),dp=quaddisc(-3*D));
  my(g=polredabs(g0,1),nf=nfinit(g[1]),r=g[2],s0=-(a*r+b)/c,E=ellinit([0,0,1,0,-7],nf));
  my(P=point(r,s0),df=nf.disc,f=sqrtint(abs(df/dp)),w=rootno_local(nf,E),h=ellheight(E,P),pred=sign(d)*kronecker(d,3));
  if(c*s0+a*r+b||r^3+1+s0^3||!ellisoncurve(E,P)||df!=dp*f^2, error("line"));
  print(v[1],",",v[2],v[3],v[4],",",a,",",b,",",c,",",D,",",d,",",dp,",",df,",",f,",",w,",",pred,",",h);
};
print("grid,permutation,a,b,c,D,d,d_resolvent,disc,f,root_number,guess,height_pari");
for(i=1,#inputs,audit(inputs[i]));
quit
