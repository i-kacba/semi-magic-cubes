/* Exact central modular symbols for primitive cubic characters modulo 63. */
default(nbthreads,1);
f=x^3-84*x-280;
if(!polisirreducible(f) || nfdisc(f)!=3969,error("cyclic field"));
print(nfdisc(f));
print(polredabs(f));
S=msfromell(ellinit([0,0,1,0,-7]),1); M=S[1]; s=S[2];
w=Mod(x,x^2+x+1);
{
  for(j=1,2,
    total=0;
    for(a=1,62,
      if(gcd(a,63)!=1,next);
      i9=znlog(Mod(a,9),Mod(2,9),6); i7=znlog(Mod(a,7),Mod(3,7),6);
      total+=w^(i9+j*i7)*mseval(M,s,[oo,a/63]);
    );
    if(total!=6+3*w,error("central symbol"));
    print(j," ",total);
  );
}
quit
