default(nbthreads,1);
default(parisizemax,"400M");
read("certs.gp");
strip(A,C)={my(g=gcd(A,C)); while(g>1,A/=g; g=gcd(A,C)); A};
{
for(i=1,matsize(C)[1], my(d=C[i,1],E=ellinit([0,16*d]),G=[C[i,2],C[i,3]],acc=6*d,exc=List());
  for(n=1,48, my(b=denominator(ellmul(E,G,n)[1]), r=strip(b,acc)); if(r==1, listput(exc,n)); acc=lcm(acc, b));
  print(d,":",Vec(exc)));
}
quit
