default(nbthreads,1);
default(parisizemax,"400M");
read("certs.gp");
{
bad=0; worst=1.; maxm=0;
for(i=1,matsize(C)[1],
  my(d=C[i,1],G=[C[i,2],C[i,3]],E=ellinit([0,16*d]),h=ellheight(E,G)/2,T=elltors(E),tors,m);
  if(T[1]!=C[i,4], print("torsion mismatch ",d); bad++);
  if(!(h*1000>=C[i,5] && h*1000<=C[i,6]), print("height outside enclosure ",d," ",h); bad++);
  worst=min(worst,h);
  tors=[[0]]; if(T[1]>1, my(g=T[3][1]); for(j=1,T[1]-1, tors=concat(tors,[ellmul(E,g,j)])));
  m=sqrtint(floor(h/0.074)); maxm=max(maxm,m);
  forprime(l=2,max(m,2),
    for(j=1,#tors, my(P=elladd(E,G,ellneg(E,tors[j])));
      if(ellisdivisible(E,P,l), print("DIVISIBLE ",d," by ",l); bad++)));
);
print("checked ",matsize(C)[1]," classes, problems ",bad,", min hhat(G) ",worst,", largest index bound ",maxm);
}
quit
