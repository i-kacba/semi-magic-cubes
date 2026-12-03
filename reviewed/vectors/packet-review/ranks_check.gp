default(nbthreads,1);
default(parisizemax,"400M");
read("certs.gp");
{my(bad=0); for(i=1,matsize(C)[1], my(d=C[i,1],R=ellrank(ellinit([0,16*d])),Q=ellrank(ellinit([0,-432*d])), lo=max(R[1],Q[1]), hi=min(R[2],Q[2]));
  if(lo!=1||hi!=1, bad++; print(d," ",R[1..2]," ",Q[1..2])));
 print("rank re-check: classes ",matsize(C)[1]," not certified rank one: ",bad);}
quit
