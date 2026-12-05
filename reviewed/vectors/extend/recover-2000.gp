default(nbthreads,1);
default(parisizemax,512000000);
{
  for(i=1,2,
    my(d=[1263,1718][i], E=ellinit([0,16*d]), F=ellinit([0,-432*d]), C=ellglobalred(E)[1], P);
    print("start ",d, " conductor ", C);
    P=ellheegner(E); print(d,"\t",P);
  );
}
