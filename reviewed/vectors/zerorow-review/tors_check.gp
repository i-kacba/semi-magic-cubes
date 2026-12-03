\\ Referee check: torsion of C : y^2+y = x^3-7 over each of the 41 cubic fields (PARI elltors over nf),
\\ and non-normality / resolvent of the field.
{for(i=1,#data,my(g=polredabs(data[i][3]),K=nfinit(g),E=ellinit([0,0,1,0,-7],K),t=elltors(E));
  my(D=K.disc,d=data[i][1]);
  print(data[i][1],"|",data[i][2],"|",g,"|disc=",D,"|tors=",t[2],"|galois=",#nfgaloisconj(K)==3,"|disc/(-3d) square=",issquare(D/(-3*d)),"|coredisc=",coredisc(D)," ",coredisc(-3*d)))}
quit
