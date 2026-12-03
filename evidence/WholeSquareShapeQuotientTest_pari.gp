\\ PARI/GP 2.17.4. Supply -s 128M for the bounded control descent.
print("PARI version ", version());
qs = [2, 118/9, 1265/366, 389010439/171951012];
for(i=1,#qs, q=qs[i]; n=numerator(q); m=denominator(q); print("q=",q," d=",q^3-1); for(j=1,2, D=if(j==1,m^3-n^3,n^3); b=4*D/m^3; E=ellinit([0,9,0,6*b,b^2]); F=ellminimalmodel(ellinit([3*m,0,D,0,0])); print(if(j==1,"minus","plus")," torsion=",elltors(E)," rootno=",ellrootno(F)); iferr(print("ellrank=",ellrank(F));,err,print(err))));
