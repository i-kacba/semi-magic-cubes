default(parisizemax,128000000);
D=460599888652481;
B=bnfinit(quadpoly(D),1);
if(#B.cyc || !bnfcertify(B,1),error("trivial class group did not certify"));
print([D,B.cyc,1]);
