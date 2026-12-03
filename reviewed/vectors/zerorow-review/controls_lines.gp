\\ Referee check 3d: end-to-end soundness on genuine rational lines.
\\ A rational line (a,b,c) has its own sextic class d' and cubic field N'; its Fermat point P is a
\\ "physical line point" for (d',N').  With witness G = k*P + T (true relative index s = 1/k) every sieve row
\\ must retain the true order of the reduction of P.  Lines built to reduce to a flex tangent test the
\\ triple-collision (discriminant digit) criterion; no rank hypothesis is needed since P and G are dependent.
sixfree(D)={my(f=factor(abs(D)),r=sign(D));for(i=1,matsize(f)[1],r*=f[i,1]^(f[i,2]%6));r};
linepoint(a,b,c)={my(F=c^3*(x^3+1)-(a*x+b)^3);if(!polisirreducible(F),return(0));
  my(g=polredabs(subst(F,x,y)),r=Mod(nfroots(g,F)[1],g),s=-(a*r+b)/c);
  [g,[-3*s/(r+1),(-9*(r-1)/(r+1)-1)/2]]};
ctl(a,b,c,k,plist)={
  my(A=a^3,B=b^3,C=c^3,D=(A+B-C)^2-4*A*B,d=sixfree(D),lp=linepoint(a,b,c));
  if(!lp,print("reducible ",[a,b,c]);return());
  my(g=lp[1],P=lp[2],K=nfinit(g),E0=ellinit([0,0,1,0,-7],K),G=elladd(E0,ellmul(E0,P,k),[Mod(3,g),Mod(4,g)]));
  if(!ellisoncurve(E0,[Mod(3,g),Mod(4,g)]) || !ellisoncurve(E0,P),error("setup"));
  foreach(plist,p,
    my(rP=iferr(sieverow(d,g,P,p),EE,"err"),rG=iferr(sieverow(d,g,G,p),EE,"err"));
    if(type(rP)=="t_STR" || type(rG)=="t_STR",print([a,b,c],"|d'=",d,"|p=",p,"|skipped: ",rP," / ",rG);next);
    my(htrue=rP[3],collision=(Mod(a,p)^3==Mod(b,p)^3 && c%p==0)||(Mod(a,p)^3==Mod(c,p)^3 && b%p==0)||(Mod(b,p)^3==Mod(c,p)^3 && a%p==0));
    print([a,b,c],"|d'=",d,"|v_p(D)=",valuation(D,p),"|p=",p,"|type=",rG[1],"|flex tangent=",collision,"|flex flag=",rG[2],"|g=",rG[3],"|true h=",htrue,"|retained with G=P: ",setsearch(rP[4],htrue)>0,"|retained with G=",k,"P+T: ",setsearch(rG[4],htrue)>0);
    \\ the authors' routines on the same data (they print their own rows)
    my(row=[d,0,g],Gl=apply(lift,G));
    if(rG[1]==3,probe(row,Gl,p),other(row,Gl,p)));
};
pl=[7,13,19,31,37,43,61,67,73,79,97,103,109];
ctl(2,3,4,2,pl);
ctl(10,63,64,5,pl);
ctl(1,18,49,2,pl);      \\ tangent at a flex mod 7 with v_7(D)=6
ctl(18,1,49,4,pl);
ctl(49,18,1,2,pl);
ctl(1,19,49,2,pl);      \\ 19^3 = 1 mod 7^3 as well
ctl(2,37,98,2,pl);      \\ 37 = 2*18+1? general position
ctl(1,170,169,2,pl);    \\ 13 | c^... 170 = 1 mod 13^2
ctl(5,7,11,2,pl);
ctl(3,11,12,7,pl);
quit
