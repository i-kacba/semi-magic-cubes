\\ Height Gram matrix of the three marks of a rational line (a,b,c):
\\ marks P_a=(4bc,4(a^3-b^3-c^3)) etc. on y^2=x^3+16*D(a,b,c).
default(parisize, 400000000);
Dd(a,b,c) = (a^3-b^3-c^3)^2-4*b^3*c^3;
gram(a,b,c) = {
  my(D=Dd(a,b,c), E=ellinit([0,0,0,0,16*D]), v, Em, P, G);
  Em = ellminimalmodel(E,&v);
  P = [[4*b*c,4*(a^3-b^3-c^3)],[4*c*a,4*(b^3-c^3-a^3)],[4*a*b,4*(c^3-a^3-b^3)]];
  P = apply(Q->ellchangepoint(Q,v),P);
  G = matrix(3,3,i,j, ellheight(Em,P[i],P[j]));
  G
};
show(tag,a,b,c) = {
  my(G=gram(a,b,c), h=log(max(abs(a),max(abs(b),abs(c)))));
  print(tag, "  h=logH=", precision(h,9));
  print("   diag/h   = ", precision([G[1,1],G[2,2],G[3,3]]/h,6));
  print("   2<a,b>,2<a,c>,2<b,c> = ", precision([2*G[1,2],2*G[1,3],2*G[2,3]],6), "   det/h^3=", precision(matdet(G)/h^3,6));
};
setrand(7);
print("== generic lines ==");
for(i=1,4, my(a=random(10^7)+10^6,b=random(10^7)+10^6,c=random(10^7)+10^6); if(gcd(a,gcd(b,c))==1, show("gen",a,b,c)));
print("== one-pole at c, zeta=1: a=b mod p^3, c=p^2*k ==");
forprime(p=1000,1020, my(b=random(10^6)+10^5, a=b+p^3*(random(50)+1), c=p^2*(random(50)+1)); if(gcd(a,gcd(b,c))==1, print("p=",p,"  log p=",precision(log(p),6)); show("pole1",a,b,c)));
print("== one-pole at c, zeta=omega: a=w*b mod p^3, c=p^2*k ==");
forprime(p=1000,1040, if(p%3==1, my(w=lift(znprimroot(p^3)^(eulerphi(p^3)/3)), b=random(10^6)+10^5, a=lift(Mod(w*b,p^3))+p^3*random(3), c=p^2*(random(50)+1)); if(gcd(a,gcd(b,c))==1, print("p=",p,"  log p=",precision(log(p),6)); show("poleW",a,b,c))));
print("== archimedean cusp: a=b+1, c=1 ==");
show("arch",10^7+1,10^7,1);
show("arch",10^9+1,10^9,1);
quit
