\\ The conic family c(a+b) = a^2+ab+b^2: P_a + P_b = P_c identically.
default(parisize, 400000000);
Dd(a,b,c) = (a^3-b^3-c^3)^2-4*b^3*c^3;
print("D on conic factor: ", factor(Dd('a*('a+'b),'b*('a+'b),'a^2+'a*'b+'b^2)));
gram(a,b,c) = {
  my(D=Dd(a,b,c), E=ellinit([0,0,0,0,16*D]), v, Em, P, G, S);
  Em = ellminimalmodel(E,&v);
  P = [[4*b*c,4*(a^3-b^3-c^3)],[4*c*a,4*(b^3-c^3-a^3)],[4*a*b,4*(c^3-a^3-b^3)]];
  P = apply(Q->ellchangepoint(Q,v),P);
  S=elladd(Em,P[1],P[2]);
  G = matrix(3,3,i,j, ellheight(Em,P[i],P[j])/2);
  [G, S==P[3], D]
};
sixfree(D) = { my(f=factor(D), s=1); for(i=1,#f~, s*=f[i,1]^(f[i,2]\6)); [D/s^6, s] };
one(a,b) = {
  my(a0=a*(a+b), b0=b*(a+b), c0=a^2+a*b+b^2, r=gram(a0,b0,c0), G=r[1], L=log(max(a0,max(b0,c0))), sf=sixfree(r[3]));
  print("a,b=",a,",",b,"  rel ok=",r[2],"  logH=",precision(L,6), " scale s=",sf[2], " log a=",precision(log(a),5)," log b=",precision(log(b),5));
  print("   h = ", precision([G[1,1],G[2,2],G[3,3]],5), "  2<ab>,2<ac>,2<bc> = ", precision([2*G[1,2],2*G[1,3],2*G[2,3]],5));
};
one(7,9); one(44,71); one(101,1000); one(1009,1013); one(10007,3); one(100003,100019); one(1000003,7);one(2^20,3^13);
quit
