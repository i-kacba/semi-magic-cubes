\\ Which Kummer class in Q(sqrt D)^*/cubes gives the cubic field cut on the Fermat cubic
\\ by the rational line a x + b y + c z = 0 ?  Candidates: the three cell classes z_k and the
\\ "difference class" z_i / z_j (fourth line of the plane they span).
\\ An element mu of norm n^3 in Q(sqrt D) gives the cubic t^3 - 3 n t - Tr(mu).
kc(mu,n)= x^3 - 3*n*x - trace(mu);
iso(F,G)= if(polisirreducible(G), nfisisom(F,G)!=0, "red");
chk(a,b,c)={
  my(u0=a^3,u1=b^3,u2=c^3,D,s,z0,z1,z2,FU,out);
  D = u0^2+u1^2+u2^2-2*u0*u1-2*u1*u2-2*u2*u0;
  s = Mod(y, y^2-D);
  z2=(u0+u1-u2+s)/2; z0=(u1+u2-u0+s)/2; z1=(u0+u2-u1+s)/2;
  FU = u2*(x^3+1)-(a*x+b)^3;
  if(!polisirreducible(FU), return("FU reducible"));
  out = vector(5);
  out[1] = iso(FU, kc(z2, a*b));
  out[2] = iso(FU, kc(z0, b*c));
  out[3] = iso(FU, kc(z1, a*c));
  out[4] = iso(FU, kc(z2*z0, a*b^2*c));
  out[5] = iso(FU, kc(z2*conj(z0), a*b^2*c));
  [D, out]
}
{
  forvec(v=[[2,9],[2,9],[2,9]], if(v[1]<v[2] && v[2]<v[3] && gcd(v[1],gcd(v[2],v[3]))==1 && v[1]+v[2]+v[3]<15, print(v," ",chk(v[1],v[2],v[3]))));
}
quit
