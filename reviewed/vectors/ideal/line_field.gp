\\ Is the cubic field cut on the Fermat cubic by the rational line a x + b y + c z = 0
\\ the same as one of the three "cell cubics" t^3 - 3 u t - L of the triple (a^3,b^3,c^3)?
chk(a,b,c)={
  my(A=a^3,B=b^3,C=c^3,FU,cells,res=[]);
  FU = C*(x^3+1) - (a*x+b)^3;
  if(!polisirreducible(FU), return("FU reducible"));
  cells = [ x^3-3*a*b*x-(C-A-B), x^3-3*b*c*x-(A-B-C), x^3-3*a*c*x-(B-A-C) ];
  for(i=1,3, if(polisirreducible(cells[i]), res=concat(res, [nfisisom(FU,cells[i])!=0]), res=concat(res,["red"])));
  res
}
{
  forvec(v=[[2,9],[2,9],[2,9]], if(v[1]<v[2] && v[2]<v[3] && gcd(v[1],gcd(v[2],v[3]))==1 && v[1]+v[2]+v[3]<16, print(v," ",chk(v[1],v[2],v[3]))));
}
quit
