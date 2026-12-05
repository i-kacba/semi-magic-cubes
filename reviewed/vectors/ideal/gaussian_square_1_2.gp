\\ The quartic of ../special/REPORT.md section 13 descends to the conic U^2 + 15 V^2 + W^2 = 0, which has
\\ points over Q(i).  Take w = i, i.e. t = (1+3i)/10: the nine roots, divided by the first, should lie in Q(i)
\\ and give a semi-magic square of nine cubes of Gaussian rationals.  Numerical recognition, then exact check.
default(realprecision, 200);
a = (-3 + I*sqrt(15))/6; ab = -1-a;
p0(t) = 86*t^4-52*t^3+54*t^2-8*t+1;
p1(t) = 55*t^4-60*t^3+5*t;
p2(t) = (77*t^4+136*t^3-42*t^2-11*t+2)/3;
v0(b,t) = (40*b-23)*t^4-(148*b+48)*t^3+(42*b-6)*t^2-(16*b+4)*t+b;
v1(b,t) = (-110*b-22)*t^4+(32*b+35)*t^3-(3*b+12)*t^2-(b+2)*t+b+1;
v2(b,t) = (110*b+308/3)*t^4-(32*b+149/3)*t^3+(3*b-2)*t^2+(b+10/3)*t-b-1/3;
grid(t) = [p0(t), v0(a,t), v0(ab,t); p1(t), v1(a,t), v1(ab,t); p2(t), v2(a,t), v2(ab,t)];
rec(z) = bestappr(real(z), 10^30) + I*bestappr(imag(z), 10^30);
{
  my(sp=1/2, u=I*(15*sp^2-1)/(15*sp^2+1), v=-2*I*sp/(15*sp^2+1), w=u+v*I*sqrt(15), t=(3*w+1)/10, G=grid(t), C, err=0, den=1, Cz, M, S, ok=1);
  print("conic point check u^2+15v^2+1 = ", u^2+15*v^2+1);
  C = matrix(3,3,i,j, rec(G[i,j]/G[1,1]));
  for(i=1,3,for(j=1,3, err=max(err, abs(C[i,j]-G[i,j]/G[1,1]))));
  print("max recognition error: ", err);
  for(i=1,3,for(j=1,3, den=lcm(den, lcm(denominator(real(C[i,j])), denominator(imag(C[i,j]))))));
  Cz = den*C;                                    \\ Gaussian integer roots
  print("roots (Gaussian integers, common scale ", den, "):"); for(i=1,3, print(Cz[i,]));
  M = matrix(3,3,i,j, Cz[i,j]^3);                \\ exact Gaussian integer arithmetic from here on
  for(i=1,3,for(k=i+1,3,for(j=1,3,for(l=j+1,3, if(M[i,j]-M[i,l]-M[k,j]+M[k,l]!=0, ok=0)))));
  print("additive grid exactly: ", ok);
  \\ semi-magic square A: rows and columns are the transversals of M
  my(A=matrix(3,3,r,s, M[(1+(r-1)+2*(s-1))%3+1, ((r-1)+(s-1))%3+1]));
  print("semi-magic square of cubes (cells = cubes of the Gaussian integers below):");
  my(Ar=matrix(3,3,r,s, Cz[(1+(r-1)+2*(s-1))%3+1, ((r-1)+(s-1))%3+1]));
  for(r=1,3, print(Ar[r,]));
  print("row sums: ", vector(3,r, A[r,1]+A[r,2]+A[r,3]));
  print("column sums: ", vector(3,s, A[1,s]+A[2,s]+A[3,s]));
  print("nine cells distinct: ", #Set(concat(Vec(A)))==9, "   gcd of norms of roots: ", gcd(apply(norm, concat(Vec(Cz)))));
}
quit
