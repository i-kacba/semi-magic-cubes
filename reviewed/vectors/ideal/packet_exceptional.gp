\\ Exceptional pattern of the rank-one packet argument: the three cell points are P, 2P, eps*3P.
\\ On y^2 = x^3 + k the relation y1 y2 + y1 y3 + y2 y3 = -k becomes one equation in t = x^3/k (weights).
\\ Work with k = 1 and y^2 = x^3 + 1; y(2P) = y*r2(x), y(3P) = y*r3(x).
{
  my(Y2 = x^3 + 1, lam, x2, r2, mu, x3, r3);
  \\ doubling: lambda = 3x^2/(2y)  ->  lambda = y * 3x^2/(2 Y2)
  my(l2 = 3*x^2/(2*Y2));                 \\ lambda / y
  x2 = l2^2*Y2 - 2*x;
  r2 = l2*(x - x2) - 1;                  \\ y2 / y
  my(m = (r2 - 1)/(x2 - x));             \\ mu / y
  x3 = m^2*Y2 - x - x2;
  r3 = m*(x - x3) - 1;                   \\ y3 / y
  foreach([1, -1], eps,
    my(F = Y2*(r2 + eps*r3*(1 + r2)) + 1, num = numerator(F), f);
    f = factor(num);
    print("eps = ", eps, ": degree of the eliminant in x = ", poldegree(num));
    for(i = 1, matsize(f)[1], print("   factor ", f[i,1], "  ^", f[i,2]));
    print("   rational roots in x: ", nfroots(, num)));
}
quit
