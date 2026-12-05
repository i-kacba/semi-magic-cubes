\\ Spot checks of ../zerorow2/REPORT.md.
\\ (1) The two CM points over the cubic fields for d = 173 and d = 182 lie on y^2 + y = x^3 - 7 and are not torsion.
\\ (2) Rational points of small height on the three genus-two curves h^2 = a^6 - 2 l a^3 + d (integral models).
chk(pol, X, Y) = {
  my(t = Mod(y, pol), x0 = subst(X, T, t), y0 = subst(Y, T, t), nf = nfinit(pol), E = ellinit([0,0,1,0,-7], nf), P = [x0, y0]);
  [y0^2 + y0 - x0^3 + 7 == 0, ellisoncurve(E, P), ellmul(E, P, 18) != [0]]
}
print("d=173: ", chk(y^3 - y^2 - 4*y + 7, 30*T^2 - 93*T + 87, -609*T^2 + 1962*T - 1916));
print("d=182: ", chk(y^3 - y^2 + 13*y - 9, (57*T^2 - 33*T + 741)/13, (-11079*T^2 + 2484*T - 143359)/338));
{
  my(L = [[-45, -23], [370, -6848], [-272, 69984]]);
  for(i = 1, 3, my(f = x^6 - 2*L[i][1]*x^3 + L[i][2], pts = hyperellratpoints(f, 200000));
    print("f = ", f, "  rational points of height <= 200000: ", pts));
}
quit
