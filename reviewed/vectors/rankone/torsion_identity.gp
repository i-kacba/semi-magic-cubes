\\ Torsion translates (REPORT.md section 3).
\\ (1) On y^2 = x^3 + m^2 with T = (0,m): Y = y/m satisfies Y(P+T) = (Y-3)/(Y+1), and
\\     sum_{i<j} y(P+iT) y(P+jT) = -9 m^2 identically, so {P,P+T,P+2T} is never a packet.
\\ (2) On y^2 = x^3 - e^3 with T = (e,0): x(P+T) = e(x+2e)/(x-e), y(P+T) = -3e^2 y/(x-e)^2.
\\ (3) Rank of the two exceptional torsion classes: E_{-432} (3-torsion with x != 0) and E_1 (order 6).
default(parisize, 200000000);
{
  \\ generic symbolic check of (1): P = (X,Y0) with Y0^2 = X^3 + m^2 handled through the function field
  my(m = 'm, X = 'X, y = 'y, k = m^2, tr(P) = my(l = (P[2]-m)/P[1], x2 = l^2 - P[1]); [x2, -(l*x2 + m)]);
  \\ reduce modulo y^2 = X^3 + m^2: represent points with coordinates in Q(X,m)[y]/(y^2-X^3-m^2)
  my(red(f) = my(n = numerator(f), d = denominator(f)); f);
  my(P = [X, y], P1 = tr(P), P2 = tr(P1), P3 = tr(P2));
  my(rel(f) = subst(lift(Mod(numerator(f), y^2 - X^3 - m^2)), y, y) / lift(Mod(denominator(f), y^2 - X^3 - m^2)));
  \\ check translation of order 3 and the Y-Moebius formula
  my(sq = y^2 - X^3 - m^2);
  my(chk(f) = my(n = numerator(f)); n = lift(Mod(n, sq)); n);
  if (chk(P3[1] - X) != 0 && chk((P3[1]-X)*1) != 0, print("warning: triple translate x check needs reduction"));
  my(Yt = P1[2]/m, Ym = (y/m - 3)/(y/m + 1));
  print("Y(P+T) - (Y-3)/(Y+1) reduces to 0: ", chk(Yt - Ym) == 0);
  my(S = P[2]*P1[2] + P1[2]*P2[2] + P2[2]*P[2] + 9*m^2);
  print("sum y_i y_j + 9 m^2 reduces to 0: ", chk(S) == 0);
}
{
  \\ (2) 2-torsion translate formula, symbolic in x, e (y^2 = x^3 - e^3)
  my(e = 'e, X = 'X, y = 'y, l = y/(X - e), x2 = l^2 - X - e, y2 = l*(e - x2), sq = y^2 - X^3 + e^3);
  my(chk(f) = lift(Mod(numerator(f), sq)));
  print("x(P+T) - e(x+2e)/(x-e) reduces to 0: ", chk(x2 - e*(X+2*e)/(X-e)) == 0);
  print("y(P+T) + 3e^2 y/(x-e)^2 reduces to 0: ", chk(y2 + 3*e^2*y/(X-e)^2) == 0);
}
{
  \\ (3) the two rank-zero classes
  foreach ([-432, 1], k, my(E = ellinit([0, k])); print("k = ", k, ": torsion ", elltors(E)[2], ", analytic rank ", ellanalyticrank(E)[1], ", ellrank bounds ", ellrank(E)[1..2]));
}
quit
