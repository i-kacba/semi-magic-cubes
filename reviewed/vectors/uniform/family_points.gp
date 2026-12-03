\\ Sample rational points on the gap curves y^3 - x^3 = g used in family.py.
\\ Output lines: tag g x y   (x, y rationals with y^3 - x^3 = g).
\\ Model: u = y, v = -x, u^3 + v^3 = g  <->  Y^2 = X^3 - 432 g^2,
\\        X = 12 g/(u+v), Y = 36 g (u-v)/(u+v);  u = (36 g + Y)/(6 X), v = (36 g - Y)/(6 X).
toW(g, x, y) = my(u = y, v = -x); [12*g/(u+v), 36*g*(u-v)/(u+v)];
fromW(g, Pt) = my(X = Pt[1], Y = Pt[2], u, v); u = (36*g + Y)/(6*X); v = (36*g - Y)/(6*X); [-v, u];
emit(tag, g, Pt) = {
  my(xy);
  if (Pt == [0] || Pt[1] == 0, return);
  xy = fromW(g, Pt);
  if (xy[2]^3 - xy[1]^3 != g, error("bad point"));
  print(tag, " ", g, " ", xy[1], " ", xy[2]);
};
{
  \\ family A: g = 7, generator (x,y) = (1,2); multiples n = 1..9 and their negatives
  my(g = 7, E = ellinit([0, -432*g^2]), G = toW(g, 1, 2), Pt);
  for (n = 1, 9,
    Pt = ellmul(E, G, n);
    emit("A", g, Pt); emit("A", g, ellneg(E, Pt)));
  \\ family B: control 1, g1 = 165^3 - 72^3, three known points
  g = 165^3 - 72^3;
  E = ellinit([0, -432*g^2]);
  my(P1 = toW(g, 72, 165), P2 = toW(g, 115, 178), P3 = toW(g, 675, 678));
  forvec (k = [[-2, 2], [-2, 2], [-2, 2]],
    Pt = elladd(E, elladd(E, ellmul(E, P1, k[1]), ellmul(E, P2, k[2])), ellmul(E, P3, k[3]));
    emit("B", g, Pt));
}
quit
