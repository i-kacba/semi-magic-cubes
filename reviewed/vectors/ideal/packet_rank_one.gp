\\ Packet relation in rank one.  For a transversal of a cube grid the three cell points on the class model
\\ E_16d : Y^2 = X^3 + 16 d satisfy  y1 y2 + y1 y3 + y2 y3 = -16 d.   If E_16d(Q) = Z.G the points are n_i G.
\\ (1) brute force: all index triples with 1 <= |n_i| <= N;  (2) the valuation statement used in the argument:
\\ for a prime p | B_c not dividing B_a B_b, the relation forces v_p(y_a + y_b) >= 3 v_p(B_c).
default(parisize, 400000000);
N = 36;
test(d) = {
  my(E = ellinit([0,0,0,0,16*d]), R = ellrank(E), G, Y, sol = 0, exc = 0);
  if(R[1] != 1 || R[2] != 1 || #elltors(E)[2] > 0, return(Str("d=", d, ": skipped (rank bounds ", R[1], ",", R[2], ", torsion ", elltors(E)[1], ")")));
  G = ellsaturation(E, R[4], 200)[1];
  Y = vector(N, n, ellmul(E, G, n)[2]);
  my(yy(n) = if(n > 0, Y[n], -Y[-n]));
  forvec(v = [[1,N],[-N,N],[-N,N]],                    \\ a > 0 by the symmetry G -> -G, a <= |b| <= |c|
    my(a = v[1], b = v[2], c = v[3]);
    if(b == 0 || c == 0 || abs(b) < a || abs(c) < abs(b), next);
    if(yy(a)*yy(b) + yy(a)*yy(c) + yy(b)*yy(c) == -16*d, sol++; print("  d=", d, " solution indices ", [a,b,c])));
  Str("d=", d, ": generator ", G, "  hhat=", precision(ellheight(E, G), 9), "  solutions with |n| <= ", N, ": ", sol)
}
{
  foreach([3, 5, 7, 8, 12, 13, 14, 17, -18, -28, -45, -60], d, print(test(d)));
}
quit
