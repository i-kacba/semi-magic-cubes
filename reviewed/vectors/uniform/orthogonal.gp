\\ Numerical check of the twist-orthogonality lemma (REPORT.md section 2).
\\ Two rational lines a x + b y + c z = 0 through the Fermat cubic x^3 + y^3 + z^3 = 0 with the
\\ same square class of D = lambda(a^3,b^3,c^3) and different (non-inverse) cubic classes give
\\ cubic points P, P' on E: Y^2 = X^3 - 432.  The Neron-Tate pairing <P, P'> must vanish,
\\ also against every conjugate, while each point has positive height.
\\ Fermat (x:y:z) -> Weierstrass: with u = -x/z, v = -y/z (u^3 + v^3 = 1):
\\   X = 12/(u+v), Y = 36 (u-v)/(u+v).
default(realprecision, 38);
lam(A, B, C) = A^2 + B^2 + C^2 - 2*A*B - 2*B*C - 2*C*A;
linepol(a, b, c) = c^3*(t^3 + 1) - (a*t + b)^3;          \\ affine chart y = 1, x = t
{
  my(found = [], d, L, f);
  \\ search small scalene triples sharing a square class
  L = List();
  for (a = 1, 9, for (b = a + 1, 10, for (c = b + 1, 11,
    if (gcd([a, b, c]) > 1, next);
    f = linepol(a, b, c);
    if (!polisirreducible(f), next);
    listput(L, [core(lam(a^3, b^3, c^3)), a, b, c]))));
  L = vecsort(Vec(L));
  for (i = 1, #L - 1,
    if (L[i][1] == L[i+1][1] && #found < 3, found = concat(found, [[L[i], L[i+1]]])));
  print("pairs of lines with equal square class d: ", found);
  for (n = 1, #found,
    my(l1 = found[n][1], l2 = found[n][2], f1, f2, K1, K2, R, nf, E, emb, P = vector(2), h, hs, hd, pr,
       iso1, iso2);
    f1 = linepol(l1[2], l1[3], l1[4]); f2 = linepol(l2[2], l2[3], l2[4]);
    \\ monic models: root s = lc * t
    my(c1 = pollead(f1), c2 = pollead(f2));
    f1 = c1^2*subst(f1, t, t/c1); f2 = c2^2*subst(f2, t, t/c2);
    K1 = nfinit(subst(f1, t, y)); K2 = nfinit(subst(f2, t, y));
    iso1 = nfisisom(K1, K2);
    print("d = ", l1[1], "; lines ", l1[2..4], ", ", l2[2..4], "; cubic fields isomorphic: ", iso1 != 0,
          "; field discriminants ", K1.disc, ", ", K2.disc);
    R = polcompositum(f1, f2, 1)[1];                    \\ [poly, root of f1, root of f2, k]
    nf = nfinit(R[1]);
    E = ellinit([0, 0, 0, 0, -432], nf);
    for (m = 1, 2,
      my(abc = if (m == 1, l1[2..4], l2[2..4]), tt = R[m + 1]/if (m == 1, c1, c2), xx, zz, u, v, X, Y);
      \\ point (x:y:z) = (t : 1 : -(a t + b)/c)
      xx = tt; zz = -(abc[1]*tt + abc[2])/abc[3];
      u = -xx/zz; v = -1/zz;
      X = 12/(u + v); Y = 36*(u - v)/(u + v);
      P[m] = [X, Y];
      if (!ellisoncurve(E, P[m]), error("point not on curve")));
    h = [ellheight(E, P[1]), ellheight(E, P[2])];
    hs = ellheight(E, elladd(E, P[1], P[2]));
    hd = ellheight(E, ellsub(E, P[1], P[2]));
    pr = (hs - hd)/4;
    print("   heights: ", h[1], "  ", h[2]);
    print("   <P,P'> = (h(P+P') - h(P-P'))/4 = ", pr, "   parallelogram defect: ",
          hs + hd - 2*h[1] - 2*h[2]);
    print("   |cos angle| = ", abs(pr)/sqrt(h[1]*h[2])));
}
quit
