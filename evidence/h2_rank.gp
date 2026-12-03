\\ Rank of J(H2), H2: h^2 = v^6 + (4p-2q) v^3 + q^2, p = 152551, q = 8727992.
\\ Exact checks in PARI/GP (run through cypari2: python3 h2_rank_run.py h2_rank.gp).
\\
\\ J(H2) ~ A+ = trace-zero part of Res_{K/Q} E+, K = Q(th), th^3 = M = 1090999 = q/8,
\\ E+: y^2 = x^3 + (3x + t)^2, t = 4(q-p)/q.  rank E+(Q) = 0, so rank J(H2)(Q) = rank E+(K)
\\ = rank E'(K) for the 3-isogenous E' = E+/<(0,t)>.  E' has the plane cubic model
\\   C1: n^3 - m^3 - 6 m n = 2 t        (origin O = (1:1:0), a flex; E'(Q) = {O})
\\ with phihat: C1 -> E+, (m, n) -> (m n, 3 m n + t + m^3).
\\ Every P in E'(K) has trace O, so P and its conjugates lie on a rational line.

p = 152551; q = 8727992; M = q / 8; t = 4*(q - p)/q;
Kpol = y^3 - M; bnf = bnfinit(Kpol, 1); th = Mod(y, Kpol);
Eplus = [0, 9, 0, 6*t, t^2];  EK = ellinit(Eplus, bnf);

\\ ---------------------------------------------------------------- 1. parity
{
print("== root numbers  w(A) = w(E/Q) * w(E/K) for the trace-zero parts");
foreach([["H1", 4*q - 2*p, p, p], ["H2", 4*p - 2*q, q, M], ["H3", -2*(p + q), q - p, q - p]], c,
  my(a = c[2], b = c[3], nf = nfinit(x^3 - c[4]));
  foreach([2 - a/b, a/b + 2], tt,
    my(ai = [0, 9, 0, 6*tt, tt^2], wq = ellrootno(ellinit(ai)), wk = ellrootno(ellinit(ai, nf)));
    print("  ", c[1], " t = ", tt, ":  w(E/Q) = ", wq, "  w(E/K) = ", wk, "  w(trace-zero) = ", wq*wk)));
}

\\ ---------------------------------------------------------------- 2. points on C1
C1(P) = P[2]^3 - P[1]^3 - 6*P[1]*P[2] - 2*t;
\\ from a rational point (X:Y:Z:W) of C10: Y^3 - X^3 = p W^3, Z^3 - X^3 = q W^3
fromC10(X, Y, Z, W) = [Y*Z/(X*W*th), 2*Y/X + Z/(W*th)];
\\ from a rational Hessian pair (h1, h2) of a line whose section has field K:
\\ the section is G(h1) + s^3 G(h2) = 0, so s = (-G(h1)/G(h2))^(1/3) in K.
Gf(v) = 8203*v[2]^3 - 8203*v[1]^3 - 49218*v[1]*v[2]*v[3] - 64477*v[3]^3;
{
fromHess(h1, h2) =
  my(rho = -Gf(h1)/Gf(h2), s = 0);
  for (e = 1, 2, my(k = rho / M^e); if (ispower(k, 3, &k), s = k * th^e));
  if (s == 0, error("section field is not K"));
  my(P = h1 + s*h2); [P[1]/P[3], P[2]/P[3]];
}
phihat(P) = [P[1]*P[2], 3*P[1]*P[2] + t + P[1]^3];

QA = fromC10(24, 55, 206, 1); QB = fromC10(115, 178, 619, 3);
print("== QA, QB on C1: ", C1(QA) == 0, " ", C1(QB) == 0);
print("   QA via Hessian pair agrees: ", fromHess([0,55,12], [55,24,0]) == QA);
PTS = [QA, QB];
\\ append further points here, e.g. PTS = concat(PTS, [fromHess(h1, h2)]);

\\ ---------------------------------------------------------------- 3. independence
\\ E+(K)[2] = 0 (the 2-division cubic has no root in K), so points independent in
\\ E+(K)/2E+(K) are Z-independent.  Test the images in E+(F_l)/2 at degree-one primes.
red(z, l, r) = Mod(subst(lift(z), y, r), l);
{
mod2rank(Ps, nprimes) =
  my(rows = List(), cnt = 0, R = Ps);
  forprime (l = 5, 10^5,
    if (cnt >= nprimes, break);
    if (denominator(t) % l == 0 || numerator(t) % l == 0 || numerator(ellinit(Eplus).disc) % l == 0, next);
    my(rs = polrootsmod(Kpol, l));
    for (k = 1, #rs,
      my(r = lift(rs[k]), Ep = ellinit(Eplus, l), G = ellgroup(Ep, 0, 1), cyc = G[2], gen = G[3]);
      if (cyc[1] % 2, next);
      my(ok = 1, row = vector(#R));
      for (i = 1, #R,
        my(P = phihat(R[i]));
        if (denominator(content(lift(P[1]))) % l == 0 || denominator(content(lift(P[2]))) % l == 0, ok = 0; break);
        my(Pl = [red(P[1], l, r), red(P[2], l, r)]);
        \\ image in E(F_l)/2E(F_l): coordinate of discrete log on the even cyclic factors
        my(dl = ellgroupdlog(Ep, Pl, G)); row[i] = dl);
      if (!ok, next);
      for (j = 1, #cyc, if (cyc[j] % 2 == 0, listput(rows, vector(#R, i, row[i][j] % 2))));
      cnt++));
  my(Mt = matrix(#rows, #R, i, j, Mod(rows[i][j], 2)));
  [cnt, matrank(Mt)];
}
{
ellgroupdlog(Ep, Pt, G) =
  my(cyc = G[2], gen = G[3]);
  if (Pt == [0], return(vector(#cyc)));
  if (#cyc == 1, return([elllog(Ep, Pt, gen[1], cyc[1])]));
  for (j = 0, cyc[2] - 1,
    my(Y = elladd(Ep, Pt, ellmul(Ep, gen[2], -j)));
    if (Y == [0], return([0, j]));
    my(i = iferr(elllog(Ep, Y, gen[1], cyc[1]), E, -1));
    if (i >= 0 && ellmul(Ep, gen[1], i) == Y, return([i, j])));
  error("dlog");
}
r2 = mod2rank(PTS, 30);
print("== ", #PTS, " points; rank of their images in prod E+(F_l)/2 over ", r2[1], " primes: ", r2[2]);
print("   height matrix on E'(K)-images (E+ heights / 3): ", ellheightmatrix(EK, apply(phihat, PTS)) / 3);
