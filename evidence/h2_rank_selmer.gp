\\ Tame part of the phi-Selmer group for E'(K)/phi(E+(K)), phi: E+ -> E' (kernel <(0,t)>).
\\ E' shifted (x -> x + 12) is Y^2 = X^3 - 3(3X + bh)^2, bh = -3441/16406 (Cohen-Pazuki form);
\\ the Kummer map is alpha(P) = Y - s(3X + bh) in M = K(s), s^2 = -3, with norm a cube in K.
\\ Classes are compared by fingerprints (valuations at S mod 3 and cubic residue characters at
\\ 90 auxiliary primes; rank 28 = dim M(S,3) is checked).  Local images at the tame bad places
\\ are sampled from local points and checked against 1 + ord_3 c(E') - ord_3 c(E+).
\\ The conditions at the places above 3 are NOT imposed, so the result is an upper bound.
m = 1090999; bh = -3441/16406;
bnfK = bnfinit(y^3 - m, 1);
req = rnfequation(bnfK, x^2 + 3, 1);
Mpol = subst(req[1], x, 'u); thM = Mod(subst(lift(req[2]), x, 'u), Mpol); kk = req[3];
BM = bnfinit(Mpol, 1);
sM = Mod('u, Mpol) - kk*thM;                  \\ s = root of x^2+3 in M
if (sM^2 != -3 || thM^3 != m, error("embedding"));
print("M: ", Mpol, "  Cl(M) = ", BM.cyc, "  reg = ", BM.reg);
toM(z) = subst(lift(z), y, thM);              \\ K element (poly in y or Mod) -> M
\\ Galois automorphism of M over K: s -> -s
auts = nfgaloisconj(BM);
sig = 0; for (i = 1, #auts, my(a = auts[i]); if (a != 'u && nfgaloisapply(BM, a, lift(thM)) == lift(thM) && nfgaloisapply(BM, a, lift(sM)) == -lift(sM), sig = a));
if (sig == 0, error("no sigma"));
zM = (-1 + sM)/2;                             \\ primitive cube root of unity in M
Slist = [3, 7, 13, 31, 37, 61, 151, 631];
PS = concat(apply(p -> idealprimedec(BM, p), Slist));
U = bnfunits(BM, PS);                         \\ S-units (factored)
gens = U[1];                                \\ S-units, fundamental units, torsion (factored)
ng = #gens; print("#generators of M(S,3): ", ng);
read("h2_rank_points.gp");
alphahat(P) = my(X = toM(P[1]) + 12, Y = toM(P[2])); Y - sM*(3*X + bh);
alphahatQA0 = alphahat(QA); alphahatQB0 = alphahat(QB);
\\ ----------------------------------------------------------- fingerprints
\\ auxiliary degree-one primes q of M outside S; chi_q(a) = dlog of a^((q-1)/3) base zeta mod q
{
auxprimes(n, avoid) =
  my(L = List());
  forprime (p = 7, 10^6,
    if (p % 3 != 1 || vecsearch(Slist, p), next);
    my(dec = idealprimedec(BM, p));
    for (j = 1, #dec, my(pr = dec[j]);
      if (pr.f != 1, next);
      if (#avoid && vecsum(apply(a -> nfeltval(BM, a, pr) != 0, avoid)), next);
      listput(L, [pr, nfmodprinit(BM, pr)]));
    if (#L >= n, break));
  Vec(L);
}
{
chi(a, Q) =
  my(pr = Q[1], mp = Q[2], p = pr.p, r = nfmodpr(BM, a, mp), z = nfmodpr(BM, zM, mp));
  my(e = r^((p-1)/3));
  if (e == 1, 0, if (e == z, 1, if (e == z^2, 2, error("chi"))));
}
SM = PS;
fp(a, AUX) = concat(vector(#SM, i, nfeltval(BM, a, SM[i]) % 3), vector(#AUX, i, chi(a, AUX[i])));

AUX = auxprimes(90, [alphahatQA0, alphahatQB0]);
FG = matrix(#SM + #AUX, ng, i, j, 0);
{ for (j = 1, ng, FG[, j] = fp(gens[j], AUX)~); }
print("fingerprint rank of the ", ng, " generators: ", matrank(FG * Mod(1,3)), "  (#aux ", #AUX, ")");
\\ sigma on factored elements
sigapp(a) = if (type(a) == "t_MAT", matrix(#a~, 2, i, j, if (j == 1, nfgaloisapply(BM, sig, a[i,1]), a[i,2])), nfgaloisapply(BM, sig, a));
FS = matrix(#SM + #AUX, ng, i, j, 0);
{ for (j = 1, ng, FS[, j] = fp(sigapp(gens[j]), AUX)~); }
N1 = matker((FG + FS) * Mod(1,3));
print("dim M(S,3)_{N=1} = ", #N1);
\\ ----------------------------------------------------------- local conditions at tame places
Eplus = [0, 9, 0, 6*64477/16406, (64477/16406)^2];
EKp = ellinit(Eplus, bnfK); EKq = ellinit(Ep, bnfK);
{
locmap(a, P, pi, mp) =
  my(v = nfeltval(BM, a, P), b = if (type(a) == "t_MAT", matconcat([a; [pi, -v]]), a / pi^v));
  my(r = nfmodpr(BM, b, mp), z = nfmodpr(BM, zM, mp), q = P.p^P.f, e = r^((q-1)/3));
  [v % 3, if (e == 1, 0, if (e == z, 1, if (e == z^2, 2, error("chi"))))];
}
resch(r, z, q) = my(e = r^((q-1)/3)); if (e == 1, 0, if (e == z, 1, if (e == z^2, 2, error("chi2"))));
{
localimage(P, pi, mp, ntries) =
  my(W = List(), z = nfmodpr(BM, zM, mp), q = P.p^P.f);
  for (tr = 1, ntries,
    my(j = random(7) - 2, r = vector(3, i, random(2*P.p^2+1) - P.p^2));
    my(x = Mod(r[1] + r[2]*y + r[3]*y^2, y^3 - m), xm = toM(x) * pi^j);
    if (xm == 0, next);
    my(L = 3*xm + bh, g = xm^3 - 3*L^2);
    if (g == 0, next);
    my(vg = nfeltval(BM, g, P)); if (vg % 2, next);
    my(gu = nfmodpr(BM, g / pi^vg, mp)); if (!issquare(gu), next);
    my(y0 = sqrt(gu), k = vg / 2, l = if (L == 0, 10^9, nfeltval(BM, L, P)));
    my(sL0 = if (L == 0, 0, nfmodpr(BM, sM * L / pi^l, mp)));
    foreach([y0, -y0], yy,
      my(c);
      if (k < l, c = [k % 3, resch(yy, z, q)],
        if (k > l, c = [l % 3, resch(-sL0, z, q)],
          my(d = yy - sL0);
          if (d != 0, c = [k % 3, resch(d, z, q)], c = [(-k) % 3, (-resch(2*yy, z, q)) % 3])));
      listput(W, c)));
  if (#W == 0, print("   no local samples!"); return(matrix(2,0)));
  my(Wm = matrix(2, #W, i, j, W[j][i]) * Mod(1,3)); matimage(Wm);
}
CONDS = List();
{
foreach([7, 13, 31, 37, 61, 151, 631], p,
  my(decK = idealprimedec(bnfK, p), decM = idealprimedec(BM, p));
  foreach(decK, pk,
    \\ uniformiser of pk in K
    my(pi = if (pk.e == 1, p, nfbasistoalg(bnfK, pk.gen[2])));
    if (nfeltval(bnfK, pi, pk) != 1, error("uniformiser"));
    my(piM = toM(pi));
    \\ a prime of M above pk: valuation of piM equals 1 and v(pk-generator)>0
    my(PM = 0); foreach(decM, pm, if (nfeltval(BM, toM(nfbasistoalg(bnfK, pk.gen[2])), pm) > 0 && nfeltval(BM, piM, pm) == 1 && PM == 0, PM = pm));
    if (PM == 0, error("no prime above"));
    my(mp = nfmodprinit(BM, PM), W = localimage(PM, piM, mp, 400));
    my(cp = elllocalred(EKp, pk)[4], cq = elllocalred(EKq, pk)[4]);
    my(expect = 1 + valuation(cq, 3) - valuation(cp, 3));
    print("p = ", p, " (e=", pk.e, ", f=", pk.f, "): local image dim ", matrank(W), "  expected ", expect, "  [c(E+), c(E')] = ", [cp, cq]);
    \\ conditions: annihilator of W in F_3^2
    my(ann = if (matrank(W) == 0, matid(2) * Mod(1,3), matker(W~)));
    my(Lg = matrix(2, ng, i, j, 0)); for (j = 1, ng, Lg[, j] = locmap(gens[j], PM, piM, mp)~);
    for (c = 1, #ann, listput(CONDS, ann[, c]~ * Lg * Mod(1,3)));
    my(lA = locmap(alphahat(QA), PM, piM, mp), lB = locmap(alphahat(QB), PM, piM, mp));
    print("    QA, QB local classes: ", lA, " ", lB, "  in image: ", matrank(matconcat([W, Mod(lA~,3)])) == matrank(W), matrank(matconcat([W, Mod(lB~,3)])) == matrank(W))));
}
C = matrix(#CONDS, ng, i, j, CONDS[i][j]);
print("conditions: ", matsize(C), "  rank on M(S,3): ", matrank(C), "  rank on N1: ", matrank(C*N1));
SELB = N1 * matker(C * N1);
print("dim Sel' (N=1 + tame local conditions; 3 not imposed) = ", #SELB);
\\ express alphahat(QA), alphahat(QB) in generator coordinates
eA = matsolvemod(FG, 3, fp(alphahat(QA), AUX)~); eB = matsolvemod(FG, 3, fp(alphahat(QB), AUX)~);
print("QA, QB coordinates found: ", type(eA) != "t_INT", type(eB) != "t_INT");
print("QA, QB in Sel': ", matrank(matconcat([SELB, Mod(eA,3)])) == #SELB, matrank(matconcat([SELB, Mod(eB,3)])) == #SELB, "   independent: ", matrank(Mod(matconcat([eA, eB]),3)));
