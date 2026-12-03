\\ 3-parity of the 3^oo-Selmer rank via the isogeny phi: E -> E' = E/<T>, T = (0,t):
\\   rk_3(E/F) == sum_v ord_3( #coker(phi: E(F_v) -> E'(F_v)) / #ker(...) )   (mod 2)
\\ (Cassels; T. & V. Dokchitser, Root numbers and parity of ranks of elliptic curves, 2011).
\\ Local terms: v finite: c_v(E')/c_v(E) * ||phi'(0)||_v^-1 (Schaefer), with phi'(0) = u_v(E')/u_v(E)
\\ for the scalings u_v to minimal models (Velu's isogeny satisfies phi^* omega' = omega);
\\ v archimedean: #coker / #ker = 1/3 or 2/3 (T is real), so ord_3 = -1.
\\ E: y^2 = x^3 + (3x + t)^2 for the genus-2 quotients h^2 = v^6 + a v^3 + b^2, t = 2 - a/b.
p = 152551; q = 8727992;
{
velucheck(E, Ep) =
  \\ phi normalised <=> period lattice of E is an index-3 sublattice of that of E'
  my(w = ellperiods(E), wp = ellperiods(Ep), M = matsolve(Mat([real(wp[1]), real(wp[2]); imag(wp[1]), imag(wp[2])]), Mat([real(w[1]), real(w[2]); imag(w[1]), imag(w[2])])));
  my(Mi = round(M)); if (normlp(Vec(M - Mi), oo) > 1e-20, return(0)); abs(matdet(Mi));
}
{
parity3(t, F) =
  my(ai = [0, 9, 0, 6*t, t^2], Eq = ellinit(ai), iso = ellisogeny(Eq, [0, t]), ap = iso[1]);
  my(nf = if (F == 0, 0, F), E = if (nf, ellinit(ai, nf), Eq), Ep = if (nf, ellinit(ap, nf), ellinit(ap)));
  my(idx = velucheck(Eq, ellinit(ap)));
  if (idx != 3, error("isogeny not normalised: index ", idx));
  my(bad = factor(numerator(ellglobalred(Eq)[1]))[, 1], tot = 0, rows = List());
  bad = setunion(Set(bad~), [3]);
  foreach(bad, l,
    my(dec = if (nf, idealprimedec(nf, l), [l]));
    foreach(dec, pr,
      my(rE = elllocalred(E, pr), rP = elllocalred(Ep, pr));
      my(cE = rE[4], cP = rP[4], f = if (nf, pr.f, 1));
      my(vu = if (nf, idealval(nf, rP[3][1], pr) - idealval(nf, rE[3][1], pr), valuation(rP[3][1], l) - valuation(rE[3][1], l)));
      my(term = valuation(cP, 3) - valuation(cE, 3) + if (l == 3, f * vu * if (nf, 1, 1), 0));
      \\ ||phi'(0)||^-1 = N(pr)^{v(phi'(0))} = 3^{f v} only matters at l = 3 (else a unit)
      listput(rows, [l, f, cE, cP, vu, term]); tot += term));
  my(arch = if (nf, -(nf.sign[1] + nf.sign[2]), -1));
  [tot + arch, Vec(rows), arch];
}
{
foreach([["H1", 4*q - 2*p, p, p], ["H2", 4*p - 2*q, q, q/8], ["H3", -2*(p + q), q - p, q - p]], c,
  my(t = 2 - c[2]/c[3], nf = nfinit(x^3 - c[4]));
  my(rQ = parity3(t, 0), rK = parity3(t, nf));
  print(c[1], " E+: t = ", t);
  print("   over Q: sum ord_3 = ", rQ[1], "  => rk_3(E+/Q) ", if (rQ[1] % 2, "odd", "even"), "   local [l,f,c(E),c(E'),v(phi'(0)),term]: ", rQ[2]);
  print("   over K: sum ord_3 = ", rK[1], "  => rk_3(E+/K) ", if (rK[1] % 2, "odd", "even"), "   local: ", rK[2], "  arch ", rK[3]);
  print("   => rk_3(trace-zero part = J(", c[1], ")) is ", if ((rK[1] - rQ[1]) % 2, "ODD", "EVEN")));
}
