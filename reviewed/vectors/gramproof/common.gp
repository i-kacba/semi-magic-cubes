\\ Shared definitions for the Gram-matrix proof checks.
\\ Normalisation: hhat ~ (1/2) h(x);  PARI ellheight(E,P) = 2*hhat(P),
\\ PARI ellheight(E,P,Q) = 2<P,Q> (our bilinear form, <P,P> = hhat(P)).
\\ t(Q) = x(Q)^3/(16*D) on y^2 = x^3 + 16*D  (invariant under the scaling E_D ~ E_d).

Dd(a,b,c) = (a^3-b^3-c^3)^2 - 4*b^3*c^3;
\\ N for the pair of marks (P_a,P_b) with third coefficient c:  x(P_a+P_b) = 4*N/c^2 on E_D
Nn(a,b,c) = (a^2+a*b+b^2)^2 - c^3*(a+b);
marks(a,b,c) = [[4*b*c, 4*(a^3-b^3-c^3)], [4*c*a, 4*(b^3-c^3-a^3)], [4*a*b, 4*(c^3-a^3-b^3)]];

lplus(x) = if(abs(x) > 1, log(abs(x)), 0.);
hq(t) = if(t == 0, 0., log(max(abs(numerator(t)), abs(denominator(t)))));

\\ Psi_infinity and the archimedean correction Xi_inf(t) = sum_n 4^{-n-1} Psi(t_n),
\\ t_{n+1} = t_n (t_n-8)^3 / (64 (t_n+1)^3)  (duplication in the t-coordinate).
Psi(t) = log(max(64*abs(t+1)^3, abs(t)*abs(t-8)^3))/6 - log(2) - 2/3*lplus(t);
D2(t) = t*(t-8)^3/(64*(t+1)^3);
xiinf(t) = {
  my(s = 0., w = 1/4., tt = t);
  for (n = 0, 90,
    s += w*Psi(tt);
    if (tt == -1, error("2-torsion"));
    tt = D2(tt); if (n == 1, tt = tt*1.);
    w /= 4);
  s
};
\\ exact 2-adic and 3-adic corrections (proved in REPORT.md, section 2)
xi2(t) = my(v = if(t == 0, 99, valuation(t, 2))); if (v <= 0, log(2)/3, v == 1, log(2)/6, 0.);
xi3(t) = {
  if (t == 0 || valuation(t, 3) != 0, return(0.));
  my(m = valuation(t + 1, 3));
  if (m == 0, 0., m == 1, -log(3)/6, -log(3)/4)
};
Xi(t) = xi2(t) + xi3(t) + xiinf(t);
\\ predicted canonical height of a point with t-coordinate t (exact identity, Prop. 2.1)
hpred(t) = hq(t)/6 + Xi(t);
tcoord(Q, D) = Q[1]^3/(16*D);
