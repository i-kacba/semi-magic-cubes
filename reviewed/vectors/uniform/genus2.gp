\\ Genus-two quotients of the gap-pair curve (REPORT.md section 3.5).
\\ C: H^2 = v^6 + (4c - 2a) v^3 + a^2   (v = c0*c1/c2-type product, a, c two gaps).
\\ Kani-Rosen for S_3 = <v -> w v, (v,H) -> (a^(2/3)/v, a H/v^3)>:  Jac(C) ~ E^2 with
\\ E: W^2 = (U + 2)(U^3 - 3U + 4c/a - 2).  Check: for primes p = 2 mod 3 (every element a cube,
\\ so the quotient map is defined over F_p):  #C(F_p) = p + 1 - a_p(E+) - a_p(E-),
\\ E-: W^2 = (U - 2)(U^3 - 3U + 4c/a - 2), and a_p(E-) = +-a_p(E+).
countC(a, c, p) = {
  my(n = 0, f, r);
  for (v = 0, p - 1,
    f = (v^6 + (4*c - 2*a)*v^3 + a^2) % p;
    n += 1 + kronecker(f, p));
  n + 2   \\ two points at infinity (leading coefficient 1 is a square)
};
quartic_ap(pol, p) = { my(s = 0); for (u = 0, p - 1, s += kronecker(subst(pol, U, u) % p, p)); -s - 1 };
{
  my(tests = [[7, 19], [1, 5], [165^3 - 72^3, 618^3 - 165^3], [-3, 11]], ok = 1);
  for (i = 1, #tests,
    my(a = tests[i][1], c = tests[i][2], lam = 4*c/a - 2, Ep, Em, bad = 0, cnt = 0, same = 0);
    Ep = (U + 2)*(U^3 - 3*U + lam); Em = (U - 2)*(U^3 - 3*U + lam);
    forprime (p = 11, 400,
      if (p % 3 != 2 || (a*c*(c - a)) % p == 0 || denominator(lam) % p == 0, next);
      my(l = lift(Mod(lam, p)), ap = quartic_ap((U + 2)*(U^3 - 3*U + l), p), am = quartic_ap((U - 2)*(U^3 - 3*U + l), p));
      cnt++;
      if (countC(a, c, p) != p + 1 - ap - am, bad++);
      if (abs(ap) == abs(am), same++));
    my(E = ellinit(ellfromeqn(y^2 - subst(Ep, U, x))));
    print("gaps (a,c) = ", tests[i], ": primes tested ", cnt, ", failures ", bad,
          ", |a_p(E+)| = |a_p(E-)| at ", same, " primes; j(E+) = ", E.j);
    if (bad, ok = 0));
  print(if (ok, "all point counts agree with Jac(C) ~ E+ x E-", "MISMATCH"));
}
quit
