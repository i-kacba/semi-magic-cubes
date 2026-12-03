// 2-descent bound for J(H_j), H_j: y^2 = f_j(x).  Magma 2.29 (public calculator, 60 s limit):
//   curl -s --data-urlencode input@h3_rank_twodescent.m https://magma.maths.usyd.edu.au/xml/calculator.xml
// H3 finishes in ~32 s; H2 (swap f) in ~50 s; H1 exceeds the limit.  Without the GRH line the
// class group proof does not finish in 60 s.
SetClassGroupBounds("GRH");
P<x> := PolynomialRing(Rationals());
p := 152551; q := 8727992;
f := x^6 - 2*(p+q)*x^3 + (q-p)^2;            // H3;  H2: x^6 + (4*p-2*q)*x^3 + q^2
J := Jacobian(HyperellipticCurve(f));
tm := Cputime();
print "GRH RankBound =", RankBound(J), " #J(Q)[2] =", #TwoTorsionSubgroup(J), " time", Cputime(tm);
