// Cassels-Tate pairing on Sel^2(J(H3)/Q), the step that would certify rank J(H3)(Q) = 2.
// NOT RUN: needs a local Magma (intrinsics must be Attach-ed; the package is 72 kB, above the
// public calculator's 50 kB input limit, and the 2-descent alone uses 32 of its 60 s).
// Package: T.A. Fisher and J. Yan, https://github.com/TomAFisher/Cassels-Tate-pairing--Genus-2
// (commit 56c26b9fd2f0ca88b4d6612f82db335638d6eec6), files g2minimisation.m and genus2ctp.m.
// The GRH RankBound is 4 and rational 2-torsion is trivial (h3_rank-magma.log).
// An upper bound of 2 from the computed Selmer dimension and pairing certifies rank 2 under GRH.
Attach("g2minimisation.m");
Attach("genus2ctp.m");
SetClassGroupBounds("GRH");
P<x> := PolynomialRing(Rationals());
p := 152551; q := 8727992;
J := Jacobian(HyperellipticCurve(x^6 - 2*(p+q)*x^3 + (q-p)^2));
time S2, S2map := TwoDescentGenus2(J);
dimS2 := #Generators(S2);
print "dim Sel^2(J(H3)) =", dimS2;
time ctp := CasselsTatePairingGenus2(J, S2map);
print "Cassels-Tate pairing:", ctp;
print "rank J(H3)(Q) <=", dimS2 - Rank(ctp);
