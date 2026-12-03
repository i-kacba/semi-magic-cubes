// Known points of J(H3) (rows A, B of the source square), their height pairing, and a Kummer
// surface search.  Same endpoint as h3_rank_twodescent.m; Bound 2200 takes ~16 s.
P<x> := PolynomialRing(Rationals());
p := 152551; q := 8727992;
C := HyperellipticCurve(x^6 - 2*(p+q)*x^3 + (q-p)^2);
J := Jacobian(C);
inf := PointsAtInfinity(C);
PA := Points(C, 5665/12)[1]; PB := Points(C, 110182/345)[1];   // x = YZ/(XW) for A, B
B := [J ! [PA, inf[1]], J ! [PB, inf[1]]];
print "height pairing:", HeightPairingMatrix(B);
tm := Cputime();
JP := Points(J : Bound := 2200);
print "#J points height<=2200:", #JP, Cputime(tm);
B2 := ReducedBasis(B cat [P : P in JP]);
print "rank of span after search:", #B2;
