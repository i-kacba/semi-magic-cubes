// Run in a fresh Magma process with the default Minkowski class group bounds.
Q := Rationals();
R<x> := PolynomialRing(Q);
C := HyperellipticCurve((x^3 + 1)^2 - 4);
J := Jacobian(C);
selmer_order := #TwoSelmerGroup(J);
two_torsion_order := #TwoTorsionSubgroup(J);
torsion_order := #TorsionSubgroup(J);
assert selmer_order eq 2 and two_torsion_order eq 2 and torsion_order eq 6;
print "2-Selmer, rational 2-torsion, rational torsion orders:",
    selmer_order, two_torsion_order, torsion_order;

// Rank zero follows from the matching 2-Selmer and 2-torsion orders.
lower, upper := RankBounds(J);
assert lower eq 0 and upper eq 0;
print "Mordell-Weil rank bounds:", lower, upper;

// Reduce the smooth model y^2 + (x^3 + 1)*y = -1 at 2.
F := GF(2);
S<u> := PolynomialRing(F);
C2 := HyperellipticCurve(S!1, u^3 + 1);
I2 := C2![1, 0, 0];
W2 := C2![1, 1, 1];
points_at_2 := Points(C2);
assert #points_at_2 eq 3 and I2 in points_at_2 and W2 in points_at_2
    and C2![1, 1, 0] in points_at_2;
J2 := Jacobian(C2);
order_at_2 := Order(J2![I2, W2]);
assert order_at_2 eq torsion_order;
print "Curve points and order of the reduced divisor:", points_at_2, order_at_2;
