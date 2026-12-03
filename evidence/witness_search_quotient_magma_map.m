P2<w,Z,V> := ProjectiveSpace(Rationals(), 2);
F := Z^3 - 1369*(976859568557*w^3 - 355596342594*w^2*V - 1732168616484*w*V^2 - 169324700120*V^3);
C := Curve(P2, F);
pt := C![-2, -895104, 25];
E, phi := EllipticCurve(C, pt);
ok2, psi := IsInvertible(phi);
eqs := DefiningEquations(psi);
for i in [1..3] do
  f := eqs[i];
  for m in Monomials(f) do
    print "MON", i, Exponents(m), MonomialCoefficient(f, m);
  end for;
end for;
print "AINV", aInvariants(E);
