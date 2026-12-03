P2<w,Z,V> := ProjectiveSpace(Rationals(), 2);
F := Z^3 - 1369*(976859568557*w^3 - 355596342594*w^2*V - 1732168616484*w*V^2 - 169324700120*V^3);
C := Curve(P2, F);
pt := C![-2, -895104, 25];
E, phi := EllipticCurve(C, pt);
J := EllipticCurve([0,0,0,0,30875270770694991653714997]);
ok, iso := IsIsomorphic(E, J);
print "ISO", ok;
gens := [J![-290337261, 2530035735696], J![-261949677, 3591782829792], J![3105000003, 173107648538532], J![5806233363, 442462001284512], J![40086847227/121, 10913990929048080/1331]];
inv := Inverse(iso);
ok2, psi := IsInvertible(phi); print "INV", ok2;
print "PSI", DefiningEquations(psi);
print "ISOINV", IsomorphismData(inv);
print "E", aInvariants(E);
for g in gens do
  Pe := inv(g);
  print "GEN", g, Pe, psi(Pe);
end for;
