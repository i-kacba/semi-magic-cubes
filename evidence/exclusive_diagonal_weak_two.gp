\\ Exploration for ExclusiveDiagonalWeakTwo.lean (PARI; Lean re-checks every identity it uses).
L = nfinit(t^3 + 784); print("disc ", factor(L.disc), "  integral basis ", L.zk);
B = bnfinit(t^3 + 784, 1); print("class group ", B.cyc, "  fundamental unit ", lift(B.fu), "  torsion units ", B.tu[1]);
for (p = 2, 7, if (isprime(p), print("p=", p, ": ", [[q.e, q.f] | q <- idealprimedec(L, p)])));
E = ellinit([0,0,0,0,784]); G = [-7,21];
sq(P) = #nfroots(L, x^2 - (P[1] - t));
print("x(G)-th square? ", sq(G), "  x(2G)-th square? ", sq(ellmul(E,G,2)), "  x(T)-th square? ", sq([0,28]), "  x(3G)-th? ", sq(ellmul(E,G,3)));
print("ellrank ", ellrank(E)[1..2]);

L = nfinit(t^3 + 784); E = ellinit([0,0,0,0,784]); G = [-7,21];
rt(P) = nfroots(L, x^2 - (P[1] - t));
print("roots for G: ", rt(G), "  2G: ", #rt(ellmul(E,G,2)), "  T: ", #rt([0,28]), "  3G: ", #rt(ellmul(E,G,3)), "  4G: ", #rt(ellmul(E,G,4)));
P = ellmul(E, G, 2); z = rt(P)[1]; u = Vecrev(lift(z), 3); print("u = ", u);
xR = (9*u[1]^2 - P[1])/2; print("x_R = ", xR);
c = -784; Nz = u[1]^3 + c*u[2]^3 + c^2*u[3]^3 - 3*c*u[1]*u[2]*u[3];
yR = -(3*u[1]*(9*u[1]^2 - 3*P[1])/2 - Nz); print("y_R = ", yR, "  on E? ", yR^2 == xR^3 + 784, "  N(z) vs y(P): ", Nz, " ", P[2]);
print("2R == P? ", ellmul(E, [xR, yR], 2) == P, "  2R == -P? ", ellmul(E, [xR, yR], 2) == ellneg(E, P));

\\ halving identities modulo r2 = 2 u0 u1 - 784 u2^2 + 1, r3 = u1^2 + 2 u0 u2, with x = u0^2 - 1568 u1 u2
X = u0^2 - 1568*u1*u2;
xR = (9*u0^2 - X)/2;
N = u0^3 - 784*u1^3 + 614656*u2^3 + 2352*u0*u1*u2;
yR = -(3*u0*(9*u0^2 - 3*X)/2 - N);
r2 = 2*u0*u1 - 784*u2^2 + 1; r3 = u1^2 + 2*u0*u2;
Res = (784*u2^2 - 1)^2 + 8*u0^3*u2;
print("Res check: ", Res - (4*u0^2*r3 - r2*(r2 + 1568*u2^2 - 2)));
cof(Id, name) = {
  my(d3 = divrem(Id, r3, u1), q3 = d3[1], rem = d3[2], A = polcoeff(rem, 0, u1), B = polcoeff(rem, 1, u1), W, dk, k);
  if (poldegree(rem, u1) > 1, error("deg"));
  W = 2*u0*A + B*(784*u2^2 - 1);
  dk = divrem(W, Res, u2); k = dk[1];
  print(name, " W rem: ", dk[2]);
  \\ 2 u0 Id = (2 u0 q3 + 4 k u0^2) r3 + (B - k (r2 + 1568 u2^2 - 2)) r2
  print(name, " check: ", 2*u0*Id - ((2*u0*q3 + 4*k*u0^2)*r3 + (B - k*(r2 + 1568*u2^2 - 2))*r2));
  write(Str(name, "_c3.txt"), 2*u0*q3 + 4*k*u0^2); write(Str(name, "_c2.txt"), B - k*(r2 + 1568*u2^2 - 2));
};
cof(yR^2 - xR^3 - 784, "id1");
cof(9*xR^4 - 4*(xR^3 + 784)*(2*xR + X), "id2");
