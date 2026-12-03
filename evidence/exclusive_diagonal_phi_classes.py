"""Exploration for ExclusiveDiagonalPhi.lean (PARI, not a proof).

For the points P = nG + tT of E: y^2 = x^3 + 784 with kappa(P) = 0 (n + 2t = 0 mod 3), take the
primitive point (t : v : w) of H: t^3 - v^3 = 56 w^3 with phi-hat(t : v : w) = P, and the class of
the normalized phi-Kummer element (t - eta v)/(t - v) in K*/K*^3, K = Q(zeta_3), as the exponent
vector [k, j, i, a, b] of eta, lambda = eta - 1, 2, pi1 = 1 - 2 eta, pi2 = 3 + 2 eta (mod 3)."""
import cypari2
pari = cypari2.Pari()
pari.allocatemem(2*10**8)
gp = pari
gp("K = bnfinit(y^2+y+1, 1)")
gp("z3 = Mod(y, y^2+y+1)")
gp("lm = z3 - 1; p2 = 2; pi1 = 1 - 2*z3; pi2 = 3 + 2*z3")
gp("""addE(P,Q) = elladd(ellinit([0,0,0,0,784]), P, Q)""")
gp("E = ellinit([0,0,0,0,784]); G = [-7,21]; T = [0,28]")
# valuation of an element of K at a prime element q
gp("Pr2 = idealprimedec(K, 2)[1]; Pr3 = idealprimedec(K, 3)[1]; D7 = idealprimedec(K, 7)")
gp("Pa = if(idealval(K, lift(pi1), D7[1]) == 1, D7[1], D7[2]); Pb = if(Pa == D7[1], D7[2], D7[1])")
gp("""vq(z, q) = idealval(K, lift(z), q)""")
gp("""cls(z) = {
  my(i = vq(z,Pr2), j = vq(z,Pr3), a = vq(z,Pa), b = vq(z,Pb), Z, F, J, g, u, k);
  Z = z / (2^i * lm^j * pi1^a * pi2^b);
  F = idealfactor(K, lift(Z));
  J = 1; for(r = 1, #F~, J = idealmul(K, J, idealpow(K, F[r,1], F[r,2] / 3)));
  g = bnfisprincipal(K, J)[2]; g = Mod(nfbasistoalg(K, g), y^2+y+1);
  u = Z / g^3;
  k = -1; for(e = 0, 2, if(u == z3^e || u == -z3^e, k = e));
  [k, j % 3, i % 3, a % 3, b % 3]
}""")
out = []
for n in range(-6, 7):
    for t in range(3):
        if (n + 2 * t) % 3 != 0 or (n, t) == (0, 0): continue
        P = gp(f"ellmul(E, G, {n})")
        for _ in range(t): P = gp.elladd(gp("E"), P, gp("T"))
        if len(P) < 2: continue
        x, yv = P[0], P[1]
        U = gp(f"sqrtn({yv} - 28, 3)")  # real cube root as real; get exact
        Uq = gp(f"ispower({yv} - 28, 3, &u); u")
        V = x / Uq
        # primitive integer (t, v, w) with t/w = V, v/w = U
        d = gp(f"lcm(denominator({V}), denominator({Uq}))")
        tt, vv, ww = V * d, Uq * d, d
        g = gp(f"gcd([{tt}, {vv}, {ww}])"); tt, vv, ww = tt / g, vv / g, ww / g
        assert tt**3 - vv**3 == 56 * ww**3
        c = gp(f"cls((({tt}) - z3 * ({vv})) / (({tt}) - ({vv})))")
        out.append(((n, t), str(c)))
        print((n, t), "(t,v,w) sizes", len(str(tt)), "class [k,j,i,a,b] =", c)
