\\ Gram matrix of the three marks of a primitive line versus the proven local formula.
\\ Usage: gp -fq analyze.gp < /dev/null, with environment INFILE / OUTFILE.
\\ Input lines: "a b c tag".   Output: one CSV row per line (header below).
\\ Mark i is opposite coefficient i; "pair i" is the pair of marks other than i,
\\ e.g. pair 3 = (P_a,P_b), whose third coefficient is c.
\p 60
default(parisize, 400000000);
read("common.gp");

BIG = 10^9;
val(n, p) = if (n == 0, BIG, valuation(n, p));
vfour(p) = if (p == 2, 2, 0);

\\ zeta in mu_3(Z_p) with y = zeta*x mod p (x,y units), returned mod p^M as an integer; 0 if none
zeta_of(x, y, p, M) = {
  my(r = Mod(y, p)/Mod(x, p));
  if (r^3 != 1, return(0));
  if (r == 1, return(1));
  my(z = Mod(lift(r), p^M)); for (i = 1, 2*M + 5, z = z - (z^3 - 1)/(3*z^2)); lift(z)
};

analyze(a, b, c, tag) = {
  my(g = gcd(a, gcd(b, c))); a /= g; b /= g; c /= g;
  my(co = [a, b, c], D = Dd(a, b, c));
  if (a*b*c == 0 || D == 0, return(0));
  \\ Structural primes: 2, 3 and p | gcd(D, abc).  Every other prime q | D is coprime to 6abc;
  \\ there all marks and pair sums reduce to nonsingular points of y^2 = x^3 + 16D.
  my(gg = gcd(D, a*b*c), pr = Set(concat([2, 3], factor(gg)[, 1]~)));
  \\ PARI's ellheight factors D when the model is not minimal at a known prime.  We give it
  \\ the trial-division factors (to 2^24, above PARI's own trial bound) and the unfactored
  \\ cofactor, made coprime to the structural primes, as "primes";
  \\ PARI then treats that cofactor as one prime of type II, which is harmless for these
  \\ points (nonsingular reduction there), and the comparison below checks the result.
  removeprimes(addprimes());
  my(F = factor(D, 2^24), tab = abs(F[, 1]~));
  for (j = 1, #tab, for (l = 1, #pr, while (tab[j] % pr[l] == 0 && tab[j] > pr[l], tab[j] /= pr[l])));
  addprimes(pr); addprimes(select(z -> z > 1 && !setsearch(pr, z), tab));
  my(E = ellinit([0, 0, 0, 0, 16*D]), P = marks(a, b, c));
  my(NN = [Nn(b, c, a), Nn(c, a, b), Nn(a, b, c)]);
  my(J = [2, 3, 1], Kx = [3, 1, 2]);   \\ pair i = (P_J[i], P_K[i])
  my(S = vector(3, i, elladd(E, P[J[i]], P[Kx[i]])));
  for (i = 1, 3, if (S[i] == [0] || S[i][1] != 4*NN[i]/co[i]^2, error("N formula ", tag)));
  my(h = vector(3, i, ellheight(E, P[i])/2));
  my(G = vector(3, i, ellheight(E, P[J[i]], P[Kx[i]])));          \\ = 2<P_j,P_k>
  my(t = vector(3, i, tcoord(P[i], D)), tS = vector(3, i, tcoord(S[i], D)));
  my(XiP = vector(3, i, Xi(t[i])), XiS = vector(3, i, Xi(tS[i])));
  \\ (1) exact identity (Prop. 2.1): hhat = h(t)/6 + Xi
  my(idres = 0.);
  for (i = 1, 3, idres = max(idres, abs(h[i] - hq(t[i])/6 - XiP[i])));
  for (i = 1, 3, idres = max(idres, abs(G[i] - (hq(tS[i])/6 + XiS[i] - hq(t[J[i]])/6 - XiP[J[i]] - hq(t[Kx[i]])/6 - XiP[Kx[i]]))));
  \\ (2) local data at the structural primes; the cofactor R only adds log(R)/6 to K.
  my(R = abs(D)); for (j = 1, #pr, R /= pr[j]^val(D, pr[j]));
  my(K = log(R)/6, X = vector(3), X1 = vector(3), Xw = vector(3), x2 = vector(3), x3 = vector(3));
  my(d2 = vector(3), d3 = vector(3), localbad = 0, tropbad = 0, sumfin = vector(3));
  my(k2 = 0, k3 = 0, L2lit = 0, L2fix = 0, L2bad = 0, kpos = 0, nexc1 = 0, nexcw = 0, maxk = 0, maxx = 0, info = "");
  for (j = 1, #pr,
    my(p = pr[j], V = val(D, p), v = vector(3, i, val(co[i], p)), vN = vector(3, i, val(NN[i], p)), f = vfour(p));
    my(e = vector(3, i, max(0, V - f - 3*(v[J[i]] + v[Kx[i]]))/6));
    my(mu = vector(3, i, (min(f + 3*(v[Kx[i]] + v[i]), V) + min(f + 3*(v[i] + v[J[i]]), V) - min(f + 3*vN[i], 6*v[i] + V))/6));
    my(k = vecmin(e), x = vector(3, i, e[i] - k));
    if (sum(i = 1, 3, e[i] == k) < 2, tropbad++);
    K += k*log(p);
    for (i = 1, 3, X[i] += x[i]*log(p); sumfin[i] += mu[i]*log(p));
    if (k > 0, kpos++); maxk = max(maxk, k); maxx = max(maxx, vecmax(x));
    if (p == 2, k2 = k; for (i = 1, 3, x2[i] = x[i]; d2[i] = mu[i] - 2*x[i]));
    if (p == 3, k3 = k; for (i = 1, 3, x3[i] = x[i]; d3[i] = mu[i] - 2*x[i]));
    if (p >= 5,
      for (i = 1, 3,
        my(pred = 0);
        if (x[i] > 0,
          my(z = zeta_of(co[J[i]], co[Kx[i]], p, 4));   \\ co_k = zeta * co_j mod p
          if (z == 0, localbad++);
          if (z == 1, pred = 2*x[i]; X1[i] += x[i]*log(p); nexc1++,
                      pred = -x[i]; Xw[i] += x[i]*log(p); nexcw++);
          info = concat(info, Str(p, ":", k, "/", x[i], "@", i, if (z == 1, "t1", "tw"), " "));
          \\ corrected L2 (p not dividing d, i.e. 6 | V):  s_p = k+x, gamma = 2x (k>0) or >= 2x (k=0)
          if (V % 6 == 0,
            my(sig = V/6, gam = v[i]);
            if (sig != k + x[i], L2bad++);
            if (gam != 2*x[i], L2lit++);
            if ((k > 0 && gam != 2*x[i]) || (k == 0 && gam < 2*x[i]), L2bad++, L2fix++);
            \\ depth of P_j + [zeta]P_k equals s_p + gamma (z mod p^? suffices: N_zeta unit)
            my(zz = Mod(z, p), aa = co[J[i]], bb = co[Kx[i]], cc = co[i]);
            \\ with bb = zeta*aa:  N_zeta = (bb^2 + zeta aa bb + zeta^2 aa^2)^2 - cc^3 (bb + zeta aa)
            my(Nz = (bb^2 + zz*aa*bb + zz^2*aa^2)^2 - cc^3*(bb + zz*aa));
            if (Nz == 0, L2bad++)));
        if (mu[i] != pred, localbad++))));
  \\ (3) archimedean terms
  my(LD = log(abs(D)));
  my(Bm = vector(3, i, max(log(4) + 3*log(abs(co[J[i]]*co[Kx[i]])), LD)));
  my(einf = vector(3, i, (Bm[i] - LD)/6));
  my(muinf = vector(3, i, (if (NN[i] == 0, 6*log(abs(co[i])) + LD, max(log(4) + 3*log(abs(NN[i])), 6*log(abs(co[i])) + LD)) - Bm[J[i]] - Bm[Kx[i]])/6));
  my(kinf = vecmin(einf), xinf = vector(3, i, einf[i] - kinf), dinf = vector(3, i, muinf[i] - 2*xinf[i]));
  my(srt = vecsort(einf), troparch = srt[2] - srt[1]);
  \\ bookkeeping identity: sum_v mu_i(v) = (1/6)[h(t(S_i)) - h(t_j) - h(t_k)]
  my(bk = 0.);
  for (i = 1, 3, bk = max(bk, abs(sumfin[i] + muinf[i] - (hq(tS[i]) - hq(t[J[i]]) - hq(t[Kx[i]]))/6)));
  for (i = 1, 3, bk = max(bk, abs(K + X[i] + einf[i] - hq(t[i])/6)));
  \\ (4) predictions and residuals
  my(rd = vector(3, i, h[i] - (K + X[i] + einf[i])));
  my(off = vector(3, i, 2*X1[i] - Xw[i] + 2*x2[i]*log(2) + 2*x3[i]*log(3) + 2*xinf[i]));
  my(ro = vector(3, i, G[i] - off[i]));
  my(dXi = vector(3, i, XiS[i] - XiP[J[i]] - XiP[Kx[i]]));
  \\ per-place residuals: R_p = delta_p log p + (Xi_p(S_i) - Xi_p(P_j) - Xi_p(P_k))
  my(R2 = vector(3, i, d2[i]*log(2) + xi2(tS[i]) - xi2(t[J[i]]) - xi2(t[Kx[i]])));
  my(R3 = vector(3, i, d3[i]*log(3) + xi3(tS[i]) - xi3(t[J[i]]) - xi3(t[Kx[i]])));
  my(Ri = vector(3, i, dinf[i] + xiinf(tS[i]) - xiinf(t[J[i]]) - xiinf(t[Kx[i]])));
  my(X2d = vector(3, i, xi2(t[i])), X3d = vector(3, i, xi3(t[i])), Xid = vector(3, i, xiinf(t[i])));
  my(H = vecmax(apply(abs, co)));
  my(rowv = [tag, a, b, c, log(H), K, X[1], X[2], X[3], einf[1], einf[2], einf[3],
             h[1], h[2], h[3], G[1], G[2], G[3], rd[1], rd[2], rd[3], ro[1], ro[2], ro[3],
             d2[1], d2[2], d2[3], d3[1], d3[2], d3[3], dinf[1], dinf[2], dinf[3],
             dXi[1], dXi[2], dXi[3], idres, bk, localbad, tropbad, troparch, L2lit, L2fix, L2bad,
             kpos, nexc1, nexcw, maxk, maxx, X1[1]+X1[2]+X1[3], Xw[1]+Xw[2]+Xw[3], LD/6,
             R2[1], R2[2], R2[3], R3[1], R3[2], R3[3], Ri[1], Ri[2], Ri[3],
             X2d[1], X2d[2], X2d[3], X3d[1], X3d[2], X3d[3], Xid[1], Xid[2], Xid[3],
             k2, k3, vecmax(x2), vecmax(x3), xinf[1], xinf[2], xinf[3], info]);
  rowv
};

HEAD = "tag,a,b,c,logH,K,Xa,Xb,Xc,ea_inf,eb_inf,ec_inf,ha,hb,hc,Gbc,Gca,Gab,rda,rdb,rdc,roa,rob,roc,d2a,d2b,d2c,d3a,d3b,d3c,dinfa,dinfb,dinfc,dXia,dXib,dXic,idres,bookkeep,localbad,tropbad,troparch,L2literal_fail,L2fix_ok,L2fix_bad,threepole_primes,n_type1,n_typew,maxk,maxx,X1tot,Xwtot,logD6,R2a,R2b,R2c,R3a,R3b,R3c,Ria,Rib,Ric,Xi2a,Xi2b,Xi2c,Xi3a,Xi3b,Xi3c,Xiia,Xiib,Xiic,k2,k3,x2max,x3max,xinfa,xinfb,xinfc,info";

nosp(s) = strjoin(strsplit(s, " "), "");
fmt(z) = if (type(z) == "t_REAL", nosp(Strprintf("%.12g", z)), type(z) == "t_FRAC", nosp(Strprintf("%.12g", z*1.)), Str(z));
run() = {
  my(inf = getenv("INFILE"), outf = getenv("OUTFILE"), L = readstr(inf));
  write(outf, HEAD);
  for (n = 1, #L,
    my(w = strsplit(L[n], " "));
    if (#w < 4, next);
    my(r = iferr(alarm(300, analyze(eval(w[1]), eval(w[2]), eval(w[3]), w[4])), err, print("ERR ", L[n], " ", err); 0));
    if (type(r) == "t_ERROR", print("TIMEOUT ", L[n]); write(concat(outf, ".timeouts"), L[n]); next);
    if (r === 0, next);
    my(s = fmt(r[1])); for (j = 2, #r, s = concat(s, concat(",", fmt(r[j]))));
    write(outf, s));
};
run();
quit
