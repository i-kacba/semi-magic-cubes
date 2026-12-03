\\ Referee checks for etale/REPORT.md sections 1, 2, 3 and 5 (exact, symbolic where possible).
\\ ---- Section 1: line cubic, substitution, trace, norm, discriminant ----
A=a^3; B=b^3; C=c^3;
f = c^3*(t^3+1) - (a*t+b)^3;
n = a*b^2*c;
Dl = (A+B-C)^2 - 4*A*B;
\\ z's with s symbolic, reduce modulo s^2 - D
red(e) = lift(Mod(e, s^2 - Dl));
z2 = (A+B-C+s)/2; z0 = (B+C-A+s)/2; z1 = (A+C-B+s)/2;
z0b = (B+C-A-s)/2;
mu = red(z2*z0b);
trmu = 2*polcoef(mu, 0, s);
normmu = red(mu * subst(mu, s, -s));
print("Tr mu - (B(C+A)-(C-A)^2) = ", simplify(trmu - (B*(C+A)-(C-A)^2)));
print("N mu - n^3 = ", simplify(normmu - n^3));
print("mu - conj(mu) = ", red(mu - subst(mu,s,-s)), "  [expect s*(C-A)]");
\\ substitution t = (c T + a^2 b)/(C - A)
g = subst(f, t, (c*T + a^2*b)/(C-A)) * (C-A)^2;
print("(C-A)^2 f(t(T)) - C*(T^3-3nT-Tr mu) = ", simplify(g - C*(T^3 - 3*n*T - trmu)));
print("disc_t f + 27 c^6 D = ", simplify(poldisc(f, t) + 27*c^6*Dl));
\\ Cardano roots: (xi + n/xi) solves the cubic when xi^3 = mu, N mu = n^3
\\ checked as identity: (X + n/X)^3 - 3n(X+n/X) - (X^3 + n^3/X^3) == 0
print("Cardano identity: ", simplify((X+n/X)^3 - 3*n*(X+n/X) - (X^3 + n^3/X^3)));
\\ ---- Section 1: equal-coefficient case A = C gives mu = N(z2) = cube ----
print("A=C: mu - (a b)^3 = ", simplify(subst(subst(mu, c, a), s, s) - red(subst(z2*subst(z2,s,-s), c, a))), "  [mu=z2*conj z2 when z0=z2]");
\\ ---- Section 2: the trope quadric S y1 - (S - x1)(S - y0) on x0 = 0 ----
Q = Sv*y1 - (Sv - x1)*(Sv - y0);
vars = [Sv, x1, y0, y1];
H = matrix(4,4,i,j, deriv(deriv(Q, vars[i]), vars[j]));
print("Hessian det of trope quadric = ", matdet(H), "  (nonzero => smooth, irreducible)");
\\ ---- Section 3: cross-cell identity (m_P - s)/(m_Q - s) = M (L + s)/(2 w^3) ----
{
  my(ok=1);
  for(trial=1,20,
    my(P=vector(3,i,random(200)-100), Qv=vector(3,i,random(200)-100), S, f1, g1, h, E2, E3, Dg, M, i, j, b1, e1, L, mP, mQ, lhs, rhs);
    f1 = prod(k=1,3, x-P[k]); g1 = prod(k=1,3, x-Qv[k]); h = g1 - f1;
    S = polcoef(h,2,x); E2 = -polcoef(h,1,x); E3 = polcoef(h,0,x);
    if(S==0, next);
    Dg = E2^2 - 4*S*E3;
    if(issquare(Dg) || Dg==0, next);
    M = matrix(3,3,i,j,P[i]-Qv[j]);
    if(prod(i=1,3,prod(j=1,3,M[i,j]))==0, next);
    for(i=1,3, for(j=1,3,
      b1 = prod(l=1,3, if(l==j,1,M[i,l])); e1 = prod(k=1,3, if(k==i,1,M[k,j]));
      L = b1 + e1 - S*M[i,j];
      mP = Mod(2*S*P[i]-E2 - w, w^2-Dg); mQ = Mod(2*S*Qv[j]-E2 - w, w^2-Dg);
      lhs = mP/mQ;
      rhs = M[i,j]*Mod(L + w, w^2-Dg)/(2*M[i,j]*e1);  \\ w_j^3 = M_ij * e_ij
      if(lhs != rhs, ok=0; print("FAIL ",P," ",Qv," ",i,j));
      if(L^2 - 4*b1*e1 != Dg, ok=0; print("FAIL D ",P,Qv))));
  );
  print("cell cross identity and D = L^2-4u^3 on random integer grids: ", if(ok,"ok","FAILED"));
}
\\ ---- grid D equals lambda of the pair-product cubes for all six lines ----
{
  my(ok=1);
  for(trial=1,20,
    my(x=vector(4,i,random(100)-50), Sx=random(100)-50, Am, lam, Ds=List());
    Am = [x[1],x[2],Sx-x[1]-x[2]; x[3],x[4],Sx-x[3]-x[4]; Sx-x[1]-x[3], Sx-x[2]-x[4], x[1]+x[2]+x[3]+x[4]-Sx];
    lam(U)=(U[1]+U[2]-U[3])^2-4*U[1]*U[2];
    for(tr=0,1, my(Bm = if(tr, Am~, Am));
      forsubset([3,2], pr, listput(Ds, lam(vector(3,j, Bm[pr[1],j]*Bm[pr[2],j])))));
    if(#Set(Vec(Ds))!=1, ok=0; print("FAIL six-line D ", Am, Ds));
  );
  print("all six lines give the same D on random semimagic matrices: ", if(ok,"ok","FAILED"));
}
\\ ---- Section 5: the repeated-cell family 2y^2 = t(t^3-4) ----
E = ellinit([0,0,0,0,128]);
Pt = [-4,8];
print("on curve: ", ellisoncurve(E,Pt), "  order: ", ellorder(E,Pt), "  2P = ", ellmul(E,Pt,2), "  4P = ", ellmul(E,Pt,4));
print("ellrank (bounds, ...): ", ellrank(E));
print("torsion: ", elltors(E));
\\ map back: t = -8/X, y = Y t^2 / 16; check 2y^2 = t(t^3-4), D_line = t^3(t^3-4) = 2 t^2 y^2
{
  my(cnt=0, pos=0, bad=0);
  for(k=1,12,
    my(R=ellmul(E,Pt,k), X0, Y0, t0, y0, Dline, M, N, Aa, Bb, Cc, Dint, K, zs, L, u, defect);
    if(R==[0], next);
    X0=R[1]; Y0=R[2]; t0=-8/X0; y0=Y0*t0^2/16;
    if(2*y0^2 != t0*(t0^3-4), bad++);
    Dline = t0^3*(t0^3-4);
    if(Dline != 2*t0^2*y0^2, bad++);
    if(t0>0, pos++);
    \\ integral projective line (M,M,N), t = N/M
    N=numerator(t0); M=denominator(t0);
    Aa=M^3; Bb=M^3; Cc=N^3; Dint=(Aa+Bb-Cc)^2-4*Aa*Bb;
    if(core(Dint)!=2, bad++);
    \\ three z's (L,u): z0=(B+C-A+s)/2 -> L=N^3,u=MN ; z2=(A+B-C+s)/2 -> L=2M^3-N^3, u=M^2
    zs = [[N^3, M*N], [2*M^3-N^3, M^2]];
    defect = List();
    my(fa = factor(abs(Dint*M*N))[,1]);
    for(ip=1,#fa, my(p=fa[ip]);
      if(kronecker(2,p)!=1 || p==2, next);  \\ only split primes in Q(sqrt 2) can carry a cell defect
      for(iz=1,2, L=zs[iz][1]; u=zs[iz][2];
        my(vl = if(L==0, oo, valuation(L,p)), vu=valuation(u,p));
        if(2*vl < 3*vu && vl % 3 != 0, listput(defect, [p, iz]))));
    cnt++;
    printf("k=%d t=%s (t>0: %d)  log10 height %d  odd split defects: %s\n", k, if(#Str(t0)<40, Str(t0), "..."), t0>0, round(log(abs(N)+abs(M))/log(10)), Vec(defect));
  );
  print("family checks: points ", cnt, ", positive t ", pos, ", failures ", bad);
}
\\ genus of d' v^6 = t^3 (t^3 - 4): Riemann-Hurwitz 2g-2 = 6(-2) + (6-3) + 3*(6-1)
print("genus = ", (6*(-2) + 3 + 15)/2 + 1);
quit
