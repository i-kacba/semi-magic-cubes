# Real approximation in the fixed-core parameter

Let \(M_{ij}=c_{ij}^3\), \(K=\max c_{ij}\), with both axes indexed in increasing order by \(0,1,2\). Write
\[
\Delta_{ik;jl}=M_{il}M_{kj}-M_{ij}M_{kl}>0 \qquad (i<k,\ j<l).
\]
Each \(\Delta\) is at most \(K^6\). Use \(A(t)=a+bt\), where \(M_{2j}=aM_{0j}+bM_{1j}\), and put
\[
D(t)=M_{00}t-M_{10},\qquad F_j(t)=\frac{M_{0j}t-M_{1j}}{D(t)},\qquad
\tau=-a/b,\quad r_j=M_{1j}/M_{0j}.
\]
The entire physical interval is \(\tau<t<r_2\). Every full grid gives exact positive rational cube roots of \(t,A(t),F_1(t),F_2(t)\). The full rectangular coupling used below comes from all nine entries. [Reciprocal-content fibre](WholeSquareFixedCoreFibre.md)

## The six marks

The row branch marks are \(0,\tau,\infty\), and the column branch marks are \(r_2,r_1,r_0\). At \(0,\tau,\infty\) the two finite nonzero column limits \(F_j\) are the ratios \(M_{ij}/M_{i0}\) from rows \(i=1,2,0\), respectively. At any \(r_j\), the two row readings are the column ratios \(M_{1j}/M_{0j}\) and \(M_{2j}/M_{0j}\). Taking real cube roots gives two rational targets on the opposite axis at **every** mark. On the marked axis the projective reading has one zero coordinate and one remaining ratio after normalization by a nonzero coordinate. Thus at most one independent potentially irrational radical survives at any of the six marks. The two axes give no pair of independent irrational targets at those centers.

Since \(b=\Delta_{02;01}/\Delta_{01;01}\) and \(\tau=\Delta_{12;01}/\Delta_{02;01}\), the numerator and denominator of \(\tau\) are bounded by \(K^6\), those of \(r_j\) by \(K^3\), and the reduced homogeneous heights of \(0,\infty\) are one. Distinct marked pairs have nonzero integer determinant. Each pair has product of heights at most \(K^9\), so the separation \(|uv'-vu'|/(\max(|u|,|v|)\max(|u'|,|v'|))\) is at least \(K^{-9}\). The finite marks have ordinary separation at least \(K^{-9}\) by clearing their denominators. In particular \(r_j-\tau=M_{2j}/(bM_{0j})\ge K^{-9}\).

## A rational tangent gives an effective endpoint exclusion

On the unmarked axis at a physical endpoint, write the two rational anchor roots as \(U/W,V/W\). At a full rational lift, let \(m/Q,n/Q\) be the actual roots on that axis using the least common denominator \(Q\). Normalize by the anchors, giving \(X=Wm/(UQ)\), \(Y=Wn/(VQ)\). For positive integers \(B,D_*\) specified below, the exact relation is
\[
Y^3-1=R(X^3-1),\qquad R=\frac{BU^3}{D_*V^3}>1.
\]
For \(X\ne1\) and \(X,Y>0\), the tangent value \(T=Y-1-R(X-1)\) is nonzero. Substitution of \(Y=1+R(X-1)\) into the cubic leaves the double root \(X=1\) and \(X-1=-3/(R+1)\), at which \(Y=(1-2R)/(R+1)<0\). The expansion
\[
3T=R(X-1)^2(X+2)-(Y-1)^2(Y+2)
\]
and \((X-1)^2(X+2)\le2(X^3-1)^2\) for \(X>0\) give \(|T|\le2R^2|X^3-1|^2\). The exact nonzero integer is
\[
D_*V^3Q T=D_*V^2(Wn-VQ)-BU^2(Wm-UQ).
\]
With \(S\) such that \(|X^3-1|\le S\delta\), these give \(1\le 2D_*V^3 Q R^2 S^2\delta^2\).

- **Left endpoint \(\tau\).** Use \(F_1,F_2\) and \((W,U,V)=(c_{20},c_{21},c_{22})\). For \(j=1,2\),
  \[
  \frac{F_j(t)}{M_{2j}/M_{20}}-1
     =\frac{\Delta_{02;0j}(t-\tau)}{D(t)M_{2j}} .
  \]
  Thus \(B=\Delta_{02;02}\), \(D_*=\Delta_{02;01}\), and
  \(BM_{21}-D_*M_{22}=M_{20}\Delta_{02;12}>0\). Also
  \(|D(t)|>|D(r_2)|=\Delta_{01;02}/M_{02}\ge K^{-3}\), so take \(S=K^9\), \(\delta=t-\tau\).
  Write \(t=p/q\) in lowest terms with \(p,q>0\), and \(H(t)=\max(p,q)\).
  The two unnormalized cubes share denominator \(M_{00}p-M_{10}q\). Therefore \(Q^3\) divides its absolute value, which is at most \(K^3H(t)\).

- **Right endpoint \(r_2\).** Use \(t,A(t)\) and \((W,U,V)=(c_{02},c_{12},c_{22})\). Here \(R=b r_2/A(r_2)>1\) since \(a<0\), so \(B=\Delta_{02;01}\) and \(D_*=\Delta_{01;01}\). Use \(S=K^3\), \(\delta=r_2-t\), from \(|X^3-1|=|t-r_2|/r_2\). The two cubes share denominator \(D_*q\), so \(Q^3\mid D_*q\le K^6H(t)\).

In both cases \(D_*V^3\le K^9\), \(R\le K^9\). Cubing the tangent inequality yields
\[
1\le 8K^{138}H(t)(t-\tau)^6,\qquad
1\le 8K^{105}H(t)(r_2-t)^6 .
\]
In either endpoint sector \(\delta\le C H(t)^{-\mu}\) with \(\mu>1/6\), this bounds \(H(t)^{6\mu-1}\) by \(8C^6 K^{138}\) or \(8C^6 K^{105}\), respectively. Both estimates hold for any full grid and use no rank condition. A fixed positive distance from the endpoint only gives a lower bound on \(H(t)\).

## The compact interior

For any two parameters \(t,s\in[\tau,r_2]\), the two affine readings have differences \(t-s,b(t-s)\). The column readings satisfy
\[
(F_j(t)-F_j(s))D(t)D(s)=-\Delta_{01;0j}(t-s).
\]
On each axis the three signed pairwise gaps come from the triple \((1,t,A(t))\) or \((1,F_1(t),F_2(t))\). Their changes are linear combinations of the two differences just given on that axis. Both axes thus measure the same real displacement. All four cubeness conditions still enter the rational lift.

Each cube reading \(L\) on this closed chamber lies in \([0,K^3]\). This follows from monotonicity and the endpoint values, since \(F_j\) decreases and the affine readings increase. For every reading, \(|L(t)-L(s)|\ge K^{-6}|t-s|\), by \(b\ge K^{-6}\) and \(0<|D(t)|,|D(s)|\le K^3\). Factoring the difference of two cubes with roots in \([0,K]\) then gives the simultaneous lower bound
\[
\min_{L\in\{t,A,F_1,F_2\}}
  \left|\sqrt[3]{L(t)}-\sqrt[3]{L(s)}\right|
  \ \ge\ \frac{|t-s|}{3K^8},
\]
where \(L=t\) denotes the identity reading. The bound also holds when all four roots at \(t\) are exactly rational. In a compact interval of length \(w>0\) inside the chamber, a menu of \(N\) fixed centers leaves an interval of length at least \(w/[3(N+1)]\) at distance at least \(w/[3(N+1)]\) from each center. Take the middle third of a largest gap between centers and endpoints. All four errors to that menu have a positive lower bound there, independent of \(H(t)\). The positive real lifts exist throughout this interval. At the exact moving choice \(s=t\) on a full grid, all four targets are rational and their errors vanish. A useful moving choice would need an arithmetic estimate attaining small *nonzero* displacement while controlling the height and independence of the target. The real argument neither supplies nor tests that estimate on actual rational lifts. [Earlier distinct-center analysis in the minimum-root coordinate](WholeSquareCenterNewton.md)

There is also a direct check on using the moving vector of the four readings in the published equal-exponent simultaneous bound. On a closed interior subinterval avoiding the finitely many coincidences of \(1,t,A,F_1,F_2\), let \(\eta>0\) be a common separation of these values. The coincidences are finite since the affine readings are distinct, the fractional readings have genuine poles, and the two fractional functions are distinct by the \((1,2)\) column minor. A rational \(t\) gives a reduced common denominator \(D\) of these five readings with \(D\ge \operatorname{den}(t)\ge H(t)/K^3\). For a separate column block the inverse formula
\[
t=\frac{M_{10}F_1-M_{11}}{M_{00}F_1-M_{01}}
\]
gives \(H(t)\le 2K^3 H(F_1)\le 2K^6\operatorname{den}(F_1)\), by clearing the denominator of \(F_1\) before reducing. Thus the relevant denominator grows with \(H(t)\) on either axis. For a block of \(r\) distinct readings written \(1+a_j/D\), the integer shifts satisfy \(|a_i-a_j|\ge\eta D\). In the eligible input range \(\max|a_j|<D\), the bounds used in the existing Hermite–Padé audit give \(c_4\ge(\eta D)^r\) from the separation products and \(c_5\le r(4D)^{r-1}\) from the saddle. The sufficient gate \(c_4<c_5c_8\) in Bennett's Theorem 1.1 therefore requires \(D<r4^{r-1} c_8\eta^{-r}\), with \(c_8\) depending on \(r\) and the exponent only. It fails for large height on this separated compact subinterval for each of the two three-reading blocks and for the full five-reading block. This concerns that theorem's hypotheses. A different construction could use arithmetic beyond the mark separation. [Bennett 1996, Theorem 1.1](https://personal.math.ubc.ca/~bennett/B-Binom.pdf) · [Existing all-order audit in the ordinary cell normalization](WholeSquareHermitePade.md)

## Literature and verification

Bennett–Martin–O’Bryant (2021) use distinct exponents of a single binomial argument in their simultaneous result. Voutier (2022) gives improved effective constants for a single \((a/b)^{m/n}\) with \(a/b\) near one. Calegari–Dimitrov–Tang (2025), §3.2, obtain effective measures for high-order roots of one algebraic number using a dihedral construction. These results do not give an effective bound for the four coupled equal-exponent readings on the separated compact interval. At a fixed irrational target, an effective lower bound on the error would still require an upper bound that decreases with height along the actual grid points. The mark calculation supplies no such upper bound in the interior. [Bennett–Martin–O’Bryant](https://personal.math.ubc.ca/~bennett/BeMaOb-Integers-2021.pdf) · [Voutier](https://arxiv.org/abs/2111.01044) · [Calegari–Dimitrov–Tang, §3.2](https://arxiv.org/html/2510.04156v1#S3.SS2)

Lean checks the lower and column mark identities, integer separation, nonzero tangent, denominator clearing, the abstract anchored sixth-power inequality, and the scaled real error floor. The chamber endpoint substitutions, constants \(138,105\), finite-menu argument and application of the published theorem's hypotheses are written above. There is no effective bound for all fixed-core lifts or subcritical global height estimate from this argument. [Lean](../lean/WholeSquareCoreRealApproximation.lean) · [Pinned kernel audit](../evidence/WholeSquareCoreRealApproximation.kernel.log)
