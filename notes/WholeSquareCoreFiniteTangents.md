# Finite-place budget of the six fixed-core tangents

Use the sorted reciprocal-content chart with \(M_{ij}=c_{ij}^3\), \(t\in(\tau,r_2)\), \(0<\tau<r_2<r_1<r_0\). The smooth full curve \(X\) maps to the \(t\)-line with degree \(81\). Write \(E_R,E_C\) for the two plane cubics in the projective row and column root coordinates. Their maps to the same parameter line have degree nine and disjoint branch triples \(\{0,\tau,\infty\}\) and \(\{r_2,r_1,r_0\}\). The projections \(X\to E_R,E_C\) have degree nine. [Fixed-core model](WholeSquareFixedCoreFibre.md) · [Real tangent estimate](WholeSquareCoreRealApproximation.md)

## The residual points and common zeros

For each marked value \(m\), take the tangent on the opposite cubic at the positive rational anchor \(P_m\). Normalize by its two anchor ratios. In projective coordinates \([W:X_1:X_2]\) that anchor is \([1:1:1]\), and the cubic and tangent are
\[
 X_2^3=R X_1^3+(1-R)W^3,\qquad L=X_2-RX_1+(R-1)W.
\]
Here \(R>1\) on both axes because the constant coefficient in the affine axis equation is negative. Substitution of the tangent gives the divisor \(2P_m+P_m^*\), with
\[
 P_m^*=\left[1:\frac{R-2}{R+1}:\frac{1-2R}{R+1}\right].
\]
The tangent has no intersection at \(W=0\) since \(R(R^2-1)\ne0\). The remaining affine factor is \((R+1)(X_1-1)+3\), so the contact is exactly two and the residual is simple. In particular there is no flex. The second residual ratio is negative.

The possible zero of the first residual ratio, \(R=2\), is excluded using another of the three positive rational anchors on the same cubic. If \(v^3=a+bu^3\) and \(bu^3=2v^3\), then \(a=-v^3\). A second anchor \(y^3=a+bx^3\) with \(x\ne u\) gives \((uy)^3+(uv)^3=2(vx)^3\). The signed rational cube-progression classification forces \(x=u\) since \(v x>0\). This handles the possible collision with the zero mark of the first coordinate in each axis chart. [Cube-progression theorem](../lean/CubeProgressions.lean#L338) · [Application in Lean](../lean/WholeSquareCoreFiniteTangents.lean)

On \(E_R\), the base value of the residual of an anchor at \(r>\tau\) is
\[
 s_\tau(r)=r\left(\frac{2\tau-r}{2r-\tau}\right)^3.
\]
It lies below \(\tau\) by the negative second ratio, is finite, and is nonzero by the preceding argument. Its derivative is
\[
 s'_\tau(r)=-\frac{2(2\tau-r)^2(r+\tau)^2}{(2r-\tau)^4}.
\]
It is strictly decreasing on \(r>\tau\), including across the possible stationary value \(r=2\tau\). Consequently the three row-cubic residual values are distinct and avoid all six marks. On \(E_C\), use \(u=F_1(t)\), with \(F_2(t)=a'+b'u\), \(a'<0<b'\). The same formula in \(u\) places its three distinct residuals below \(-a'/b'=F_1(r_2)\). The decreasing Möbius map \(F_1\) maps \((r_2,r_0)\) bijectively onto \(u<F_1(r_2)\). The only mark there is \(r_1\), where \(u=0\), already excluded. Thus all twelve base values are distinct.

Each tangent section on \(X\) has degree \(27\). Over the marked \(m\) it vanishes at three of the \(27\) geometric points in the fibre, with order \(6\) at each. Indeed the opposite elliptic coordinate is fixed at \(P_m\), and the other degree-nine cubic has three points of ramification index three. Over the residual value \(s_m\) it vanishes at nine of the \(81\) geometric points, simply. Both projections are unramified there. The six tangent sections have disjoint support, with \(18\) points of order \(6\) and \(54\) simple points in total. The assigned marked contacts have degree \(108\) out of \(162\). Every other point of a marked fibre is missed by the assigned tangent.

## Exact phase product and prime depths

In affine normalized coordinates write \(x=X_1/W\), \(y=X_2/W\), \(w=1+R(x-1)\). On the cubic,
\[
 (y-w)(y^2+yw+w^2)
 =-R(R-1)(x-1)^2\big((R+1)x+2-R\big).
\]
Rotate \(x,y\) by independent cube roots of unity. Multiplication over the three \(y\)-phases first gives \(y^3-(1+R(\zeta^i x-1))^3\). Applying this identity and multiplying the three \(x\)-phases gives
\[
 \prod_{i,j=0}^2\big(\zeta^j y-1-R(\zeta^i x-1)\big)
 =\big(-R(R-1)\big)^3(x^3-1)^2
 \big((R+1)^3x^3+(2-R)^3\big).
\]
Homogenizing gives a polynomial of degree three in \((W^3,X_1^3,X_2^3)\). Its divisor on \(X\) is exactly \(2\pi^*[m]+\pi^*[s_m]\) for \(\pi:X\to\mathbf P^1_t\). The simple residual term uses one third of the section degree. [Algebra and local valuation in Lean](../lean/WholeSquareCoreFiniteTangents.lean)

Take a primitive pair \((P,Q)\) for \(t\), and use \(\ell_d(P,Q)\) for a primitive integral form vanishing at a base value \(d\), including infinity. To evaluate the homogeneous norm at a rational point of \(X\), use primitive integer root vectors \(\mathbf x_R,\mathbf x_C\). With \(D_*=\Delta_{01;01}\), the two cube vectors are the primitive reductions of
\[
 (D_*Q,D_*P,\Delta_{02;01}P-\Delta_{12;01}Q),\qquad
 (M_{10}Q-M_{00}P,M_{11}Q-M_{01}P,M_{12}Q-M_{02}P).
\]
The contents \(g_R,g_C>0\) of these vectors divide \(D_*\), from coprimality of \(P,Q\) and the determinant of their first two forms. Thus, with a fixed integral scaling of the nine phase lines,
\[
 N_m=\prod_{i,j} L_{m,i,j}(\mathbf x_{\rm opp})
     =\kappa_m\,\ell_m(P,Q)^2\ell_{s_m}(P,Q)/g_{\rm opp}^{\,3}
\]
for a fixed nonzero rational \(\kappa_m\). This identity gives the total prime depth of the phase product at **every** prime, including the normalization correction \(v_p(\kappa_m)-3v_p(g_{\rm opp})\).

For the separate linear factors use the following explicit excluded set \(S\). Include primes dividing \(3D_*\), the core entries, the nonzero numerators and denominators of the anchor and line normalizations, the \(\kappa_m\), the numbers \(R,R-1,R+1,R-2,2R-1\) at the six anchors, and the determinants of all pairs of the twelve primitive base forms. Include also the nonzero scalars relating the displayed cube coordinate forms and the numerators of \(x^3-1,x^3-x_*^3\) to their primitive base forms. All these quantities are given by the fixed core. Pairwise overlaps of any two primitive base form values at the excluded primes have depth bounded by the valuation of their determinant, since \((P,Q)\) is primitive.

At a prime outside \(S\), reducing \(t\) to \(m\) contributes depth \(2v_p(\ell_m)\) to the original rational tangent precisely when both opposite coordinate phases match the anchor. Reducing to \(s_m\) contributes \(v_p(\ell_{s_m})\) precisely in the residual phase. The difference-of-cubes quotient reduces to \(3\) times a square of a unit in either case. All other rational tangent depths are zero. The phase test is unique within the nine phase lines because the two ratios at the mark and the residual are units, and \(p\ne3\). If \(p\equiv2\bmod3\), cubing on the residue units is injective and the rational tangent always matches whichever rational anchor or residual is read. At split primes the geometry only specifies the set of nine possible phases. At these good primes \(v_p(\ell_m)\) is a multiple of three on a full lift, by the zero or pole coordinate cube defining that mark. At any prime, if \(L_{m,0,0}(\mathbf x_{\rm opp})=\lambda_m x_0 (y-w)\) with the fixed normalization \(\lambda_m\), the individual depth is
\[
 v_p(\lambda_m x_0)+v_p(-R(R-1))
 +2v_p(x-1)+v_p((R+1)x+2-R)-v_p(y^2+yw+w^2).
\]
Here \(x_0\) is the first primitive coordinate on the opposite axis. This computes the corrections also at primes in \(S\), together with the exact norm formula. Their contribution is retained as a separate nonnegative sum in the height calculation. The primes dividing the form values remain variable.

For the requested filtering, the numerator of \(t\) selects \(0\), that of \(A(t)\) selects \(\tau\), and those of \(F_1(t),F_2(t)\) select \(r_1,r_2\). The denominators of \(t,A(t)\) both select \(\infty\), and those of \(F_1(t),F_2(t)\) both select \(r_0\). This is exact away from \(S\) using reduced numerators and denominators. Each shared pole corresponds to one order-two contact test and contributes only once.

## Height deficit on a compact real subinterval

Fix a closed interval \(J\subset(\tau,r_2)\) with rational endpoints. Put \(h=\log H(t)\). The two displayed primitive cube vectors give \(3\log\|\mathbf x_R\|_\infty=h+O_C(1)\) and \(3\log\|\mathbf x_C\|_\infty=h+O_C(1)\), where \(C\) is the core. The upper bounds follow from the coefficient sizes and the lower bounds from a nonzero minor of each linear embedding and \(g_R,g_C\mid D_*\). Each phase line has magnitude \(\asymp_{C,J} H(t)^{1/3}\). Its upper bound follows from its coefficients. Its lower bound follows from the norm identity, since \(|\ell_m|,|\ell_{s_m}|\asymp_{C,J}H(t)\) and the other eight phase lines satisfy the upper bound. These comparisons have computable constants.

The six original rational tangent evaluations are nonzero integers. Let \(B\) be the total good-prime mass \(\sum v_p(\ell_m)\log p\) of matched marked phases, \(U\) the corresponding mass for matched residual phases, and \(E_S\) the sum of depths of their product at the excluded primes, times \(\log p\). The equality of actual prime budgets is
\[
 2B+U+E_S=2h+O_{C,J}(1).
\]
Thus \(B\le h+O_{C,J}(1)\) while the entire six-mark mass is \(6h+O_{C,J}(1)\). An effective lower bound \(B\ge(1+\varepsilon)h-O_C(1)\) on the actual rational lifts would give a height cutoff. The mark multiplicities alone supply no such bound on the matched mass. They also do not bound how much mark mass lies at the fixed excluded primes.

Phase-independent covering by the six complete norms spends \(18h+O_{C,J}(1)\) in actual section heights, for a forced mark contribution of \(12h+O_{C,J}(1)\). The six residual factors account for exactly the missing \(6h+O_{C,J}(1)\). Dividing them out leaves the exact square of the six mark forms, up to the bounded normalization, and gives equality of the remaining budgets. This deficit is sharp for fixed nonnegative phase weights. At each mark the uniform guarantee is twice the smallest of the nine weights, whereas its archimedean cost is one third of their sum, at least three times that smallest weight. For weights on the complex phase lines, average with complex conjugation first. This leaves the total cost unchanged and gives the weights seen by the two places of a split prime together. This covers single rational phases, their conjugate pairs and complete norms. Adaptive selection of phases at each prime would need a global bound for the resulting selected evaluations. The fixed product estimate supplies only the complete norm and its explicit residual cost.

This rules out a strict saving from the section orders and phase-independent products of these tangents. The argument leaves open any new arithmetic forcing sufficiently much marked depth into fewer phases on actual full rational points. It gives no effective bound for the full compact chamber.

Lean checks the local factorization, affine zero classification and exact valuation, the nine-phase product, the exclusion of slope two and the weighted cost inequality. The pullbacks, good reduction interpretation, exceptional prime set and comparison of actual logarithmic heights use the written argument. [Lean](../lean/WholeSquareCoreFiniteTangents.lean) · [Pinned kernel audit](../evidence/WholeSquareCoreFiniteTangents.kernel.log)
