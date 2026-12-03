# Ramified tie profiles and simultaneous spectral denominators

Let \((k,u,u;p,q,r)\) be a primitive integral tied sextuple with \(I\) the signed difference of the two second elementary symmetric functions of its cubes. For an actual grid \(|I|=\Delta/H^6\), where \(\Delta\) is the positive six-gap product and \(H\) is the transversal gcd. Let \(D\) denote the square-free representative of signed \(I\). The good primes below satisfy \(\ell>3\). On the two spectral charts use the physical positive \(\Delta\); replacing it by \(\Delta/H^6\) and scaling the cubed scores by \(H^{-3}\) gives the same chart parameters. [Nodal score model](WholeSquareTieTorusQuotient.md) · [Physical spectral charts](../lean/WholeSquareSpectralDenominator.lean)

## Ramification and the cost in integer divisors

At \(\ell\mid D\) the reductions of the two cubed triples have the same characteristic polynomial, because their products and sums agree and \(I\equiv0\). If \(u\) is a unit, some opponent \(s\) has \(s^3\equiv u^3\). The exact factorization
\[
 s^3I=(s^3-k^3)(s^3-u^3)^2
\]
would give an even order of \(I\) if \(s^3-k^3\) were a unit. Thus \(k^3\equiv u^3\) and all three opponent cubes equal \(u^3\) in the residue field. This is the finite node type. If \(u\) is a nonunit, precisely one opponent and \(k\) are units, with the same cube residue. The other two opponents vanish in the residue field. If \(k\) also vanished there, equality of the characteristic polynomials would contradict projective primitivity. These are exactly the two node types in the split double quotient, including their cube phases.

Partition the good part of \(|D|\) as \(D_{\mathrm{fin}} D_{\mathrm{bd}}\) by these two types. The local conclusions assemble into
\[
\begin{gathered}
 D_{\mathrm{fin}}\mid
 \gcd(k^3-u^3,p^3-u^3,q^3-u^3,r^3-u^3),\qquad
 D_{\mathrm{bd}}\mid u,\\
 (D_{\mathrm{fin}}D_{\mathrm{bd}})^3\mid I .
\end{gathered}
\]
At a finite node, the factorization above supplies at least three powers of \(\ell\). At a boundary node take the unit opponent to be \(r\); the same factorization gives \(\nu_\ell(I)=\nu_\ell(r^3-k^3)\). The calculation below gives its exact order and in particular the lower bound three. The resulting discriminant cost is at most \(\tfrac13\log|I|\) for the good part of \(|D|\), with the other divisors still depending on the score heights. [Characteristic and valuation identities in Lean](../lean/WholeSquareTieNodalArithmetic.lean)

## Full axial lift over the two node types

Choose a paired pivot and label the opposite score coming from the transposition fixing the pivot as \(r\). Varying the pivot through the three matched positions permits any choice of \(r\), and swapping the other two labels exchanges \(p,q\). Use
\[
 P=(p/u)^3,\quad Q=(q/u)^3,\quad R=(r/u)^3,\qquad
 (1-PQ)R=2-P-Q.
\]
At this pivot the normalized interior roots are \(pr/u^2,\ r/u,\ qr/u^2\), with the same middle root appearing twice. The four axial cube tests in the genus-82 fibre become
\[
 T=\frac{1-Q}{P-1},\qquad L=\frac{(P-1)^2}{1-PQ},\qquad
 1-X,\quad1-TX,\quad1-L/X,\quad1-TL/X.
\]
These four tests complete the nine roots through the earlier aligned reconstruction. At \(\ell\ne3\) a nonzero radicand is a local cube exactly when its order is divisible by three and its leading unit has cubical residue. In particular if \(T\) is a local cube, take \(X=-s^3\) with \(\nu_\ell(s)\) sufficiently negative. The first two radicands are cubes times principal units, and the last two are principal units. [Genus-82 reconstruction](WholeSquareTieTorusQuotient.md#physical-grids-and-the-arithmetic-limit) · [Axis formula in Lean](../lean/WholeSquareTieNodalArithmetic.lean)

At a boundary node let \(s_0=\nu_\ell(u)>0\) and take \(r\) to be the unit opponent. By the product, \(\nu_\ell(p/u)=j\) and \(\nu_\ell(q/u)=-j\) after swapping them if necessary, with \(0\le j<s_0\). Also \(PQ=(k/r)^3\equiv1\), \(\nu_\ell(R)=-3s_0\), and \(\nu_\ell(I)=\nu_\ell(1-PQ)\). There are three cases.

- If \(j>0\), the order of \(2-P-Q\) is \(-3j\), so \(\nu_\ell(I)=3(s_0-j)\) and \(\nu_\ell(L)=-3(s_0-j)\). The quotient \(T/Q\) is a principal unit, so \(T\) is a cube.
- If \(j=0\) and \(P\not\equiv1\), the numerator \(2-P-Q\) is a unit since \(Q\equiv P^{-1}\). Thus \(\nu_\ell(I)=3s_0\) and \(\nu_\ell(L)=-3s_0\). The residue of \(T\) is \(P^{-1}\), again a cube.
- If \(P,Q\equiv1\), write \(a=P-1,b=Q-1\). Since \(\nu_\ell(1-PQ)=3s_0+\nu_\ell(a+b)>\nu_\ell(a+b)\), the identity \(1-PQ=-(a+b+ab)\) gives \(\nu_\ell(a+b)=\nu_\ell(ab)\). This forces equal depths \(m=\nu_\ell(a)=\nu_\ell(b)\) and \(T\equiv1\). Now \(\nu_\ell(I)=3s_0+2m\) and \(\nu_\ell(L)=-3s_0\).

All boundary profiles therefore pass the full local axial lift at good primes, independently of whether the order is odd. The conclusion concerns the existence of an axial parameter, rather than integrality conditions on one prescribed choice of pivot scale.

At a finite node \(P,Q,R\equiv1\). Put \(m_P=\nu_\ell(P-1)\) and \(m_Q=\nu_\ell(Q-1)\). If \(m_P\ne m_Q\), then \(\nu_\ell(1-PQ)=\min(m_P,m_Q)\), and with \(w=\max(0,m_P-m_Q)\) one has \(\nu_\ell(L)=2w+\min(m_P,m_Q)\). When the minimum is at least two, choose the orders of \(X,Z\) both greater than \(w\). If it is one, choose the orders \(w,w+1\). On the first axis just one of \(X,TX\) is then a unit. Choose its residue to be \(2\) so the corresponding radicand has residue \(-1\), a nonzero cube. The other radicands are principal units.

When \(m_P=m_Q=m\) and the denominator \(1-PQ\) has order greater than \(m\), one has \(T\equiv1\), so the arbitrary negative cubical choice works. Otherwise \(\nu_\ell(L)=m\) and \(T\not\equiv0,1\). For \(m\ge2\) both axial parameters can be small. For \(m=1\), use a point of the smooth plane cubic \(b^3-\bar T a^3=1-\bar T\) in the residue field. Exclude infinity, \(a b=0\), and \(a^3=1\), at most 18 points in total. The Hasse bound guarantees a remaining point for \(\ell\ge31\). Choose \(X\) reducing to \(1-a^3\) and \(Z=L/X\). This handles the remaining case. Thus at every \(\ell\ge31\), both types of tied profile at a node pass the four axial tests. [Two standard local inputs](https://stacks.math.columbia.edu/tag/04GE) · [Hasse bound](https://www.lmfdb.org/knowledge/show/ec.hasse_weil)

Even simple exceptional contact occurs in the full lift. At a good inert prime take \(T=2,\ X=-1,\ Z=\ell\) in the aligned chart. The four axial radicands are units with cube roots, and the three normalized interior values are principal units. With the tied score normalized to one, \(P=1+L+O(L^2)\), \(Q,R=1-2L+O(L^2)\), and \((k/u)^3=1-3L+O(L^2)\). The deviations and \(I\) have orders one and three respectively. In the quotient cone coordinates \(a=z_1^2,b=z_2^2,c=z_1z_2\), exceptional contact on the resolution has order \(\min(\nu_\ell(a),\nu_\ell(b),\nu_\ell(c))\). Since \(ab=c^2\), its parity is the parity of the quadratic extension. This example has contact one. Hence coarse projective integrality supplies neither a fixed set of bad primes for stack-integral points of the canonical quotient nor the multiplicity-two condition of the divisorial orbifold on the resolution. [Physical square class](WholeSquareMixedCubicTieSquareClass.md) · [Cone parity in Lean](../lean/WholeSquareTieNodalArithmetic.lean)

## The two spectral degenerations

Use the safely nonzero differences \(h_1=z^3-y^3,\ h_2=z^3-x^3\) of the native odd parity and \(\rho_i=-4\Delta/h_i^2\). At a good prime put \(e=\nu_\ell(\Delta)\), \(a_i=\nu_\ell(h_i)\). The reduced sextic degenerates at \(0\) if \(e>2a_i\), and at the pole of \(\rho_i\) if \(e<2a_i\). When \(e=2a_i\), reduction is smooth except when \(\nu_\ell(h_i^2-4\Delta)>2a_i\), which is the specialization \(\rho_i=-1\). At odd \(e\) there is no equality case. At \(0\) the two branch triples collide pairwise, giving two rational components with three node intersections after normalization of the reduced factors. At \(-1\) and at the pole the six branch points split into separated triples, giving two elliptic components joined at one node after the finite base change needed to separate the clusters. Exact cancellation in both charts gives
\[
 \gcd(\operatorname{den}\rho_1,\operatorname{den}\rho_2)
 =\frac{g^2}{\gcd(g^2,4\Delta)},\qquad g=\gcd(|h_1|,|h_2|).
\]
In particular the exponent at a good prime is \(\max(2\min(a_1,a_2)-e,0)\). This equality applies to actual grids with or without a tie. Write \(Q_{\mathrm{odd}},Q_{\mathrm{even}}\) for the two spreads divided by two. They are Eisenstein norms \(a^2-ab+b^2\) of two differences of the corresponding cubes, and \(3\Delta=Q_{\mathrm{odd}}-Q_{\mathrm{even}}\). If \(e<2\min(a_1,a_2)\), then \(\nu_\ell(Q_{\mathrm{odd}})>e\), so \(\nu_\ell(Q_{\mathrm{even}})=e\). At an inert prime \(\ell\equiv2\bmod3\), every nonzero Eisenstein norm has even order, by dividing out the two common root depths and using anisotropy in the residue field. Thus for **all** grids at good inert primes of odd \(e\),
\[
 2\min(a_1,a_2)\le e,\qquad
 \ell\nmid\gcd(\operatorname{den}\rho_1,\operatorname{den}\rho_2).
\]
On the even tie the same conclusion holds also at split primes of odd \(e\), since \(Q_{\mathrm{even}}\) is a square. [Spectral equation and spread](WholeSquareSpectralNorm.md) · [Gcd identity in Lean](../lean/WholeSquareTieNodalArithmetic.lean)

There is no corresponding local bound off the ties, even at fixed odd \(e\). Take a good split prime and primitive cube root of unity \(\zeta\). Let \(a,d\) have positive orders \(m,n\) and put \(b=a^2B,\ c=d^2C\). Choose \(B,C\equiv1\) solving
\[
 B=1+Bd^3C^2,\qquad C=1+a^3B^2C.
\]
The Jacobian of the two equations with respect to \(B,C\) is the identity modulo \(\ell\), so Hensel gives both. The additive values are
\[
 F_{ij}=1+a\zeta^i+b\zeta^{-i}+c\zeta^j+d\zeta^{-j}.
\]
All nine are principal units. Each row gap has order \(m\) and each column gap has order \(n\), because the first mode dominates and the three phases have distinct residues. For an odd transversal \(j=j_0-i\), put \(\lambda=\zeta^{-j_0}\). Its product is
\[
 1+(a+d\lambda)^3+(b+c\lambda^2)^3
       -3(a+d\lambda)(b+c\lambda^2).
\]
The coefficients of \(\lambda,\lambda^2\) are three times \(a^2d+bc^2-bd\) and \(ad^2+b^2c-ac\), which both vanish by the two equations. The odd triple is exactly equal before perturbation. Perturbing the additive offsets arbitrarily deeply makes the safe differences nonzero with arbitrarily large orders while preserving \(e=3(m+n)\) and all nine local cube roots. Taking \(m=1,n=2\) fixes \(e=9\). Weak approximation on the additive values allows strict ordering and the absence of either tie at the real place. This improves the earlier local growth obstruction by keeping this particular prime in the support of \(\Delta\) at fixed odd order. [Earlier simultaneous growth control](WholeSquareSpectralLocal.md) · [Fourier cancellation in Lean](../lean/WholeSquareTieNodalArithmetic.lean)

A similar pole control actually lives on the odd tie. Normalize \(u=1\), take \(P=1+h,\ Q=1+hv,\ R=(1+v)/(1+v+hv)\), with \(h=\ell^m\) and \(m\ge3\) odd. The formula
\[
 PQR-1=\frac{h(1+(1+h)v(1+v))}{1+v+hv}
\]
has a simple Hensel zero \(v\equiv\zeta\) in the bracket. Perturb \(v\) arbitrarily deeply so that \(PQR-1\ne0\) but has arbitrarily high order. All scores are principal-unit cubes. The orders of \(P-1,Q-1,R-1\) are \(m\), so the tied defect product gives \(e=3m\) on the primitive score chart. Here \(L\) has order \(m\) and \(T\) is a unit; take \(X,Z\) small to obtain the four axial roots. The two safe differences are both \(k^3-u^3\) in the native odd tie. They give simultaneous denominator growth at fixed odd \(e\) even on the full axial lift. As above, independent real ordering is possible by approximation on the \(P,Q,X\) chart. These are proofs about local lifts and real ordering. Controlling the excess on globally rational grids would require a bound using global rationality of the roots. [Tied pole identity and valuation arithmetic in Lean](../lean/WholeSquareTieNodalArithmetic.lean)

## Orbifold invariants and theorem hypotheses

Let \(\widetilde Y\) be the resolution of the nodal score quotient. The canonical stack of \(Y\) has \(K^2=9\) and
\[
 c_2^{\mathrm{orb}}=63-36(2-\tfrac12)=9,\qquad
 s_2^{\mathrm{orb}}=c_1^2-c_2=0.
\]
Equivalently the split smooth cover has \(K_X^2=c_2(X)=18\). On the different orbifold \((\widetilde Y,\tfrac12\sum E_i)\), with the exceptional curves retained as stack boundary, the numbers are \(K_{\mathrm{orb}}^2=-9,\ c_2^{\mathrm{orb}}=27,\ s_2^{\mathrm{orb}}=-36\). More generally giving the exceptional curves coefficients \(a_i\) changes the smooth Segre number by \(\sum_i 2a_i(1-a_i)\le18\). This entire family has \(s_2^{\mathrm{orb}}\le-36\). [Canonical-model invariants](WholeSquareTieTorusQuotient.md#compact-model-fixed-points-and-invariants) · [Chern arithmetic in Lean](../lean/WholeSquareTieNodalArithmetic.lean)

Roulleau–Rousseau's Theorem 23 requires a strictly positive orbifold second Segre number and concerns entire orbifold curves. Lü–Xu's November 2026 Theorem 2.6 requires the sum of the smooth and canonical orbifold second Segre numbers to be positive, which here is \(-54+0\). Their Theorem 1.1 realizes slopes in \((1,3]\) by a particular construction, whereas the canonical score stack has slope \(1\). Proposition 2.7 also requires a specified semistable base-change construction. Even assigning all 36 nodes to degree-two base change would give the numerical certificate \(-54+36(2-6/5)=-126/5\). More generally the Asega–De Oliveira–Weiss local criterion has \(6h_\Omega^1(A_1)<1\), so its contribution from these nodes is less than 36 and cannot overcome \(-54\). These hyperbolicity and cotangent results give geometric conclusions over \(\mathbb C\). Arithmetic Campana estimates over function fields do not apply to rational points over \(\mathbb Q\), and the simple contact controls show the additional multiplicity hypothesis is already unavailable on this divisorial model at arbitrary good primes. Consequently a fixed set of bad primes for extending the double cover arithmetically, or a numerical integral-point bound for these globally rational lifts, remains an independent input. [Roulleau–Rousseau, Theorem 23](https://arxiv.org/html/1201.5822) · [Lü–Xu, §2 and Theorem 1.1](https://arxiv.org/html/2611.26152v1) · [Asega–De Oliveira–Weiss, Part I](https://doi.org/10.1007/s40879-025-00809-w) · [Gasbarri–Guo–Wang, function-field setting](https://arxiv.org/html/2401.13186v1)

The kernel checks the characteristic comparison, nodal cost, the normalized axial formulas, both algebraic pole controls, the common denominator identity, and the Chern arithmetic. Local Hensel and Hasse arguments, stack geometry and the theorem-scope comparison are in the written argument. [Lean](../lean/WholeSquareTieNodalArithmetic.lean) · [Pinned audit](../evidence/WholeSquareTieNodalArithmetic.kernel.log)
