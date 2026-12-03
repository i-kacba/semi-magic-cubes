# A determinant cut for projective Heron lines

Let \(M_d(H)\) count primitive positive integral triples \((a,b,c)\) of maximum at most \(H\), with \(F(a,b,c)=d u^6\) for a positive integer \(u\) and signed sixth-power-free \(d\ne0\). Put
\[
 p=3/\sqrt6,\qquad q=(p+1)/2,\qquad \beta=p/36=1/(12\sqrt6).
\]
Uniformly in all \(d\) and \(H\ge1\),
\[
 M_d(H)\ll\big(H^p|d|^{-2\beta}+H^q|d|^{-\beta}\big)(\log(2H))^{14}. \tag{1}
\]
For the number \(N(Y)\) of labelled primitive grids with one same-axis projective pair of height product at most \(Y\), this yields
\[
 N(Y)\ll Y^{\kappa_0}(\log(2Y))^{29},\qquad
 \kappa_0=\frac{3/2+p/3}{1-p/18}=2.0476\ldots . \tag{2}
\]
An unconditional fractional moment of the rank-dependent packet count gives a strict further saving, described below. The unweighted use of (1) gives the proposed exponent \((3+3/\sqrt6)/2\) up to logarithms. [Earlier projective pair injection](WholeSquareHeronProjectivePairs.md) · [Earlier height transfer](WholeSquareHeronTwoLineHeight.md)

## Every curve meeting the nonzero chart has genus at least two

Write \(S_d\subset\mathbb P^3\) for \(F(a,b,c)=d u^6\), and work on \(a b c u\ne0\). Set \(A=a/u,B=b/u,C=c/u\). The three marks are
\[
 (x_0,y_0)=(4AB,4(A^3+B^3-C^3)),\quad
 (x_1,y_1)=(4AC,4(A^3+C^3-B^3)),\quad
 (x_2,y_2)=(4BC,4(B^3+C^3-A^3)).
\]
They lie on \(E_d:y^2=x^3+16d\), with \(y_0y_1+y_0y_2+y_1y_2=-16d\) and every \(x_i\ne0\). The affine image is in the open \(U_d\) of the projective trace surface \(W_d\). Its inverse on the image is regular, since for example
\[
 A=\frac{x_2(y_0+y_1)}{2x_0x_1},
\]
and the other coordinates have cyclic inverses. This works over every characteristic-zero field, with arbitrary coordinate signs and with coincident marks or zero ordinates.

For a geometrically integral curve meeting this chart, its projective normalization maps to \(E_d^3\) by extension across the finite complement of the chart. The inverse implies the map is nonconstant. A rational curve has constant map to an abelian variety. A genus-one normalization maps as a translation of a homomorphism after choosing an origin over the algebraic closure, and would give an elliptic translate in \(W_d\) meeting \(U_d\). The fixed-twist pole exclusion forbids this on the entire indicated open. Thus the normalized genus is at least two. An integral projective curve of degree at most three has normalized genus at most one by the plane genus formula or by generic birational projection to a plane. This includes singular curves. [Geometric elliptic-translate exclusion](WholeSquareHeronFixedTwist.md#a-geometric-exclusion-of-elliptic-translates) · [Maps of curves to abelian varieties, Milne](https://www.jmilne.org/math/CourseNotes/AV.pdf)

## Sum of curve contributions with the coefficient factor

The projective surface is geometrically integral by the squarefree-polynomial argument for \(F\) over \(\mathbb C(a,b)\) followed by Eisenstein in \(u\). Its defining homogeneous polynomial is primitive since the coefficient of \(c^6\) is one, with sup norm \(\max(2,|d|)\). A counted point has primitive projective coordinates and height \(O(H)\), since \(|F|\le3H^6\) and \(u\le3^{1/6}H|d|^{-1/6}\). CCDN Theorem 3.1.1 at dimension two and degree six gives a hypersurface of degree
\[
 \ll H^{p/2}\,|d|^{-\beta}\,b(F-du^6)+\log(2H)
\]
vanishing at all these points with its equation nonzero on the surface. Corollary 3.2.3 bounds \(b(F-du^6)\) by \(O(\log(2|d|))\) in fixed degree. On occupied classes \(|d|\le3H^6\), so \(\log(2|d|)\ll\log(2H)\) and \(H^{p/2}|d|^{-\beta}\gg H^{1/\sqrt6}\). The second term in the degree bound is absorbed. The reduced curve components of the cut have total degree at most
\[
 D_*=C_1 H^{p/2}|d|^{-\beta}\log(2H)
\]
by Bézout, with absolute \(C_1\) chosen so that \(D_*\ge4\) and \(D_*\gg\log(2H)\). Boundary components in \(a b c u=0\) contain none of the target points. For a \(\mathbb Q\)-irreducible geometrically reducible component of degree \(e\), its rational points must lie on two distinct conjugate geometric components. The finite intersection bound gives at most \(e^2\) such points in \(\mathbb P^3\), hence \(O(D_*^2)\) in total. The argument is set-theoretic and includes singular points and intersections of components. [Geometric integrality of the surface](WholeSquareHeronProjectivePairs.md#a-uniform-collision-bound) · [CCDN, Theorem 3.1.1 and Corollary 3.2.3](https://arxiv.org/html/1904.13109)

For the geometrically integral curves that meet the chart, every degree \(e\) is at least four. Binyamini–Cluckers–Kato Theorem 1 gives \(O(e^2 H^{2/e}(\log(2H))^{12})\) uniformly in their coefficients and smoothness. The function \(e\mapsto eH^{2/e}\) has its maximum on \([4,D_*]\) at an endpoint, by the sign of the derivative of \(\log e+2\log H/e\). Thus
\[
 \sum e^2 H^{2/e}\le D_*\max(4H^{1/2},D_*H^{2/D_*})
 \ll D_*H^{1/2}+D_*^2 .
\]
This proves (1), including its logarithm. A split at \(e=\log H\) instead gives the same powers with at most an extra logarithm and is the finite sum proved in Lean. The generic quadratic dependence on degree in this curve theorem is optimal in the unrestricted family. A better exponent from the curve sum would require a bound specific to the cut components, such as a restriction on large singular or nongeometric components. A classical fixed-degree estimate with a degree-dependent constant supplies no uniform improvement for cuts whose degree grows. [Binyamini–Cluckers–Kato, Theorem 1 and optimality](https://arxiv.org/html/2401.03982) · [Earlier determinant-cut template](WholeSquareRarityMovingEuler.md#global-sparsity-in-primitive-root-height)

## A fractional moment of the rank roster

Let \(m_d\) be the number of rational points of \(S_d\) on the nonzero chart, with no height restriction. The torus inverse and the geometric uniform Mordell–Lang bound give \(m_d\le C^{1+3r(d)}\), where \(r(d)=\operatorname{rank}E_d(\mathbb Q)\) and \(C>1\) is absolute. A pointwise bound on \(r(d)\) would improve some subclasses, for example bounded ranks. A uniform \(r(d)=o(\log |d|)\) would give \(M_d(H)\ll_\varepsilon H^\varepsilon\) and \(N(Y)\ll_\varepsilon Y^{3/2+\varepsilon}\). The following unconditional average is enough for a strict power improvement in (2). [Uniform rank-dependent roster](WholeSquareHeronFixedTwist.md#mordelllang-and-uniformity)

Use the standard dual rational \(3\)-isogenies between \(E_d\) and \(y^2=x^3-432d\). The nonzero kernel points have abscissa zero and are defined over \(K=\mathbb Q(\sqrt d)\) and \(K'=\mathbb Q(\sqrt{-3d})\), respectively. Restriction of the Kummer cohomology class to the corresponding field is injective because its degree divides two and the group has order three. The classes there are cubic characters. At a prime not above \(6d\) both curves have good reduction and the isogeny kernel is étale, so the Kummer classes are unramified. At primes above \(6d\) away from three, the inertia dimension is at most one per place by the tame unit group. At three it is bounded by an absolute constant from \([K_v:\mathbb Q_3]\le2\). The ray class exact sequence therefore bounds the two cokernel dimensions by \(\log_3|\mathrm{Cl}(K)[3]|+O(1+\omega(6d))\) and its analogue for \(K'\). This uses the maximal orders and allows either field to be \(\mathbb Q\), with trivial class group. The sum of the two dimensions bounds the Mordell–Weil rank since the composite is multiplication by three. [Isogenies and Néron models, Silverman](https://doi.org/10.1007/978-0-387-09494-6) · [Ray class reciprocity, Milne](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

Taking powers and using the arithmetic–geometric mean inequality gives
\[
 3^{r(d)/2}\ll_\varepsilon |d|^\varepsilon
 (|\mathrm{Cl}(K)[3]|+|\mathrm{Cl}(K')[3]|).
\]
Write \(d=\delta m^2\) with \(\delta\) signed squarefree. The discriminants of the two fields have magnitude at most \(4|\delta|\) and \(12|\delta|\), respectively, and the map \(\delta\mapsto\mathrm{sf}(-3\delta)\) is an involution. Davenport–Heilbronn bounds the sum of each class-group weight over \(|\delta|\le R/m^2\) by \(O(R/m^2)\). The convergent sum over \(m\) proves \(\sum_{0<|d|\le R}3^{r(d)/2}\ll_\varepsilon R^{1+\varepsilon}\). In particular
\[
 \sum_{0<|d|\le R}m_d^\gamma\ll_\varepsilon R^{1+\varepsilon}
 \quad\text{for}\quad 0<\gamma\le\min\{1/4,\log 3/(6\log C)\}. \tag{3}
\]
The use of the field average is weighted by the point-count moment after the cube and sixth scales have been summed. [Davenport–Heilbronn, Bhargava–Varma Theorem 1](https://arxiv.org/html/1401.5875)

## Transfer to the moving pair

For boxes \(H_1\le H_2\) with \(H_1H_2\le Y\), each physical pair is among the class collisions, and the projective pair is injective on primitive grids at fixed labels. If \(H_1<Y^{9/20}\), choose the smaller triple freely and use \(M_d(H_2)\ll H_2^p(\log(2H_2))^{14}\). This gives exponent \(p+(9/20)(3-p)\). Otherwise set
\[
 \theta_\gamma=\frac{3-p+p\gamma}{2(1-2\beta+2\beta\gamma)},\qquad
 \kappa_\gamma=\frac{3+p}{2}-2\beta\theta_\gamma.
\]
For \(|d|\le Y^{\theta_\gamma}\), the first term of (1) dominates both fibres since \(\beta\theta_\gamma<(p-q)9/20\). On a dyadic class interval of scale \(R\) in this range, interpolate the product of those two bounds with \(m_d^\gamma\), then sum by (3). The contribution, up to \(Y^\varepsilon\), is
\[
 Y^{p(1-\gamma/2)}R^{1-4\beta(1-\gamma/2)}.
\]
The exponent in \(R\) is positive, so summing reaches \(Y^{\kappa_\gamma+\varepsilon}\) by the defining balance. For \(|d|>Y^{\theta_\gamma}\), choose the smaller triple freely and use (1) on its partner. The two exponents are \(\kappa_\gamma\) and \((3+q)/2-\beta\theta_\gamma\), and the latter is smaller. The unbalanced contribution also has smaller exponent for \(0\le\gamma\le1/4\). Summing the dyadic height boxes and the fixed number of label choices proves \(N(Y)\ll_\varepsilon Y^{\kappa_\gamma+\varepsilon}\). For \(\gamma=0\) elementary summation gives (2) with the displayed log power. Since \(p>6\beta\), \(\theta_\gamma>\theta_0\) for every \(\gamma>0\), so (3) strictly improves the power in (2). The explicit strength of the additional saving depends on \(C\).

The exponent bound concerns the strata with a controlled projective pair. A corollary of (2) is a power saving over \(B^{4/3+\varepsilon}\) for \(B\le Z<2B\) and \(Y\le B^{4/(3\kappa_0)-\eta}\), at any fixed \(\eta>0\). The existence of such a pair in every grid and an absolute pair-height bound remain open. [Projective pair injection and permutation exceptions](../lean/WholeSquareHeronProjectivePairs.lean) · [Unrestricted root-box count](WholeSquareDeterminantCount.md)

Lean checks the torus map, its regular inverse formulas, the finite curve sum with a logarithmic split, interpolation and the exact exponent comparisons. The geometric extension and genus bound, the determinant and curve results, the ray class estimates and the assembly of the asymptotic counts are written arguments. [Lean](../lean/WholeSquareHeronDeterminantCut.lean) · [Pinned axiom audit](../evidence/WholeSquareHeronDeterminantCut.kernel.log)
