# A uniform count on the Euler completion surface

Let \(N_E(B)\) count positive distinct primitive integer root grids of maximum at most \(B\) whose eight marked roots come from the Euler secants, with any of the finitely many labelings. Then
\[
 N_E(B)\ll B^{7/12}(\log(2B))^{12}.
\]
The bound includes all moving Euler parameters. The degree of the nine-root surface in its actual root embedding is \(36\). Its smooth cyclic model has trivial Albanese and a birational canonical map. Birationality gives the finiteness of the small-degree curve components needed for the estimate. [Lean certificates](../lean/WholeSquareRarityMovingEuler.lean) · [Pinned audit](../evidence/WholeSquareRarityMovingEuler.kernel.log)

## Degree in the root embedding

Write \([p:q:r]\) for the Euler plane and set
\[
 M=p^2+3q^2,\quad \Delta=M^3-r^6,\quad X=r^3-pM,\quad Y=pr^3-M^2.
\]
Let \(V_8\subset\mathbf P^7\) be the closure of the eight-root image. Its coordinates, after a fixed invertible linear change, are the degree-ten forms
\[
 \bigl(\Delta rX,\ \Delta rqM,\ \Delta Y,\ \Delta qr^3,\
 r^3M^2X,\ (M^3+2r^6)Y,\ r(2M^3+r^6)X,\ Mr^4Y\bigr).
\]
On \(r=1\) these are the sums and differences of the four pairs of corner and secant roots, up to fixed scalar factors and the common denominator clearing factor \(\Delta\). The secant identities in Lean recover the four exterior roots together in this scale. The projective corner inverse recovers \(p/r,q/r\) on the dense open, so the map to \(V_8\) is birational. [Corner inverse](WholeSquareLowDegreePoints.md) · [Secant identities](../lean/WholeSquareRarityMovingEuler.lean)

The common base points have the following multiplicities over \(\overline{\mathbf Q}\).

- If \(\Delta\ne0\), the first four sections have a nonzero member. At \(r=0\) the third is \(-M^5\). At \(r\ne0\) the fourth works for \(q\ne0\), while \(q=0\) and \(X=0\) would force \(\Delta=0\). On \(\Delta=0,\ r\ne0\), the sixth and seventh impose \(X=Y=0\). Substituting \(p=r^3/M\) and \(M^3=r^6\) gives \(q=0,\ p^3=r^3\). At \(r=0,\ \Delta=0\) the two points are \(M=0\).
- At a finite base point \(r=1,\ p=a,\ q=0,\ a^3=1\), the first four sections vanish to order at least two. The linear parts of \(X,Y\) are \(-3a^2(p-a),-3(p-a)\). Thus the first multiplicity is one and the only next base direction is \(p-a=0\). In the chart \(p=a+qe\) the linear parts of \(X/q,Y/q\) at the next centre have determinant \(9a\). Hence the second multiplicity is one and the next exceptional has no base point.
- At an isotropic point use \(q=1\) and local coordinates \(M,r\). All degree-five initial forms are divisible by \(M\), and the sixth has initial form \(-M^5\). The first multiplicity is five and the only next base direction is \(M=0\). In the chart \(M=ru\), cancel \(r^5\). The resulting forms use \(x=r^2-pu,\ y=pr-u^2,\ \delta=u^3-r^3\) and have order at least four at \(r=u=0\). The fourth has initial form \(r\delta q\), so the second multiplicity is four. In the next chart \(u=rs\), the fourth section after cancellation is \(q(s^3-1)\) on \(r=0\). At \(s^3=1\) the sixth section equals \(3p\ne0\). The complementary direction \(s=\infty\) has first section \(-p\ne0\) after cancellation. Thus the second blowup resolves the root map there.

Use the twelve-blowup plane \(P\) of the cyclic model, with the additional third isotropic blowup carrying base multiplicity zero for this map. Let \(H\) be the line pullback. Let \(A_1,A_2,I\) sum the total transforms of the first, second, and third exceptional divisors in the two isotropic clusters, and \(E_1,E_2\) sum the corresponding transforms in the three finite clusters. The root hyperplane bundle on \(P\) has class
\[
 R=10H-5A_1-4A_2-E_1-E_2,\qquad
 R^2=100-2(25+16)-3(1+1)=12 .
\]
The resolved map is birational, so \(R^2=\deg V_8\). For \(V_9\), the closure in \(\mathbf P^8\) of the Euler nine-root image, the projection omitting the ninth root has centre disjoint from \(V_9\) by the ninth additive equation. Its fibres are finite since a line through the centre cannot be contained in \(V_9\). The projection has generic degree three by the nonsplit cube class \(F(m^3,z)\). The ninth-root hyperplane bundle is the pullback of that of \(V_8\), giving \(\deg V_9=3\deg V_8=36\). This uses the degree in the root coordinates in which a primitive positive representative has projective height equal to its largest root. [Ninth-root cover and geometric integrality](WholeSquareEulerCubicSurface.md) · [Base-chart identities and squares](../lean/WholeSquareRarityMovingEuler.lean)

## The Albanese and covering gonality

Let \(\pi:S\to P\) be the smooth cyclic triple model and \(\Lambda=9H-4A_1-4A_2-I-E_1-E_2\) its covering bundle. Write \(M_0=2H-A_1-A_2\) for the class of a general \(m\)-fibre, and \(C_0=3H-A_1-A_2-I-E_1-E_2\) for the strict transform of the smooth plane cubic \(z=0\). Put \(T=K_P+2\Lambda\). The divisor identities are
\[
 K_P+\Lambda=3M_0,\qquad T=6M_0+C_0,\qquad
 M_0^2=0,\quad M_0C_0=2,\quad TC_0=9,\quad T M_0=\Lambda M_0=2 .
\]
A general fibre on \(P\) is a smooth conic. For \(j\ge0\), \(H^1(P,\mathcal O(jM_0))=0\) by induction from rationality of \(P\), using restriction to one smooth fibre, where the restricted bundle is trivial. The sequence for \(C_0\) gives \(H^1(P,\mathcal O(T))=0\) since \(H^1(P,\mathcal O(6M_0))=0\) and the restriction has degree \(9\) on the smooth elliptic curve. Serre duality and \(\pi_*\mathcal O_S=\mathcal O_P\oplus\mathcal O_P(-\Lambda)\oplus\mathcal O_P(-2\Lambda)\) now give \(h^1(S,\mathcal O_S)=0\). The Albanese therefore has dimension zero. A rational map from this smooth projective model to an abelian variety extends and factors through the Albanese, hence is constant. The same holds for rational maps on the birational Euler open. [Resolved cover and ramification formula](WholeSquareEulerCubicSurface.md) · [Boundary class and fibres](WholeSquareEulerExceptionalCurves.md) · [Cyclic pushforward, Pardini](https://doi.org/10.1515/crll.1991.417.191)

For a general conic fibre \(D\) on \(P\), the restriction \(H^0(P,T)\to H^0(D,\mathcal O_D(2))\) is surjective. Indeed \(D\) meets \(C_0\) in two distinct points. Prescribe values there using the degree-nine bundle on \(C_0\), then lift to \(T\) using \(H^1(P,6M_0)=0\). The section of \(C_0\) times a section of \(6M_0\) supplies the one-dimensional kernel of the two evaluations on \(D\). By finite duality,
\[
 \pi_*K_S=\mathcal O_P(T)\oplus\mathcal O_P(3M_0)\oplus\mathcal O_P(K_P).
\]
On the general smooth genus-four fibre above \(D\) the restricted pushforward summands have degrees \(2,0,-2\). The first two receive all global sections on the fibre by the preceding surjectivity and the pullback sections of \(3M_0\). Thus the global canonical system induces the full canonical embedding on the general fibre. This fibre admits the degree-three map to \(D\); a simultaneous degree-two map to a line would give a birational image of bidegree \((2,3)\) in \(\mathbf P^1\times\mathbf P^1\), of genus at most two. The fibre is therefore nonhyperelliptic. Ratios of the \(6M_0\) sections times the section of \(C_0\) recover \(m\) in the global canonical map. It follows that \(K_S\) is birationally very ample, by restricting to an open embedded by the canonical map. [Genus-four fibre hypotheses](WholeSquareEulerExceptionalCurves.md) · [Birational very ampleness and covering gonality, Bastianelli–De Poi–Ein–Lazarsfeld–Ullery, Theorem 1.10](https://arxiv.org/abs/1511.01359)

The covering gonality of \(S\) is consequently at least three. In particular there are only finitely many geometrically integral **nonplanar** curves of degree at most five in \(V_9\) over \(\overline{\mathbf Q}\). Their normalizations have genus at most two by Castelnuovo's bound, using birational projection to \(\mathbf P^3\) when the span has higher dimension. Every such normalization has gonality at most two. Curves of bounded projective degree have bounded Hilbert polynomials, by the plane genus bound on arithmetic genus, and are parametrized by finitely many finite-type Hilbert schemes. Infinitely many such curves would give a positive-dimensional family of distinct integral nonplanar curves. A proper closed subset of a surface contains only finitely many curves as components, so the family would cover \(V_9\). Normalizing the general members and using the birational map to \(S\) would contradict its covering gonality. This finiteness addresses all occurrences of degree-four and degree-five curves in varying auxiliary cuts, including isolated curves with infinitely many rational points.

## Global sparsity in primitive root height

Fix a generic rational linear projection of \(V_9\) to \(\mathbf P^3\) with centre disjoint from \(V_9\). It is finite and birational, has a fixed geometrically integral degree-\(36\) hypersurface image, and increases height by at most a fixed factor. Castryck–Cluckers–Dittmann–Nguyen, Theorem 3.1.1 at \(n=2,d=36\), cuts out every rational point of height at most \(B\) by a polynomial nonzero on that image, of degree \(O(B^{3/(2\sqrt{36})})=O(B^{1/4})\). Pull back the cut. In the original root embedding its reduced curve components over \(\mathbf Q\) have total degree \(O(B^{1/4})\) by Bézout. [Auxiliary hypersurface theorem](https://arxiv.org/abs/1904.13109)

For a geometrically integral component over \(\mathbf Q\) of degree at most five, the plane exclusion removes the planar case and the rational twisted-cubic exclusion removes the only nonplanar case of degree three. The remaining curves lie in the fixed finite set above and have degrees four or five. Binyamini–Cluckers–Kato, Theorem 1, gives a combined \(O(B^{1/2}(\log(2B))^{12})\) from them. An irreducible \(\mathbf Q\)-component of degree at most five that is geometrically reducible contributes at most \(25\) rational points, since rational points belong to the intersection of two distinct conjugate components. These intersections contribute \(O(B^{1/4})\) in total. [Plane exclusion](plane_equation.md) · [Rational twisted cubics](twisted_cubic_elementary.md) · [Uniform projective curve bound, Binyamini–Cluckers–Kato](https://arxiv.org/abs/2401.03982)

Write \(D_{\mathrm{tot}}\ll B^{1/4}\) for the degree sum. The curve bound on each component of degree \(d\ge6\) is \(O(d^2 B^{2/d}(\log(2B))^{12})\), uniformly in the equations of the component. For \(6\le d<24\), use \(d^2\le24d\) and \(B^{2/d}\le B^{1/3}\). For \(d\ge24\), use \(B^{2/d}\le B^{1/12}\) and \(\sum d^2\le D_{\mathrm{tot}}^2\). Both sums are \(O(B^{7/12}(\log(2B))^{12})\). The bound transfers directly to positive primitive representatives, which are unique, and to dyadic counts by replacing \(B\) with \(2B\). The finitely many Euler labelings only change the constant. [Summation in Lean](../lean/WholeSquareRarityMovingEuler.lean)

## Consequence for the all-grid count

The argument gives a power saving for the entire moving Euler contribution. The resulting upper bound still grows with height, so the Euler contribution must be retained in an exact count of all grids. Weak Bombieri–Lang for \(S\) would give a proper closed exceptional set. Faltings would then leave a finite union of rational or elliptic exceptional curves to analyze, along with finitely many points. The covering gonality argument allows isolated low-gonality curves, and the existing branch-contact results leave moving higher-bidegree and cubic-split cases open. The Albanese calculation concerns a direct map from \(S\). A descent through another cover or a finite-rank torus argument would need an arithmetic condition forcing all eligible points into the relevant subgroup. [Low-genus open cases](WholeSquareEulerExceptionalCurves.md) · [Counting target](WholeSquareRarityCount.md)

For another specified eight-mark surface, project off the missing root and form its finite ninth-cube cover. A geometrically integral component dominating a degree-\(e\) eight-root surface has root degree \(e\) or \(3e\), according to the cube class. The same projective cut and uniform curve bound apply with the resulting degree and with independent control of the low-degree components of that surface. Known nonclosing branches delete at all heights and known fixed higher-genus curves delete beyond a qualitative cutoff. For the other unresolved strata the all-grid count requires their own estimates or the original moment on that residual set. The Euler result uses no assumption that the eight-mark space is exhausted by the Euler locus and a finite list of other surfaces. [Counting decomposition](WholeSquareRarityCount.md) · [Certified nonclosing Euler branch](WholeSquareRarityEulerDensity.md)

Lean checks the coordinate identities, blowup chart factors, finite tangent determinant, divisor arithmetic and the finite summation. The geometric transitions, the fixed-curve argument and the two determinant estimates are written applications of the cited results.
