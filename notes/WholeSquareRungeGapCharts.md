# Runge after primitive root-difference normalization

Let \(V\subset\mathbf P^8\) be the projective fourfold of additive cube grids in root coordinates \(x_{ij}\), and let \(Z=x_{22}\) for a positive sorted primitive integer grid. The earlier cone and single-cell charts each have one geometrically irreducible boundary divisor. Removing several cell divisors from the projective model gives at least \(2r/3\) concurrent components among any \(r\) selected cell divisors. The six-strip and six-line arguments instead give effective estimates in varying strip heights, gap ratios and local phase data. The fixed-rectangle integral section has one geometrically irreducible boundary. These are separate settings for Runge. The difference chart below is on the full fourfold, with all four independent additive offsets retained. [Global literature audit](WholeSquareLiterature.md) · [Cell and strip boundaries](WholeSquareRunge.md) · [Six-line estimates](WholeSquareRungeTerminal.md) · [Fixed-rectangle section](WholeSquareFixedSectionEffective.md)

## Nine phase components with one common point

Normalize by the nonzero horizontal root difference \(w=x_{02}-x_{00}\). The affine chart \(w=1\) has all nine normalized coordinates and four independent cubic additivity equations, together with the linear normalization. Its projective boundary in \(V\) is \(w=0\). There \(x_{02}=x_{00}\), and additivity gives \(x_{i2}^3=x_{i0}^3\) on the other two rows. With \(\zeta\) a primitive third root of unity, the geometric phase choices are
\[
 x_{02}=x_{00},\qquad x_{12}=\zeta^a x_{10},\qquad
 x_{22}=\zeta^b x_{20},\qquad (a,b)\in(\mathbf Z/3)^2 .
\]
This covers all boundary points, including zeros of either of the last two pairs. The same description holds for any choice of one row and two columns, and for the transpose. [Phase equations in Lean](../lean/WholeSquareRungeGapCharts.lean)

Each phase defines a geometrically irreducible component. Eliminate column 2 by these linear equations. The remaining six roots lie above the additive value space of a \(3\times2\) table, with six distinct linear forms on \(\mathbf P^3\). On the chart of any one such form, the five other forms divided by it have independent cube classes over the algebraic closure, by their private simple zeros. The coordinatewise projective cubing map is finite flat, so each phase has one component, the closure of this integral generic fiber. The nine components are distinct on the locus of nonzero cells. Complex conjugation pairs \((a,b)\) with \((-a,-b)\), giving five rational components. [Original Kummer description](translated_pencil.md) · [Orbit count in Lean](../lean/WholeSquareRungeGapCharts.lean)

All nine geometric components meet at the same rational point with every row \((0,1,0)\). Hence on the displayed compactification the largest number \(m\) of concurrent components equals the total \(r\), either over the splitting field or over \(\mathbb Q\). The sufficient Runge inequality \(m|S|<r\) fails even with one place. Any nonempty subset of these components has the same concurrency obstruction. On a resolution, avoidance of the original boundary outside \(S\) pulls back to avoidance of its total inverse image, including the boundary exceptional divisors. The strict transforms alone give a weaker integrality condition. Applying Runge there requires a new intersection count and the positivity hypotheses for those divisors. An argument restricted to the positive comparable chamber would also need control of the finite places that approach their intersections. [Concurrency in Lean](../lean/WholeSquareRungeGapCharts.lean) · [Levin, Theorem 4](https://arxiv.org/html/0805.1345#S2)

## Comparable roots and three different denominator choices

Fix \(C\ge1\) and require \(Z\le C x_{ij}\) at every cell. Every projective real limit of this region has all nine positive coordinates after division by \(Z\). In the difference chart its real limits at infinity lie in the \((0,0)\) phase and avoid the other phases, whose intersections require some root to vanish. This supplies one archimedean branch at infinity. Integrality still requires information at finite places.

For a positive integer \(d\), the least common denominator of all nine ratios \(x_{ij}/d\) is exactly \(d\). In fact their denominators divide \(d\). If their lcm is \(D\), then \(d/D\) divides every root, and primitivity forces \(D=d\). This handles every normalization at once.

- For the chart \(d=x_{ij}\), one common denominator bound \(D\le B\) immediately gives \(Z\le CB\).
- For a difference chart \(d=x_{r\ell}-x_{rj}\), all three parallel steps satisfy
  \[
  x_{i\ell}-x_{ij}\le C^2 d.
  \]
  The cube gap is independent of \(i\). In its factorization by the ordinary step, the quadratic cofactor is at least \(3x_{ij}^2\) and at most \(3Z^2\). Thus \(D\le B\) on any one of the nine horizontal charts or any one of the nine transposed charts yields the existing effective bound
  \[
  Z\le \operatorname{parallelBound}(C^2B)
    =3^{12^{17172}(C^2B)^{36450}} .
  \]
  This implication invokes the separately stated rational-field specialization of Bérczes–Evertse–Győry.
- For a four-corner content chart \(d=L_{ij}\), a bound on the common denominator bounds the content \(L_{ij}\). There is an exact comparable family with \(L_{ij}=1\) at all nine charts and unbounded maximum, on the repeated-row locus. Repeat the row \((2n+1,2n+2,2n+3)\). The array is primitive, its cubes are additive, and any pair of columns has content one. In the content-one affine model this rational line has the all-equal projective direction at infinity. Strict distinctness deletes this locus, so the example is an obstruction on the ambient integral model. A bound for the full distinct locus would need to exploit its additional arithmetic. Bounding one side denominator \(P_{ij}\) or \(Q_{ij}\) alone gives less integral control, since their lcm is \(L_{ij}\).

[Denominator and comparison theorems](../lean/WholeSquareRungeGapCharts.lean) · [Corner denominator identities](WholeSquareNineCornerCharts.md) · [Explicit arithmetic input](WholeSquareWideArithmeticExplicit.md)

## A second obstruction on the bounded-step fibers

For a fixed triple of positive pairwise distinct ordinary steps \(d_0,d_1,d_2\), write \(u_i=2x_{ij}+d_i\). The common cube gap \(H\) gives
\[
 4H=3d_i u_i^2+d_i^3 \qquad (i=0,1,2).
\]
On the projective intersection of the two quadrics in \([u_0:u_1:u_2:t]\), obtained by eliminating \(H\), the four boundary points \(t=0\) have coordinates
\[
 [1:\pm\sqrt{d_0/d_1}:\pm\sqrt{d_0/d_2}:0] .
\]
All three \(u_i\) are nonzero there, and the two independent derivatives in \(u_1,u_2\) give simple points at infinity. If the three step square classes are pairwise distinct, the two ratios give independent square classes. The four points then form one rational orbit, and the ordinary rational Runge count fails even for these fixed offsets. The splitting field is totally real of degree four, giving four infinite places for the four points. Three genuine positive pairs with one common cube gap already realize the independent case, namely \((72,115),(165,178),(618,619)\), with steps \(43,13,1\) and comparison constant \(9\). The certificate is for three pairs, with no assertion of a third column.

When two steps have the same square class, write them \(d=k u^2,\ e=k v^2\) for positive integers \(k,u,v\). For their starting roots \(a,b\), set \(X=u(2a+d)\), \(Y=v(2b+e)\). The equation is \(3k(X+Y)(X-Y)=e^3-d^3\). Distinct integral steps force \(|X-Y|\ge1\). If these steps are at most \(K\), comparability gives the elementary bound \(12Z<C K^3\). This covers the remaining square-class types and uses no integral-point theorem. The branch with two independent ratio classes still admits the earlier effective Bérczes–Evertse–Győry bound once the steps are bounded. [Pair and cutoff certificates](../lean/WholeSquareRungeGapCharts.lean) · [Earlier cubic polynomial](../lean/WholeSquareParallelExplicit.lean)

The common denominator bound for one difference chart is an open input on genuine comparable grids. Comparability bounds real coordinate ratios, while the least common denominator detects the actual integer step. Extending an effective cutoff to the noncomparable region also requires an input there, for example the existing critical cube-gap condition. The phase factorization, intersection point, phase orbit count, fixed-step pole equations, denominator identity and inequalities above are checked in Lean. The geometric Kummer argument, the pole-orbit interpretation and the invocation of Levin are written arguments. The quantitative integral-point input remains an explicit hypothesis in Lean. [Critical gap criterion](WholeSquareWideArithmeticExplicit.md) · [Pinned audit](../evidence/WholeSquareRungeGapCharts.kernel.log)
