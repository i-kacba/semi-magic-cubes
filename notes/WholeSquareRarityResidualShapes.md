# Three counts inside the rectangle-height and axial-twist remainder

Count sorted positive primitive additive grids of height \(Z\le B\), with \(B\ge2\). The previous remainder has every primitive rectangle height greater than \(B^{1-\eta}\) and every axial cubefree gap greater than \(B^{4/3-\eta}\), for fixed \(0<\eta<1\). Each bound here applies to its intersection with that remainder. The counts use a rectangle divisor label, a projection of the two-packet Heron criterion, and a common norm reading for three parallel steps. [Original remainder](WholeSquareRectangleContents.md#the-remaining-family)

## Mixed root deficit and a divisor label

Write the ordered corners of one rectangle as \(a,b,c,d\), with \(a<b,c<d\), and set
\[
 u=b-a,\qquad v=c-a,\qquad s=b+c-a-d,\qquad
 t=a^3+d^3-b^3-c^3 .
\]
Then
\[
 3uv(a+d+s)= s(3d^2+3ds+s^2)+t .
\]
The right hand side is positive when \(s,d>0\) and \(|t|<3d^2\). For fixed \(d,s,t\) in this range, the positive integer \(a+d+s=b+c\) is a divisor of that expression. Once this divisor is chosen, \(a\), \(u+v\), and \(uv\) are all fixed. The only possible ambiguity exchanges \(b,c\). Lean checks the divisor injection with the orientation \(b\le c\) and the finite cardinal bound. [Exact injection](../lean/WholeSquareRarityResidualShapes.lean)

For a full grid \(t=0\) and \(s>0\). One may take \(a,b,c,d\) in the primitive representative of the rectangle, independently of the full-grid scale. A fixed \(d,s\) with \(1\le d\le B\), \(1\le s\le L\le B\) contributes \(O_\epsilon(B^\epsilon)\) primitive rectangles, by the divisor bound. The projective rectangle completion bound adds a further subpower factor. Thus on any set of \(X\) possible positive values of \(d\) up to \(B\), the count is
\[
 N_{\text{deficit}}(B;X,L)\ll_\epsilon X L B^\epsilon .
\]
The same estimate applies to raw integer rectangle labels by the fixed-integer-rectangle divisor argument. In particular with the full endpoint range, a primitive mixed deficit at most \(B^{1/4}\) gives \(O_\epsilon(B^{5/4+\epsilon})\). [Rectangle completion multiplicity](WholeSquareRectangleFamily.md) · [Divisor completion from a fixed actual rectangle](WholeSquareDeterminantCount.md#a-rectangle-bound-with-an-exact-transfer-to-the-full-grid)

The real width comparison is already an integer inequality. If \(H=b^3-a^3\) and \(V=c^3-a^3\) in a full rectangle, then \(3a^2u\le H\), \(3a^2v\le V\), and \(a+d+s=b+c\le2d\). In the exact identity, \(3d^2s\le s(3d^2+3ds+s^2)\). These inequalities give
\[
 9a^5s\le 2HV.
\]
On a dyadic shell with \(a\ge cB\) for a fixed \(c>0\), \(HV\le B^{21/4}\) therefore gives the same \(O_{c,\epsilon}(B^{5/4+\epsilon})\) count. The estimate applies to a single selected rectangle. Its gaps can be smaller than the outer spans, so this test does not require the entire grid to have small width. [Integral width comparison](../lean/WholeSquareRarityResidualShapes.lean)

The positive integer \(s\) is a multiple of six, so \(HV\ge27a^5\). On a thinner real range \(a\ge cB,\ HV\le C B^{5-\kappa}\) with fixed \(c,C,\kappa>0\), this gives the explicit shell cutoff \(B^\kappa\le C/(27c^5)\). [Mixed difference divisibility](../lean/CubeRectangle.lean) · [Integer cutoff inequality](../lean/WholeSquareRarityResidualShapes.lean)

### Signed defects on an eight-mark cohort

Use the southeast probe at height comparable to \(B\), and a damaged rectangle reaching that probe. In the previous convention the additive value at that cell is \(F\), the probe cube is \(j_*^3\), and \(\delta=F-j_*^3\). Thus \(d=j_*\) and \(t=-\delta\). With \(s>0\), a window \(|\delta|\le W\) with \(W<3d^2\) preserves the nonzero divisor expression. An exact label \(d,s,t,a+d+s\) gives the three actual corner roots (up to exchanging \(b,c\)) and the intended missing value. The far row and far column each give a positive cube-difference pair for one of the known gaps \(H,V\). Specifying their ordinary steps determines the pairs, and the remaining additive value is forced. Consequently there are at most \(O_\epsilon(B^\epsilon)\) eight-mark lifts per label with all supplied roots in \(O(B)\). Summing the divisor bound over signed defects gives
\[
 N_{\text{near}}(B;X,L,W)\ll_\epsilon X L (1+W) B^\epsilon .
\]
For \(W\asymp B^{1/2}\) and \(X\asymp B\), this estimate alone can be larger than the full-grid count. Different orientations carry the same \(\delta\). The formula pays once for its range, and gives no signed cancellation inside the range. The Euler-cohort count uses its own matched real-height denominator. Its lower count cannot serve as a denominator for this smaller real stratum without a lower estimate on that same stratum. [Orientation and common defect](WholeSquareRarityCornerDefect.md) · [Matched Euler cohort](WholeSquareRarityEulerCohort.md)

## A cube-sum projection of a Heron pair

In the original semi-magic layout let \(x\) be the root shared by two aligned packets at one position, \(y,z\) the other two roots on its line, and \(S\) the common cube sum. For the normalized Heron inputs \(A=xy/u\) and \(C=xz/u\) at any common positive rational scale \(u\),
\[
 A^3+C^3=(x/u)^3(S-x^3).
\]
Thus the positive cubefree representative of the rational cubic class of \(A^3+C^3\) depends only on the complementary cube sum \(S-x^3\). In the sorted additive layout the crossing transforms the two complementary original lines at this position into the two diagonals of the rectangle omitting that cell's additive row and column. Their common sum is \(S-g_{ij}^3\). Equivalently, on the additive chart, each diagonal uses the two remaining row offsets and two remaining column offsets exactly once. [Two-sided compatibility criterion](WholeSquareHeronPairCriterion.md) · [Crossing, class identity and catalogue in Lean](../lean/WholeSquareRarityResidualShapes.lean)

Fix this one class \(d_s\). Write \(S-x^3=d_s q^3\) in a primitive integral grid. Divide the two roots on each diagonal by \(q\), obtaining two rational points on \(X^3+Y^3=d_s\). Their projective cube coordinates on the fixed Fermat curve after untwisting have height at most \(2B^3\). Changing the sign of one root puts the curve into the difference convention used for the uniform rectangle-fibre packing bound. Its canonical-height upper bound and shortest-vector lower bound still apply, since the nonzero ratio of the two coordinates recovers the cubic class and has height at most the plane height. With the rank bound \(1+2\omega(3d_s)\), the two diagonal points have only \(O_\epsilon(B^\epsilon)\) possibilities, uniformly in \(d_s\). The ordered pair recovers the projective rectangle key. The fibre count for that key gives
\[
 \#\{g: Z\le B,\ \text{a prescribed placement has sum class }d_s\}
 \ll_\epsilon B^\epsilon .
\]
The complete aligned Heron pair already reconstructs at most one primitive grid. This count uses only one compressed reading of that pair. It has no premise about the normalization of the Heron discriminant or the square-class twists of the genus-two quotient. A menu of size \(M\) costs \(O_\epsilon(M B^\epsilon)\). Taking the nine placements and the threshold \(d_s\le B^{5/4}\) gives \(O_\epsilon(B^{5/4+\epsilon})\) grids. Fixing a finite menu gives a subpower height-box count by this argument. [Fermat packing and uniform fibre bound](WholeSquareRectangleFamily.md#uniform-arithmetic-multiplicity-and-the-remaining-image-condition) · [Checked catalogue cardinality](../lean/WholeSquareRarityResidualShapes.lean)

## Three short parallel steps

Fix one ordered row pair and record its three positive ordinary root steps \(a,b,c\). They are strictly decreasing as the column increases, by strict mixed root deficit. Let \(u,v,w\) be the corresponding endpoint sums, and \(G\) the common cube gap. Then \(3au^2+a^3=3bv^2+b^3=3cw^2+c^3=4G\). Put
\[
 X=au,\qquad U=\sqrt{ab}\,v,\qquad V=\sqrt{ac}\,w,\qquad
 C_1=a(b^3-a^3)/3,\qquad C_2=a(c^3-a^3)/3 .
\]
The two norm equations give \(X^2-U^2=C_1\) and \(X^2-V^2=C_2\). The constants are nonzero and distinct. In the real field \(K=\mathbb Q(\sqrt{ab},\sqrt{ac})\) of degree at most four, the four numbers \(X+U,X-U,X+V,X-V\) are algebraic integers. Their paired products show they are units outside the primes of \(K\) above
\[
 N=3a\,|b^3-a^3|\,|c^3-a^3|.
\]
This construction includes coincident square classes and the rational square cases.

Divide \((X+U)+(X-U)-(X+V)=X-V\) by \(X-V\). The resulting three-term \(S\)-unit equation is nondegenerate. The first two numerators sum to \(2X\). The cross differences are \(U-V\) and \(-U-V\). Since \(X,U,V>0\) and \(C_1\ne C_2\), all the required terms and proper subsums are nonzero. The normalized tuple recovers \(X\) by
\[
 \frac{(z_1+z_2)^2}{z_1z_2}=\frac{4X^2}{C_1}.
\]
It then recovers \(U,V\) from their squares and their signs. The step data and the three endpoint sums recover all six strip roots. [Ordered steps, nondegeneracy and recovery in Lean](../lean/WholeSquareRarityResidualShapes.lean)

There are at most \(4\omega(N)\) finite places in the set of allowed primes. Dirichlet's unit theorem and the Evertse–Schlickewei–Schmidt bound for nondegenerate linear equations in multiplicative groups give an absolute \(A\) and a bound \(A^{1+\omega(N)}\) on the normalized tuples. This bound is uniform in the field and the three actual steps. As \(N\le3B^7\), it is \(O_\epsilon(B^\epsilon)\). An actual rectangle from the six recovered roots gives the same subpower completion cost. Thus a menu of \(M\) labelled step triples gives \(O_\epsilon(M B^\epsilon)\) grids. Steps bounded by \(L\le B\) give \(O_\epsilon(L^3 B^\epsilon)\). With \(L=B^{5/12}\) the exponent is \(5/4+\epsilon\). If the six roots of a strip are at least \(cB\), its gap \(G\le B^{29/12}\) forces every step at most \(B^{5/12}/(3c^2)\) by the cubic gap factorization. This gives another explicit real range in the dyadic remainder. [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://arxiv.org/abs/math/0409604) · [Existing fixed-step effective height bound](WholeSquareParallelNoSpan.md#where-the-preceding-methods-stop)

## Scope after these cuts

The union of the three displayed \(5/4\) ranges has \(O_\epsilon(B^{5/4+\epsilon})\) grids, including after restriction to the previous dyadic remainder. The remaining grids also have every primitive mixed deficit \(>B^{1/4}\), every diagonal sum class \(>B^{5/4}\), and at least one step \(>B^{5/12}\) on each strip. On comparable positive roots the complementary real regions include open wide chambers. The arithmetic occupation of this remaining family and a bound below one on its eventual integer shell counts are open. A finite step menu has an effective box from the existing simultaneous Pell height bound. A positive power saving in the growing menus, or a subpower bound for a fixed sum class, still allows isolated occupied shells at arbitrarily large height. [Wide exact real chamber](../lean/WholeSquareHeronChamber.lean) · [Subunit shell criterion](WholeSquareRarityEulerCohort.md#disjoint-exceptional-strata-and-the-absolute-threshold)

Lean checks the divisor injection for every fixed signed defect, the exact width comparison, the Heron projection and catalogue, and the nondegenerate norm encoding and recovery. The divisor asymptotics, Fermat-fibre multiplicities and \(S\)-unit count are written applications of the cited results. [Lean](../lean/WholeSquareRarityResidualShapes.lean) · [Pinned audit](../evidence/WholeSquareRarityResidualShapes.kernel.log)
