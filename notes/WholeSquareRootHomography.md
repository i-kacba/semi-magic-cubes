# Common homographies of the nine roots

Use the additive layout \(x_{ij}^3=A_i+B_j\), which is equivalent to the original six-line system by a fixed permutation of cells. All nine roots are positive and distinct. A proposed move applies one nondegenerate rational homography \(f(x)=(a x+b)/(c x+d)\) to all roots, then may place the results in any cells. The coefficients may depend on the input. All nine target values are cubes by construction, while the four additive rectangle equations still have to hold.

The earlier Möbius calculations act on the two triples of marks that describe the **cube-value** differences. They preserve ratios or introduce row, column and cube-scale factors. The ordered-gap permutations act on the affine coordinates of the additive value plane. Neither calculation acts by one homography on the nine **roots**. The all-height and canonical-model results use the same root fourfold \(V\) and enter below through the classification of dominant rational self-maps. [Möbius action on marked cube values](WholeSquareCanonicalPrimitive.md#the-complete-transversal-fibre) · [Branch-point automorphisms](WholeSquareTranslationModuli.md) · [Gap permutations](WholeSquareIncrementCorrespondence.md) · [Canonical model](WholeSquareCanonicalRigidity.md)

## Order gives a complete set of proposed placements

Choose the input root \(x_*\) that will occupy the centre of a proposed target placement. Divide the target roots by \(f(x_*)>0\). For \(r=x-x_*\) every admissible homography has the unique form
\[
 f_*(x)=1+w\,\frac{r}{1+vr},\qquad w\ne0,\quad 1+v r_i\ne0.
\]
The case \(v=0\) is affine. The difference of two outputs, at shifts \(r<s\), is \(w(s-r)/((1+vr)(1+vs))\). On each side of a pole the order has one fixed orientation. Every cross-pole pair has the opposite orientation. Hence, after sorting the input roots, the sorted outputs are one cyclic rotation of the input order or of its reverse. This also covers a pole between two sampled roots, with no interpolation through infinity. Positivity at all samples in that case requires the unique zero and the pole to lie in the same gap. The case without a pole between samples gives ordinary order or its reverse. [Normalized difference and the two comparisons in Lean](../lean/WholeSquareRootHomography.lean)

In any positive distinct additive grid the order along a row depends only on the column offsets, and the order along a column depends only on the row offsets. Sort the two axes and write the ranks 1 through 9 into the cells. This gives a standard Young tableau of shape \((3,3,3)\), with strictly increasing ranks along both axes. The hook-length product is \(8640\), so there are \(9!/8640=42\) templates. Transposition exchanges the two cells \((0,1),(1,0)\), whose ranks differ, giving 21 representatives by requiring the smaller rank at \((0,1)\). This yields an exhaustive list of proposed placements, with at most \(18\cdot21\) choices after row and column permutations and transposition. A template only encodes order. The four rectangle tests below decide whether the actual numbers realize its additive structure. Every positive distinct additive target sorts to one of these choices, and every accepted choice denotes an actual target. [Parallel orders in Lean](../lean/WholeSquareRootHomography.lean) · [Axis permutations on the additive space](WholeSquareOuterSlopeDenominators.md)

## Two opposite rectangles give a finite projection

In a chosen placement write \(z_i=r_i/(1+v r_i)\). For an adjacent rectangle \(S\) let \(\Delta_S\) be its alternating sum with signs \(+,-,-,+\). Expanding the cubed outputs and dividing out \(w\ne0\) gives the exact equation
\[
 Q_S(v,w)=w^2\Delta_S z^3+3w\Delta_S z^2+3\Delta_S z=0 .
\]
This holds for all four adjacent rectangles. In particular it holds for the northwest and southeast ones, which meet only at \(x_*\). For either of these \(z_*=0\), so multiplying its \(Q_S\) by
\[
 P_S(v)=\prod_{i\in S\setminus\{*\}} (1+vr_i)^3
\]
gives a polynomial quadratic in \(w\). Its quadratic, linear and constant coefficients have degrees at most \(6,7,8\) in \(v\), respectively. Denote the two coefficient rows by \((a_1,b_1,c_1),(a_2,b_2,c_2)\). The quadratic resultant is
\[
 R(v)=(a_1c_2-c_1a_2)^2-(a_1b_2-b_1a_2)(b_1c_2-c_1b_2).
\]
The expression has degree at most 28 before cancelling two leading coefficients. To see the cancellation, replace \(v\) by \(1/t\), \(w\) by \(u/t\), and multiply each cleared quadratic by \(t^8\). At \(t=0\) both resulting quadratics are nonzero multiples of \(u^2+3u+3\). Indeed \(v z_i\to1\) for the other three cells and their signs sum to \(-1\). Every coefficient minor is thus divisible by \(t\), and the resultant is divisible by \(t^2\). The rescaled resultant is \(t^{28} R(1/t)\), from the degree-two scaling in each polynomial and the factor \(t^{-4}\) for the change of variable. Consequently \(\deg R\le26\).

For every tuple of distinct input roots, \(R\) is nonzero. In the southeast rectangle the numerator of \(\Delta z\) over the three linear denominators has degree at most two and is nonzero since each term has a distinct private pole. Among the three northwest roots outside the southeast rectangle, one has \(v=-1/r_i\) where that numerator does not vanish. At this parameter the northwest cleared quadratic is a nonzero multiple of \(w^2\) and the southeast constant term is nonzero. The resultant specializes to the square of their product. Using such a specialization to prove nonvanishing does not admit poles as candidate solutions. [Rectangle expansion, private-pole obstruction and common-root implication in Lean](../lean/WholeSquareRootHomography.lean)

For each of the at most 26 parameters \(v\), discard all sampled poles. The northwest equation has degree at most two and is nonzero. If both \(\Delta z\) and \(\Delta z^2\) vanished, the two unordered opposite pairs of \(z_i\) would have equal sum and equal product, contradicting distinctness. The affine case \(v=0\) is included in this same calculation. An exact procedure for a supplied grid is to take the rational roots of \(R\), retain the rational common roots \(w\ne0\) of the two diagonal quadratics, enforce positivity, and check the northeast and southwest equations. All conditions are necessary and sufficient. The two off-diagonal equations are the extra constraints after the diagonal elimination. Knowing the ninth input root does not supply these equations for the moved roots.

For a fixed \(v\) and proposed placement, at most one \(w\) gives a positive full grid. Two choices would be related in every output cell by the same affine map
\[
 y\longmapsto (w_2/w_1)y+1-w_2/w_1 .
\]
An affine map \(y\mapsto \alpha y+\beta\) with \(\alpha\beta\ne0\) and positive endpoints cannot preserve even a single ordered cube rectangle in place. In the cube coordinate \(u=y^3\), its cubed output has derivative \(\alpha(\alpha+\beta/u^{1/3})^2\), strictly monotone on the positive interval where its outputs are positive. Applying Rolle to the difference between two translates gives the strict mixed finite difference. Thus \(w_2=w_1\). There are at most \(18\cdot21\cdot26=9828\) positive full normalized outputs per input modulo the permitted axis relabellings. The proof of finiteness over a field does not require positivity: for any fixed assignment, there are at most 52 geometric candidates, including the two possible \(w\)'s for each \(v\). [Strict finite-difference implication and fixed-denominator identity in Lean](../lean/WholeSquareRootHomography.lean)

## Further restrictions when the cells stay in place

For \(\Phi(u)=f(u^{1/3})^3\) and \(x=u^{1/3}\), the derivatives on a positive chart without a pole satisfy
\[
 \Phi'(u)=(ad-bc)\left(\frac{a x+b}{x(cx+d)^2}\right)^2,\qquad
 \Phi''(u)=
 -\frac{2(ad-bc)(a x+b)(2ac x^2+3bc x+bd)}
             {3x^5(cx+d)^5}.
\]
Thus a positive nontrivial translation fails a single rectangle. Inversion \(f(x)=1/x\) also fails a single rectangle. For positive \(u,h,k\), the difference \(1/u+1/(u+h+k)-1/(u+h)-1/(u+k)\) has numerator \(hk(2u+h+k)\) over the product of the four positive denominators. These obstructions apply in the original cells and after any independent permutation of the two axes or transposition. They do not presuppose a fixed coefficient choice. [Reciprocal difference in Lean](../lean/WholeSquareRootHomography.lean)

For a general homography without a sampled-interval pole, the two diagonal rectangles have disjoint open cube spans. If they both hold, Rolle first applied to the transformed cube increment and then to \(\Phi'\) gives a zero of \(\Phi''\) inside each span. Except for a scaling, the quadratic \(2ac x^2+3bc x+bd\) must then have two distinct positive roots within the same branch. This requires \(ac\ne0\). Put \(p=-d/c,\ q=-b/a\); the quadratic becomes a nonzero multiple of \(2x^2-3qx+pq\). For two roots \(x_1<x_2\), their sum and product give \(p,q>0\), and the discriminant gives \(8p<9q\). If \(p<q\), evaluating at \(p\) puts the pole between the roots, which is impossible on that branch. With \(p>q\), evaluating at \(q\) and using \(x_1+x_2=3q/2\) shows \(x_2<q\). Positivity then gives
\[
 0<q<p<9q/8,\qquad x_i<q,\qquad
 f(x)=\lambda\,\frac{q-x}{p-x},\quad\lambda>0.
\]
In particular a homography preserving the increasing order of the roots cannot give a second grid in place. The remaining no-pole case reverses order and obeys this pole-zero restriction. [Two curvature roots in Lean](../lean/WholeSquareRootHomography.lean)

A useful refinement uses a full \(2\times3\) strip lying on one side of the pole. Along the strip \(\Phi(u+H)-\Phi(u)\) takes the same value at three increasing starts. Rolle gives \(s<t\) with \(\Phi'(s)=\Phi'(s+H)\) and \(\Phi'(t)=\Phi'(t+H)\). If the two intervals are disjoint, Rolle for \(\Phi'\) gives two curvature zeros. If they overlap, the four ordered derivative values have the form \(A,B,A,B\). For \(A=B\) use the first and last adjacent intervals. For \(A\ne B\), one of \([s,s+H]\) and \([t,t+H]\) has an interior maximum and the other an interior minimum, with distinct values. The strip again contains two different curvature zeros. In the no-pole case this puts both zeros inside both the middle-row and middle-column cube spans by taking the two adjacent strips in each orientation. The diagonal rectangles put one on each side of the central cube.

If a pole instead splits the sampled roots, the proposed target must still have consistent comparisons of every two columns across all rows. For an ordered column pair the comparison reverses exactly when that pair straddles the pole. Hence the cut must consist of complete rows or complete columns. Indeed, if two column membership vectors differ, every row must cross the cut for that pair, so the two vectors are constant and complementary. The presence of a mixed column thus forces all column membership vectors equal. The side containing two complete strips has a \(2\times3\) comparison after possible transposition. By the previous paragraph its two curvature roots are left of \(q<p\). Therefore only a cut with two complete rows or columns below the pole and the remaining one above it is possible, with \(0<q<p<9q/8\) and the zero and pole in the same gap. The four quadratics cover this case and the reversed no-pole case without a sign assumption on the input-to-output order.

## Global rational rules and height

The finite-candidate calculation over algebraically closed constants applies to either projection on the open of distinct nonzero coordinates. Indeed the inverse homography is another common homography and the inverse permutation is allowed. Hence any rationally selected branch defined on a dense open of \(V\) gives a generically finite rational map to \(V\), and is dominant. This also applies if a formula initially uses a free cone scale: over a generic projective source its projective output is constant on the connected scale parameter because the possible outputs are finite. The rational intrinsic branch then descends to \(V\). The canonical-model classification makes its output a row or column permutation, with possible transposition. Primitive maximum root and the original common sum are unchanged. A finite list of such rational rules and order-based choices has the same obstruction on every piece with nonempty real interior in the positive chamber. This argument leaves pointwise rational solutions of a multivalued or proper correspondence open. [Canonical classification](WholeSquareCanonicalRigidity.md) · [General growth criterion](WholeSquareCorrespondenceGrowth.md)

In fact, on the generic grid, a homography realizing such an action is a scaling. To see this, remove the output scaling and suppose a homography carries the unordered nine roots to themselves in a nontrivial permutation \(\sigma\). Choose a four-element set of cells whose image under \(\sigma\) differs from it. Projectivity identifies its ordered cross-ratio with the cross-ratio of the image. After clearing denominators the resulting homogeneous polynomial has individual exponents at most two, because each cell variable occurs at most once in each cross-ratio numerator or denominator. Such monomials of a fixed total degree are linearly independent on \(V\): after normalizing any one root, they are distinct Kummer monomials in the eight other root ratios over the cube-value field. Those eight cube classes are independent by their private hyperplanes. But the cleared cross-ratio relation is a nonzero polynomial in independent cell variables, since one side genuinely depends on a variable outside the other's four-element set. This excludes every nontrivial \(\sigma\) generically. [Independent Kummer classes](WholeSquareProjectiveUniform.md) · [Cross-ratio identity in Lean](../lean/WholeSquareRootHomography.lean)

For a surviving rational candidate, let \(L\) be the lcm of the denominators of the nine normalized outputs. The centre is 1. Minimality of \(L\) then gives the primitive representative by multiplying by \(L\), so the output height is exactly \(Z'=L\max_i f_*(x_i)\). The placement does not change it. For pure inversion this specializes to \(Z'=\operatorname{lcm}_i(x_i)/\min_i x_i\) on primitive integral input, since the quotients of the lcm by the \(x_i\) have gcd one. This formula alone does not impose either direction on the height comparison.

There is an order-independent necessary condition for descent. Let \(C\) be the maximum reduced numerator-denominator height of any ordered four-root cross-ratio. It is invariant under the homography, a common root scale and permutations. With output height \(Z'\), each raw numerator or denominator is a product of two integer differences of absolute value at most \(Z'-1\). Thus
\[
 Z'\ge1+\lceil\sqrt C\rceil,\qquad
 Z'<Z\ \Longrightarrow\ C\le (Z-2)^2 .
\]
Together with the two off-diagonal equations and the exact height comparison, this specifies the remaining test for every rearrangement. There is no established pointwise descent on the exceptional cards. [Cross-ratio invariance and difference-product bound in Lean](../lean/WholeSquareRootHomography.lean)

## Scope of verification

Lean checks the normalized homography and its order signs, the cubic rectangle, reciprocal and strict finite-difference obstructions, the private-pole and common-resultant implications, the special branch of the curvature polynomial, and the cross-ratio height ingredients. The tableau count, the resultant degree proof, the differentiation, the field argument for generic finiteness and the use of canonical rigidity are written above.

Lean 4.33.1 in the original environment via the shared slot, FormalConjectures rev. `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib rev. `0df444a360eaa60ab8c11dca51a86af692955474`. The fourteen declarations use only `propext`, `Classical.choice` and `Quot.sound`. Source SHA-256 `eacf73e790cb43c3d3cc6e393adaf6b26b9a8f77bc39d8717aa18d8542792d4f`. [Pinned kernel audit](../evidence/WholeSquareRootHomography.kernel.log)
