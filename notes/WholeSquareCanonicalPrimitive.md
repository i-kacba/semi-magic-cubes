# Primitive canonical height and the fibres of transversal products

For a sorted positive additive cube grid with primitive integer roots, write $Z=x_{22}$. In the explicit Segre metric on the canonical model, its multiplicative canonical height satisfies $H_K\ge Z^{3/2}$. For every fixed $c>0$, only finitely many eligible grids satisfy $H_K\le cZ^{3/2}$. The second assertion follows from Faltings and gives no numerical cutoff. In particular every sequence with $Z\to\infty$ has $H_K/Z^{3/2}\to\infty$. Neither result supplies an upper bound on the canonical height of an arbitrary grid.

## The metric and its critical exponent

On the model $Y\to V$ obtained by blowing up the 54 noncanonical points, $K_Y=H+L$. The root coordinates define $H$, and the 18 quadrics formed by pairs of roots in different rows **and** different columns define $L$. Compute $G>0$ as the gcd of these products and $M$ as their maximum divided by $G$. The two primitive projective heights are $Z,M$. Their Segre product has height exactly $H_K=ZM$, since the gcd of all products of two primitive coordinate lists is 1. This fixes the metric used in every explicit constant below. [Canonical model and linear systems](WholeSquareCanonicalRigidity.md)

For a permutation `σ` of the three columns, let $T_σ=\prod_i x_{iσ(i)}$. For any extra cell, at least one of the three transversal cells is in a different row and a different column. Pair that cell with the extra cell, then pair the other two transversal cells. Thus $G^2\mid x_{ij}T_σ$ and $x_{ij}T_σ\le G^2M^2$ for every cell. Primitivity cancels the gcd of the nine $x_{ij}$, including in the case where the extra cell belonged to the transversal. Consequently

$$
 A_σ=T_σ/G^2\in\mathbb Z_{>0},\qquad Z A_σ\le M^2,\qquad Z^3\le H_K^2.
$$

An explicit upper bound $\log H_K\le ε\log Z+C$, with $ε<3/2$, gives the pointwise threshold
$$
 Z\le\exp\!\left(\frac C{3/2-ε}\right).
$$
This applies wherever that upper bound is supplied, even inside another theorem's exceptional set. [Lean height and threshold](../lean/WholeSquareCanonicalPrimitive.lean)

At the endpoint $M^2\le c^2 Z$, all six positive integers $A_σ$ are at most $c^2$. Choose the two rectangles with both indices in `{0,1}` and in `{0,2}`. In either rectangle let its roots in reading order be $a,b,c',d$. Then $r=ad/(bc')$ is $A_{\rm id}/A_{(0,j)}$, where $j=1,2$. The identity
$$
 (bc')^3-(ad)^3=(b^3-a^3)(c'^3-a^3)>0
$$
gives $0<r<1$. With $u=b/a, v=c'/a$, the rectangle equation gives
$$
 v^3\big((ru)^3-1\big)=u^3-1.
$$
For fixed $0<r<1$, this is a connected cubic cover of the $u$-line, defined by $v^3=(u^3-1)/(r^3u^3-1)$. Over the algebraic closure, its three simple zeros and three simple poles are distinct. Their ramification indices are three, and infinity is unramified. Riemann–Hurwitz gives $2g-2=-6+6\cdot2=6$. The affine equation has no extra vertical component or point with vanishing denominator. Faltings gives finitely many rational pairs on each of the finitely many genus-four curves. The two pairs and their common pivot determine the normalized axes. Additivity determines the cube of every remaining entry because rational cube roots are unique. Primitivity recovers the original scale. This proves critical finiteness on the entire eligible locus. [Lean reduction with the curve input explicit](../lean/WholeSquareCanonicalFibres.lean) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) · [Faltings](https://doi.org/10.1007/BF01388432)

There is an effective reconstruction if an effective list or height bound for those curves is available. Suppose the four normalized axial roots, all measured relative to their common pivot $a$, have rational heights at most $B\ge1$. Let $D$ be the lcm of their four reduced denominators. Then $D\mid a$. Multiplying the normalized grid by $D$ makes the pivot and its four axial entries integral. Each other entry is rational with an integral cube by additivity, so it too is integral. Thus $a/D$ divides every original root, forcing $a=D$. For an axial root $e/f$ in lowest terms, $D/f$ divides the product of the other three denominators, whence $De/f\le B^4$. Every cell cube is the sum of two axial cubes minus the positive pivot cube. In particular $Z^3<2B^{12}$. Faltings alone gives neither this input $B$ nor an effective list. [Effective four-axis reconstruction](../lean/WholeSquareCanonicalAxialCutoff.lean)

## One cyclic transversal suffices

Let $T_+=x_{02}x_{10}x_{21}$ and $T_-=x_{01}x_{12}x_{20}$. For any fixed $B$, only finitely many eligible grids satisfy $\min(T_+,T_-)\le B G^2$. Thus along any unbounded sequence $G^2/\min(T_+,T_-)\to0$. This strengthens the consequence $G=o(Z^{3/2})$ and requires no upper estimate for the largest of the six $A_σ$.

For $T_+$, look at the rectangles with row and column pairs $(01,02)$ and $(02,12)$. They meet at the upper-right cell. Their ratios are respectively
$$
 r_1=\frac{x_{00}x_{12}x_{21}}{T_+},\qquad
 r_2=\frac{x_{01}x_{22}x_{10}}{T_+}.
$$
Both numerators and the denominator are transversal products divisible by $G^2$, and each ratio lies strictly between zero and one. If $T_+/G^2\le B$, both ratios have numerator and denominator at most $B$ after reduction. The two genus-four menus therefore give finitely many projective rectangle pairs. Their common pivot determines its whole cross, hence the entire normalized grid. Transposition exchanges the two cycles and preserves the 18-product gcd. [Single-cycle and varying-cycle theorems](../lean/WholeSquareCanonicalCyclic.lean)

The argument extends to any of the five nonidentity permutations. With only one inversion, bounded score makes the ninth-cube section on a fixed product of elliptic curves an $S$-unit for one finite $S$ per corner shape. Faltings for integral points on abelian varieties gives unconditional finiteness on this larger set. [Exact ample section, gcd identities and exceptional cases](WholeSquareCanonicalAbelianIntegral.md)

## The complete transversal fibre

The six projective coordinates $[T_σ]$ determine a one-dimensional fibre. Its smooth projective model through any eligible rational grid has genus 82. The description includes the fibre through special eligible configurations. It only uses distinctness of the six marked points.

Fix one grid $q$ on the fibre. Write $q_{ij}^3=s_i-t_j$ with $s_i=q_{i0}^3>0$ and $t_j=q_{00}^3-q_{0j}^3\le0$. The six points on the affine line are distinct. Equality of projective transversal products with $q$ gives equality of the opposite-corner product ratios on all nine rectangles by dividing two transversal coordinates that share the complementary cell. Consequently the matrix of ratios $x_{ij}/q_{ij}$ on the root torus is a product of row and column factors, up to projective scale.

After cubing, the rectangle ratios are the ordinary cross ratios of two $s$'s and two $t$'s. They determine the six-point configuration up to one Möbius map. Explicitly, match $s_0,s_1,t_0$. Each other $t_j$ is determined by its cross ratio with these three. Then $s_2$ is determined using $s_0,t_0,t_1$. The transformed configuration is defined only up to simultaneous affine change, since differences define projective entries. The Möbius map up to postcomposition with affine maps is therefore specified by the pole $z$, with $z=\infty$ allowed.

Normalize $x_{00}=q_{00}$. The formula for a difference of two Möbius values shows that the entire fibre on this torus is obtained by adjoining to $\mathbb Q(z)$ the four roots
$$
 R_i^3=\frac{z-s_0}{z-s_i},\qquad C_j^3=\frac{z-t_0}{z-t_j},\qquad i,j=1,2.
$$
Set $R_0=C_0=1$ and $x_{ij}=q_{ij}R_i C_j$. Conversely the two normalized axial row factors and the two column factors are recovered from $x$, all the cube differences are scaled Möbius differences, and all six transversal products acquire the same factor. This proves the claimed function-field description in both directions. The choices of phases on the root torus are included.

Over an algebraic closure, the four simple poles at $s_1,s_2,t_1,t_2$ separately certify Kummer independence. The connected cover has degree 81, is unramified away from the six marked points, and has inertia of order 3 at each. At a shared zero only one uniformizer cube root is needed locally, since the residue field is algebraically closed and units admit cube roots after completion. Thus $2g-2=-162+6\cdot27\cdot2=162$. Faltings controls every such fixed fibre. The pole parameter and any boundary points added by smooth completion do not create an eligible exceptional component. The argument gives no bound on which fibres contain eligible rational points.

## A boundary-vanishing symmetric differential

On the distinct-axis chart, a rectangle supplies the pullback of the quadratic differential
$$
 \eta=\frac{r\,(dr)^2}{(1-r^3)^2}
  =\frac{abcd\,[bc\,d(ad)-ad\,d(bc)]^2}
  {[(b^3-a^3)(c^3-a^3)]^2},\qquad r=\frac{ad}{bc}.
$$
Here $a,b,c,d$ denote the four roots. The second expression follows from the determinant identity above. Its Wronskian ignores tangent directions arising from common scaling. Numerator and denominator have the same homogeneous weight. The expression is regular even at overlapping coordinate zeros wherever the two gap factors are invertible. It vanishes when any of its four coordinates is zero there.

For each $k=0,1,2$, take the rectangle deleting row $k$ and column $k$, in the natural order. The symmetric product $\Xi=\eta_0\eta_1\eta_2$ has order six and vanishes at each coordinate divisor on the separated-axis chart. Each diagonal coordinate occurs twice, and every other coordinate once. All three ratios are nonconstant even with the two gap axes held fixed and the base cell value varied, because $1-r^3=(b^3-a^3)(c^3-a^3)/(bc)^3$. Their symmetric product is nonzero at the generic point. At a generic collision of one row pair or one column pair, one ratio reaches a cube root of unity. Its quadratic differential is a unit times the square of a logarithmic differential. It retains a double pole after finite contact. The two remaining ratios vary along the collision divisor (vary the common base value while holding the other gaps fixed), so those two tensors do not cancel the pole generically. Thus this explicit tensor belongs on the open chart. [Tangent-vector identities and incidence counts](../lean/WholeSquareCanonicalBoundaryForms.lean)

There is also a compact 3-pluricanonical section. Under `3K_V=O(9)` the product of the nine root coordinates gives a section. At a blown-up centre six coordinates vanish to order one and three are units. Since $K_Y=3H-\sum E$, the induced section of $3K_Y$ has divisor $D_{\rm strict}+3\sum E$, where $D_{\rm strict}$ is the strict transform of the sum of coordinate sections. Its pullback as a top differential to a lower-dimensional variety is zero. At an isolated rational point even degree-one Kähler differentials pull back to $\Omega_{\mathbb Q/\mathbb Q}=0$. A differential alone supplies no numerical pointwise inequality. The entire-curve jet vanishing theorem concerns holomorphic maps from the complex plane. The complete-intersection cotangent ampleness theorem cited in earlier work requires generic high degrees. Primitivity gives a point of the proper integral model. Integrality on the coordinate complement over a fixed ring additionally requires all primitive coordinates to be units there. [Demailly on jet differentials and entire curves](https://arxiv.org/abs/1801.04765) · [Xie on generic complete intersections](https://arxiv.org/abs/1510.06323) · [Integral model and fixed-support distinction](WholeSquareArrangementCross.md)

## Exceptional subvarieties and what Vojta would give

On the generic smooth point of a geometrically integral subvariety over characteristic zero meeting the eligible locus, $\Xi$ pulls back to zero exactly when one of the three chosen ratios is constant. Indeed its scalar factors there are nonzero and the symmetric algebra of the cotangent space over the function field is a domain. A rational function with zero differential is geometrically constant. For a subvariety over $\mathbb Q$ containing an eligible rational point, a constant ratio has rational value in $(0,1)$.

- **Two constant ratios.** The corresponding rectangles share one pivot and together give its four axial neighbors. Each lies on a fixed genus-four curve as above. Finitely many projective rectangle pairs determine all eligible normalized grids. The same proof handles any finite menus of the ratios. If the pivot is not the first corner in reading order, renormalize each finite rectangle list at the shared pivot. For an effective list use the resulting four normalized heights in $Z^3<2B^{12}$.
- **One constant ratio.** Faltings gives finitely many eligible fixed projective rectangles. Their remaining completions lie on finitely many fixed-corner surfaces. Every irreducible curve on this ratio locus meeting the eligible open has only finitely many eligible rational points. For a genus-zero or genus-one normalization the rectangle map to a genus-four curve must be constant, and the fixed-corner exclusion rules out a nonconstant completion on that open. For a higher-genus normalization apply Faltings, adding the finitely many singular points. If the identity score is bounded on this constant-ratio locus, its ratio to the corresponding transposition score is the fixed positive level. The ample-section argument then gives unconditional finiteness. It also handles a fixed finite prime support for the ninth-cube section. Without that bound, weak Bombieri–Lang for each fixed-corner completion surface would give nondensity there, then the same argument gives finiteness. Qualitative nondensity supplies no height cutoff. [Fixed-corner curve exclusion](fixed_corner_elliptic_curves.md) · [Surface and conditional finiteness](fixed_pair_review.md)
- **All three ratios varying.** The order-six differential restricts nontrivially. Neither that fact nor general type classifies the exceptional subset in an arithmetic height conjecture. Positive-dimensional subvarieties of dimensions 1, 2 or 3 can enter the missing analysis. Coordinate zeros, colliding axes and the blow-up centres contain no eligible points.

For rational points on a smooth resolution of $Y$, Vojta's Conjecture 2.1 with zero boundary, big pullback of $H$, and degree bound one would give $h_{K_{\rm res}}\le\epsilon\log Z+O(1)$ outside a proper closed subset. The discriminant contribution for a rational point over $\mathbb Q$ is zero. The effective discrepancy of the canonical model has Weil height bounded below off its support, so $h_{K_Y}\le h_{K_{\rm res}}+O(1)$ there. With an **explicit** additive constant $C$ in the Segre metric, and $0<ε<3/2$, the subcritical cutoff above applies on that complement. An explicit exceptional list with effective bounds on all eligible points it contains would give the larger of that bound and the subcritical cutoff. If this list consists of two-fixed-ratio loci with a common effective axial height cap $B$, their bound is $Z<2^{1/3}B^4$. Vojta supplies neither such an effective constant nor such a description of its exception. Weak Bombieri–Lang for the fourfold alone supplies only nondensity. An unconditional upper bound on $Z$, or even finiteness of all eligible points, remains open. [Vojta, Conjecture 2.1](https://arxiv.org/html/math/9806171)

## Verification

The Lean modules verify the primitive cancellations, height comparison and explicit subcritical threshold, the genus-four affine equation, injectivity of the two rectangles, critical finiteness with `FibreFinite` as a theorem hypothesis, the varying-cycle reduction under the same hypothesis, effective reconstruction from four bounded fractions, the tangent and Möbius identities, and the genus arithmetic. The canonical-model identification, Kummer geometry, Riemann–Hurwitz and Faltings enter the written proof. The conjectural arguments additionally assume the indicated cases of Vojta or Bombieri–Lang. All 42 printed declarations were checked in the original environment with Lean 4.33.1. The six source hashes match the transcript. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit driver on standard input emitted a documentation warning. [Kernel transcript and source hashes](../evidence/WholeSquareCanonicalPrimitive_kernel.log)
