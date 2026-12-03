# Three mixed cube classes on a transversal

For a fixed menu of three mixed classes on a transversal, the actual six products give a degree-six cover of the product of the three marked elliptic curves. The product equations leave the three elliptic points algebraically independent. Two cases give unconditional qualitative finiteness of primitive grids. It suffices to bound the cube-class support of the ratio of the two axis products, including the case of equal axis product classes. It also suffices to have a finite menu for the exact normalized cubic difference of the two other products of the chosen parity. In particular their equality gives finiteness. The general nonzero-difference case with varying relative axis support remains open.

## All six placements and the exact six products

Use indices modulo three. The six transversals are \(i\mapsto k+i\) and \(i\mapsto k-i\). Write \(T\) for the product of roots on the selected transversal. Every opposite-parity transversal shares exactly one cell with it, and those three common cells exhaust the selected transversal. Divide the three opposite-parity products by \(T\) to get \(a_0,a_1,a_2>0\). Divide the two remaining products of the selected parity by \(T\) to get \(u,v>0\). The signed edge identity is

\[
1-a_i^3=\pm V_jH_{\sigma(j)}\,(g_{j,\sigma(j)}/T)^3
\]

for the corresponding common cell. Normalizing the representative to \(d_i>0\) gives \(a_i^3+d_i y_i^3=1\), with \(y_i\) signed. Fermat for exponent three excludes a cubic \(d_i\) and gives \(a_i\ne1\). Using the signed ordinate in this way avoids casewise inversion in the product equations. The sorted physical opposite-product ratio on the card is \(a_i\) or \(1/a_i\). [Exact edge identity](WholeSquareTwistMenuDescent.md#how-the-ninth-cube-enters) · [Six permutations and cube-class normalization](../lean/WholeSquareTransversalThreeClasses.lean)

For the identity pivot all three \(a_i\) exceed one. For each of the two cycle pivots one exceeds one. For each adjacent swap two exceed one. For the reversal none exceeds one. These counts follow from the strict layers in the sorted grid: identity, both adjacent swaps, both cycles, reversal. Within a two-product layer a tie is possible. Hence the tie of the two remaining products of the selected parity can occur only for the identity or reversal pivots. The equations and all finiteness implications below apply to the six placements. [Strict layers](../lean/WholeSquareCyclicGrowth.lean#L19)

The equality of parity products and the determinant of the cubed additive matrix give exactly the two equations on the projective product image:

\[
uv=a_0a_1a_2,\qquad u^3+v^3=a_0^3+a_1^3+a_2^3-1.
\]

Thus if \(x=a_0^3,y=a_1^3,z=a_2^3\), the numbers \(U=u^3,V=v^3\) have product \(xyz\) and sum \(x+y+z-1\). In particular

\[
 D=(x+y+z-1)^2-4xyz=(u^3-v^3)^2.
\]

A rational square root of \(D\) is the quadratic test. The two Viète roots must also be cubes, and it suffices to require either root to be a cube, since their product is \((a_0a_1a_2)^3\). This is a genuine lift condition on the three elliptic points. The sixth-degree equation for \(u\) is \(u^6-(x+y+z-1)u^3+xyz=0\), and then \(v=a_0a_1a_2/u\). [Product image](WholeSquareIdentityBoundary.md#the-ordered-region-at-infinity) · [Viète and discriminant in Lean](../lean/WholeSquareTransversalThreeClasses.lean)

The three products of marked mixed classes multiply to \([\Delta]\), since each horizontal and each vertical gap occurs once. The same product class for the other anchors of the selected parity adds no equation. For either such \(U\) the exact identity is

\[
 (U-x)(U-y)(U-z)=U(1-x)(1-y)(1-z).
\]

This follows by comparing the cubic polynomials with roots \((1,U,V)\) and \((x,y,z)\), whose constant and quadratic terms already agree. Their linear-coefficient difference is determined at 1. In particular the other anchors recover the same class \([\Delta]\) even before imposing the individual cube roots of the cells. [Dependent anchor identity](../lean/WholeSquareTransversalThreeClasses.lean)

## Geometry of the product lift and the ninth cell

Fix the coefficients \(d_0,d_1,d_2\). Over the product of the first two diagonal curves, use \(u\) as a parameter. Eliminating \(V\) gives

\[
 z=\frac{U(x+y-1-U)}{xy-U},\qquad 1-z=\frac{(U-x)(U-y)}{xy-U},\qquad U=u^3.
\]

The denominator cannot vanish at an eligible point: \(U=xy\) would force \(xy=x+y-1\) and hence \(x=1\) or \(y=1\). The remaining two equations are the Kummer conditions \(z=a_2^3\) and \(1-z=d_2 y_2^3\). For a supplied eligible rational pair of first ratios, \(x,y\ne0,1\), and \(x+y-1\ne0\) by rational Fermat. In the \(u\)-line the finite branch values satisfy \(u^3\in\{x+y-1,x,y,xy\}\). The only possible collision between the four values is \(x=y\). The two radicands have private zeros, including a double zero when \(x=y\), so the cover is geometrically connected of degree nine. At zero and infinity the orders are multiples of three. At a shared simple pole the inertia index is three. There are twelve branch points when \(x\ne y\) and nine when \(x=y\), giving genera 28 and 19. In particular for each supplied pair of marked ratios the remaining product data are finite by Faltings. [Elimination and branch separation](../lean/WholeSquareTransversalThreeClasses.lean) · [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)

The same calculation over the geometric generic first pair gives an irreducible three-dimensional cover over the three elliptic curves. It is dominant because \(z\) is nonconstant in \(u\). The sixth-degree equation has six generic solutions for \(u\), each with nonzero denominator in the displayed elimination. Thus both the degree and dominance hold for all assignments of the marked classes. Distinct curve classes give nonisogenous factors over \(\mathbb Q\), while equal classes give isomorphic factors by scaling \(Y\). Over the algebraic closure, either assignment gives the same dominance calculation. The rational lift conditions therefore cannot be imposed by applying Mordell–Lang to a proper algebraic relation on the three marked elliptic points. [Rational isogeny calculation](WholeSquareMixedCubicBlock.md#elliptic-data-over-the-rationals)

The affine root lift remains separate from the product lift. For example, relabel the chosen transversal to the diagonal. Order its opposite ratios as \(a_0,a_1,a_2\) according to the omitted row of the complementary swap. With \(u\) the forward cycle, the anchored rectangle ratios are

\[
(R_{11},R_{12},R_{21},R_{22})=(1/a_2,\ u/(a_1a_2),\ v/(a_1a_2),\ 1/a_1).
\]

Thus the six normalized scores recover the four anchored ratios. On the chart of an eligible sorted shape the remaining lift is the existing four-radical fibre, of genus 82. Reindexing before applying this chart does not change the fibre. The cover of the three marked elliptic curves by product data is only an intermediate image of the full grid problem. [Projective product fibre](WholeSquareCanonicalPrimitive.md#the-complete-transversal-fibre) · [Exact four-root lift](WholeSquareFibreArithmetic.md#reconstruction-and-reciprocal-coordinates)

If eight cells are already rational and the exact three anchor ratios of that same array are rational, the ninth root is rational. A missing cell outside the pivot lies on one of the opposite transversals, whose ratio to the fully rational pivot determines its root. A missing cell on the pivot is avoided by two opposite transversals, and either ratio determines the pivot product and hence the root. This is an incidence statement about actual products. Three cube classes on the additive nine-value table do not assert that these ratios are rational on a perimeter with one missing root. [All-position separation in Lean](../lean/WholeSquareTransversalThreeClasses.lean) · [Class of a missing cube](WholeSquareMixedCubicPerimeter.md#what-the-actual-ninth-cube-adds)

## A finite menu of normalized cubic differences

Fix an exact value \(D=L\). The admissible rational elliptic tuples then belong to a closed hypersurface of the threefold product. The divisor argument below proves that its relevant Mordell–Lang cosets are points. This includes \(L=0\) and treats all multiplicities of the three marked classes. A finite list for \(|u^3-v^3|\) is sufficient by the discriminant identity.

On \(E_d:X^3+dY^3=W^3\), use the rational flex \([1:0:1]\) as origin. Normalize equal classes by scaling \(Y\). The zero, pole and one-value divisors for \(r=X/W\) and \(r^3\) are supported on the three flex sets from \(X,Y,W=0\). In particular poles of \(r^3\) have order three, and zeros of \(1-r^3=d(Y/W)^3\) have order three. The two pole types for \(r(P)^3\) and \(r(-P)^3\) are disjoint sets of three nonzero geometric 3-torsion points. Noncubicity of \(d\) gives \(E_d(\mathbb Q)[3]=0\). Different classes are nonisogenous over \(\mathbb Q\) and the rational endomorphism ring of each factor is \(\mathbb Z\). [Supports and twists](WholeSquareMixedCubicBlock.md#elliptic-data-over-the-rationals)

Use Mordell–Lang on the Zariski closure of the admissible rational tuples. A positive-dimensional relevant coset has a rational basepoint in the admissible chart and a variable projection in some isogeny block. Pull it back along a rational isogeny from powers of the simple factors. On that block choose an integral direction avoiding the kernels of nonzero projections and of their nonzero signed differences. All varying projections then have the form \([m]P+A\), where \(A\) is rational. Replacing \(m<0\) by its absolute value changes the translation and the pole type. Other blocks are held at their rational basepoints. [Rational cosets and direction](WholeSquareMixedCubicBlock.md#from-a-rational-coset-to-a-common-elliptic-parameter) · [Mordell–Lang](https://doi.org/10.1016/B978-0-12-197270-7.50012-7)

Take a varying coordinate of maximal \(|m|\). Its pole fibre has \(3m^2\) points. At equal absolute multiplier, different rational translations give disjoint poles, since an overlap would give rational 3-torsion. The two pole types at a common translation are disjoint. A smaller absolute multiplier \(n\) can hit at most \(3\gcd(m,n)^2\) points of the chosen pole fibre. Indeed at an overlap with image points \(P_1,P_2\) and \(h=\gcd(m,n)\), the relation \([n/h]P_1-[m/h]P_2\) is rational 3-torsion and hence zero. If \(3\mid m/h\) this would give \(P_1=0\), which is excluded by the pole set. Otherwise each \(P_1\) determines at most one \(P_2\). A pair of images allows at most \(h^2\) points because the common kernel is \(E_d[h]\). At most two smaller multipliers therefore leave some pole untouched. [Support count in Lean](../lean/WholeSquareTransversalThreeClasses.lean)

If the maximal map occurs only once with that translation and pole type, a pole survives at which exactly one of \(x,y,z\) has a pole of order three. Then the squared sum has pole order six and \(4xyz\) has pole order at most three. A constant discriminant is impossible. Otherwise two coordinates are identical as functions on the direction, say \(x=y\), with \(x\) nonconstant. The discriminant simplifies to

\[
 D=(z-1)\bigl(z-(2x-1)^2\bigr).
\]

At any pole of \(x\) the second factor has pole order six. The order of \(z-1\) is one of \(-3,0,3\), since \(z=a_2^3\) and \(1-z=d_2 y_2^3\). The constant case \(z=1\) is excluded at the rational basepoint. Thus the product has a pole, again impossible. This proof includes the case where the third factor is constant or in a different isogeny block, and the case where all three are in one block. It proves finiteness of the three marked ratio tuples at each exact level. Two of their physical ratios then give primitive finiteness by the existing two-rectangle theorem. [Factorization and finite-level transfer in Lean](../lean/WholeSquareTransversalThreeClasses.lean) · [Two-rectangle theorem](../lean/WholeSquareTwoRectangleLines.lean)

## One remaining class is sufficient

Write \(D_V=\prod_i V_i\), \(D_H=\prod_j H_j\). Assume a fixed finite prime set contains the cube-class support of the three transversal marks and of \(D_V/D_H\). The marks give support for \(D_VD_H\). Outside this set the sum and difference of the two valuation digits vanish, so both axis products have digit zero. Equivalently, a finite menu for either axis product class suffices. This assumption permits unbounded cube factors in all gaps. The same class of \(D_V/D_H\) is obtained, up to inversion, by any one cyclic cross ratio of the differences of the actual six transversal cubes. [Cross-ratio identity](WholeSquareTwistMenuDescent.md#how-the-ninth-cube-enters)

On an axis with adjacent gaps \(A,B\), the fraction \(t=A/(A+B)\) satisfies \(t(1-t)=AB(A+B)/(A+B)^3\). The support partition of `WholeSquareTwistCouplingProducts` gives the same finite support for both \(t\) and \(1-t\). Apply it on both axes. Since one mixed class is already supplied, the class of every other mixed product is obtained by multiplying it by an axial fraction ratio on each side. All nine mixed classes now have finite support, so the complete-band theorem applies. This uses the marks to pass through the equal-product-class case of `WholeSquareTwistCouplingProducts`, whose two-product theorem without this mark uses nonisogeny. Equality \([D_V]=[D_H]\) is sufficient here. If \([\Delta]=1\), that equality would make both products cubes, which is impossible since the support partition and Fermat exclude a cubical axis product. Three equal marked classes are one instance of \([\Delta]=1\). [Support partition and prior nonisogenous case](WholeSquareTwistCoupling.md#two-products-using-all-nine-cells) · [Finite relative support in Lean](../lean/WholeSquareTransversalThreeClasses.lean)

An alternative single class input is a finite menu for any one of the six unmarked mixed classes. It supplies four marks, and the existing completion with \([\Delta]\) applies. That proof proceeds by completion of the marked positions. It does not first require a bound on axis-product support. For the specific axis-product route the missing datum is precisely a common finite list of primes outside the three given supports where one axis product has a nonzero cube digit. The sum condition forces the other axis to have the opposite digit. [The three-mark and fourth-mark completion](../lean/WholeSquareMixedCubicTransversals.lean)

More precisely, at a prime outside the three marked supports, put \(v_i=v_p(V_i)\bmod3\). The three column digits in matched order are \(-v_i\). Two of the row gap valuations are equal, because the two adjacent gaps add to the span and unequal valuations give the minimum for that sum. Thus the digits are all equal or have a unique exceptional index. In the first case every mixed digit and the axis-product digits vanish. In the second the row-product digit is nonzero. Let \(Q_i\) be the fresh primes of that exceptional index. The off-transversal card \((r,\sigma(s))\) for \(r\ne s\) has a nonzero digit exactly on \(Q_r\cup Q_s\), since its digit is \(v_r-v_s\). Consequently a common finite list covering *two* of these three sets for each grid already supplies the fourth mark, even when the remaining set is untreated and the pair can vary. This is the exact support requirement for obtaining a fourth class by this route. [Digit separation in Lean](../lean/WholeSquareTransversalThreeClasses.lean)

At a fresh prime \(p>3\) with \(p\equiv2\bmod3\), the unrestricted local nine-root problem allows those opposite digits for every placement. Choose an omitted row index \(i\) and an omitted column index \(\sigma(i)\). For the two ordered adjacent gaps use \((1,q)\), \((1,q-1)\), or \((q,1)\) according as the chosen omitted index is \(0,1,2\). Take \(q=p\) on the row axis and \(q=p^2\) on the column axis. The chosen corresponding gap has valuation one or two, while each of the four other gaps has valuation zero. All three marked mixed products then have valuations divisible by three. The two axis products have opposite nonzero digits. If a fourth card is specified, choose the collision index different from its row and from the preimage of its column under the matching. Its mixed valuation is then also zero. The partial offsets on each axis are congruent to either 0 or 1. Place base 1 at the least cell. Multiplying the column offsets by an integer congruent to 1 modulo \(p\) larger than the vertical span ensures the nine values are distinct, without changing valuations. Every value is a unit with a cube root in \(\mathbb Q_p\), since cubing is bijective on the residue units and the derivative is nonzero. Every fixed representative prime to \(p\) is also a local cube. This shows why the nine local cube equations and fixed local classes at a fresh inert prime cannot force that prime out of the relative cube support. The construction provides local roots of a rational value table. It supplies no rational lift with globally fixed classes.

The remaining task is unconditional finiteness of the rational lifts when the normalized cubic difference and relative axis support both vary. The degree-six cover and each of its fixed-pair fibres are explicit. The kernel checks the six placements, signed product equations, elimination, branch separation, finite-level transfer and precise support reduction. The geometric inputs for the genus calculation, Mordell–Lang divisor argument and Faltings reductions are the written results above.
