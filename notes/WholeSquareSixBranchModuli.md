# The genus-two moduli of the six physical branch points

Let \(x_{ij}\) be the positive roots in a sorted additive grid and put \(b=x_{00}^3\). Take \(P_i=x_{i0}^3\) and \(Q_j=b-x_{0j}^3\). All six points are distinct, with \(Q_2<Q_1<Q_0=0<P_0<P_1<P_2\). The three differences within each triple give the six axial gaps in absolute value. The nine cross differences are \(P_i-Q_j=x_{ij}^3\). Thus the discriminant of the monic product of the six linear factors is \(\Delta^2(\prod x_{ij})^6\). [Lean discriminant factorization](../lean/WholeSquareSixBranchModuli.lean)

## A chart valid for the whole positive family

Normalize \(P_0,Q_0,P_2\) to \(0,\infty,1\) by
\[
  t\longmapsto \frac{P_2(t-P_0)}{(P_2-P_0)t}.
\]
Write \(U_i=1-b/P_i\) and \(V_j=1-b/(b-Q_j)\). The other three images are \(k=U_1/U_2,\ 1/v=1/(U_2V_1),\ 1/w=1/(U_2V_2)\). These are precisely the existing product shape \((k,v,w)\). The Rosenhain coordinates are ordered \(0<k<1<1/w<1/v\). This chart covers every sorted positive grid, including when a particular formula for absolute Igusa invariants has a zero denominator. Each unmarked geometric class gives at most \(6!\) ordered charts by labeling the branch set. Over characteristic zero a genus-two isomorphism induces a Möbius map of the branch sets by the canonical degree-two map. For principally polarized Jacobians apply Torelli first. Thus a finite set of geometric classes, or a common rational height bound on these Rosenhain coordinates, gives a finite set of product shapes. [Rosenhain formulas and rational height finiteness in Lean](../lean/WholeSquareSixBranchModuli.lean) · [Product shape](WholeSquareProductShape.md)

The four anchored cross-ratios are
\[
 r_{ij}=\frac{(P_0-Q_0)(P_i-Q_j)}{(P_0-Q_j)(P_i-Q_0)}
       =1-U_iV_j,\qquad i,j\in\{1,2\}.
\]
They are \(1-kv,1-kw,1-v,1-w\). On an eight-root grid whose missing cell is \((2,2)\), \(r_{22}\) is a rational cube exactly when the ninth value is a rational cube. The three other factors in its defining ratio already have nonzero rational cube roots. [Anchored cube equivalence in Lean](../lean/WholeSquareSixBranchModuli.lean)

The remaining affine parameter is \(h=1/U_2\). A full lift requires \(1-1/h,1-k/h,1-vh,1-wh\) to be cubes simultaneously in the allowed interval. Their paired quotients imply
\[
 z^3=\frac{(h-1)(1-vh)}{(h-k)(1-wh)}.
\]
There are four distinct simple zeros or poles at \(1,k,1/v,1/w\). Infinity has order zero. The smooth projective curve is geometrically connected and Riemann–Hurwitz gives genus two. Faltings gives finitely many rational \(h\) for each fixed shape. Each such \(h\) determines the grid after scaling its smallest cube to one. Hence finite sextic moduli would give finitely many primitive full grids, and conversely finiteness of the grids gives finite moduli. [Cube equation and finite-fibre implication in Lean](../lean/WholeSquareSixBranchModuli.lean) · [Exact reconstruction](WholeSquareProductShape.md) · [Faltings](https://doi.org/10.1007/BF01388432)

## Four rational cubical ratios still allow unbounded moduli

Fix \(v=7/8\) and \(w=26/27\). Every rational point on
\[
 C\colon 208X^3-189Y^3=19Z^3,\qquad 1/2<x=X/Z<1
\]
gives \(k=(1-x^3)/v\in(0,1)\). Then \(1-kv=x^3\) and \(1-kw=y^3\), while \(1-v=(1/2)^3\) and \(1-w=(1/3)^3\). The fourth anchored cube condition, which contains the ninth value on a full grid, is included.

Here \(C\) has infinitely many rational points in that interval. Its Jacobian is \(E:y^2=x^3-432D^2\) with \(D=208\cdot189\cdot19\). For the identification, write \(u=\alpha x,\ v'=\beta y\) with \(\alpha^3=208^2\cdot189,\ \beta^3=-208\cdot189^2\) and \(\alpha\beta=-208\cdot189\). Then \(u^3+(v')^3=D\) and the Fermat cubic maps birationally to \(E\) by \(X_E=12D/(u+v')\), \(Y_E=36D(u-v')/(u+v')\). The change of cube roots acts by \((u,v')\mapsto(\zeta u,\zeta^{-1}v')\). A nonidentity such action has no fixed points on the Fermat cubic, hence acts by translation and induces the identity on the Jacobian. This descends the Jacobian identification to \(\mathbb Q\).

The good reductions at \(31,37\) have orders \(39,48\). Prime-to-residue-characteristic torsion injects into each reduction. The two counts first eliminate the \(31\)- and \(37\)-primary parts and then leave only possible order three. The division polynomial for \(E\) gives \(X_E=0\) or \(X_E^3=1728D^2\). The first has no real ordinate and the second has no rational solution, by the valuation two at \(13\). Thus the difference of the distinct rational points \((1,1)\) and \((1/2,1/3)\) of \(C\) is nontorsion. The affine real locus is the graph of one continuous real cube root, with one real point at infinity. Its real projective group after choosing an origin is a circle. Multiples of the nontorsion point are dense, so any real open subinterval of \(1/2<x<1\) contains infinitely many rational points. Lean checks the Fermat-to-Weierstrass identity, good-prime counts, order-three exclusion, the four cube readings and the transfer from infinitely many \(x\) to unbounded rational heights of \(k\). The proof of density uses the classical group structure and good-reduction torsion injection. [Lean control](../lean/WholeSquareSixBranchModuliControl.lean) · [Elliptic torsion and reduction](https://doi.org/10.1007/978-0-387-09494-6)

All of these sextics have rational branch data. The four cubical projective readings alone therefore cannot bound their moduli, even on a compact real subinterval away from branch collisions. This family leaves the simultaneous boundary lift at \(h\) as an additional arithmetic condition. The earlier product-shape example gives a specific shape where those boundary conditions fail at every rational \(h\). [Exact no-lift example](WholeSquareProductShape.md#an-ordered-shape-with-no-rational-lift)

## All nine cubes over varying cubic fields

The existing ellipse has eight rational roots and a rational ninth value \(W\). For integer \(n\ge100\) with \(n\equiv-1\bmod31\), \(W>0\) and \(W\) is a noncube in \(\mathbb Q\). Adjoining its real cube root gives a degree-three field and makes all nine cross differences cubes. It preserves the six rational branch points and every cross-ratio. On the first \(2\times2\) rectangle one marked cross-ratio is the cube of the quotient of its two diagonal root products. This rational reading is strictly increasing on the ellipse for \(n\ge100\). To check the sign, cross-multiply the two positive denominators and write the parameters as \(s+100,s+t+100\) with \(s\ge0,\ t>0\). The resulting polynomial has nonnegative coefficients and a positive linear coefficient in \(t\). Hence the marked and unmarked six-point moduli are infinite already with all nine cubes over fields of degree three. [Ellipse identities, moduli variation, and extension in Lean](../lean/WholeSquareSixBranchModuliControl.lean) · [Noncube and distinctness certificate](../lean/WholeSquarePivotDenominatorEscape.lean)

## Minimal models and the real place

For a prime \(p\ne2\), potential good reduction is equivalent to the six branch points having distinct reductions in some projective model. Necessity follows from the relative canonical map of a smooth genus-two model. It is the double cover of a projective line on each fibre and its branch scheme is étale when \(2\) is invertible. Conversely, primitive homogeneous representatives with distinct reductions give a squarefree binary sextic over the residue field. Its double cover has good reduction after allowing the quadratic twist of the leading factor over a finite extension.

The criterion in the rational Rosenhain chart is exact. The three marked points at \(0,1,\infty\) normalize any model with distinct reductions by an integral projective transformation. Thus \(k,1/v,1/w\), their differences from \(0,1\), and their pairwise differences must all be \(p\)-units. Equivalently every four-point cross-ratio and its complement are units. For primitive vectors this follows from the determinant expression for a cross-ratio and the Plücker identity for its complement. Those formulas are projectively invariant and allow a point at infinity. A violation certifies positive discriminant valuation in every integral model at \(p\), even after extension. Common factors in the monic discriminant can disappear on minimization, so its support gives only a sufficient list of places to check. [Projective reduction identities in Lean](../lean/WholeSquareSixBranchModuli.lean)

If the bad primes for either infinite control lay in a fixed finite set \(S\) of rational primes, then the moving rational cross-ratio and its complement would be \(S\)-units after adding \(2\). The \(S\)-unit equation gives only finitely many such values. Hence primes of failure of potential good reduction are unbounded in both controls. For the cubic-field control this conclusion holds after the degree-three extensions, since the rational valuation of a cross-ratio is multiplied by the ramification index. On a full grid the anchored ratios have valuations divisible by three, but distinct reduction needs valuation zero. [S-unit finiteness](RowUnitFiniteness.md)

At the real place six simple real branch points in the monic model give three components. In increasing order the positive intervals of the sextic are the two bounded alternate intervals and the two exterior intervals, with the latter joining through the two points at infinity. On the rational control the moving \(k\) can be kept in any fixed compact subinterval of positive length in \((0,1)\); the five other points are fixed. On the ellipse dividing the six points by \(n^6\) gives a limit of six distinct real points from the leading quadratic coefficients of the eight roots. Both controls thus have unbounded arithmetic moduli within a compact nondegenerate real region.

A uniform bound on the moduli of **full rational lifts** remains open. An argument based on the cubical projective readings needs an additional restriction on rational lifts. The exact lift condition asks for the four boundary cubes at a single rational \(h\). Real separation, change to a minimal sextic model, and the ninth cube condition viewed solely as a projective cube reading leave infinite families. No new full-grid heights are excluded.

Lean 4.33.1 checked both modules in the original environment through the shared slot. The audit records both source SHA-256 hashes, the FormalConjectures and Mathlib pins, and 26 axiom prints, each a subset of `propext`, `Classical.choice` and `Quot.sound`. The geometric reduction criterion, elliptic density, Riemann–Hurwitz, Torelli, Faltings and the S-unit theorem are classical inputs to the written argument. [Pinned audit](../evidence/WholeSquareSixBranchModuli.kernel.log)
