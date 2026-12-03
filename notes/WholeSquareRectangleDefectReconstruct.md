# Reconstruction from a repeated rectangle ratio

Fix four positive integer adjacent cube gaps \(s_0,s_1,s_2,s_3\) of gcd one, the vertical gaps first and the horizontal gaps second. These are normalized by a common scale \(G\). Measure cell offsets down from the largest cube:
\[
 d_{ij}=R_i+C_j,\qquad
 R=(s_0+s_1,s_1,0),\qquad C=(s_2+s_3,s_3,0).
\]
Require the nine offsets to be distinct. The corresponding cube values are \(P-Gd_{ij}\), with \(P\) the largest cube. This is equivalent to having the stated normalized adjacent gaps in an additive grid. The four gap differences recover \(G s_i\) and their gcd recovers \(G\). The normalization and ordering are checked under the explicit `Normalized` hypothesis. [Earlier defect chart](WholeSquareRectangleDefectShape.md) · [Executable Lean module](../lean/WholeSquareRectangleDefectReconstruct.lean)

## Computable candidates and nine cube tests

For a rectangle \(e\), let \(m_e>0\) be the product of its two normalized axial gaps. Let \(u_e,v_e\) be the offsets of its upper-right and lower-left cells. At \(t=P/G\), the defect is
\[
 D_e=1-q_e^3=\frac{m_e}{(t-u_e)(t-v_e)}.
\]
There are nine choices of rectangle and 36 unordered pairs. For each pair \(e,f\), the comparison \(bD_e=aD_f\) gives the polynomial
\[
 b m_e(t-u_f)(t-v_f)-a m_f(t-u_e)(t-v_e)=A t^2-Bt+C.
\]
Two distinct rectangles have different unordered opposite pairs, as the offsets are distinct and the cells in the pair determine the rectangle. For \(a,b>0\) this ensures the polynomial is nonzero. The repeated-ratio locus takes \(a=b=1\); positive defects and injectivity of cubing give the exact equivalence with \(q_e=q_f\). [Nonzero comparison and square discriminant](../lean/WholeSquareRectangleDefectBound.lean) · [Ratio equivalence](../lean/WholeSquareRectangleDefectReconstruct.lean)

The solver uses one integer square root of the discriminant in the quadratic case. It returns \((B\pm\sqrt{B^2-4AC})/(2A)\) when the integer square test passes. In the linear case it returns \(C/B\), and a nonzero constant gives no candidate. The earlier square-discriminant theorem guarantees completeness for a rational root in reduced form. The finite union has cardinality at most 72, including all exact rational roots from all 36 pairs and deduplicating ties. Neither the construction nor the cardinality argument uses a height or digit limit. 

For each candidate \(t\), write \(P=t.\mathrm{num}\), \(G=t.\mathrm{den}\). The code takes the natural cube root of each \(P-Gd_{ij}\) after checking it is positive and compares the cube exactly. The returned array is sorted, positive, distinct and additive. At a primitive integral input, a common prime divisor of \(P\) and \(G\) would divide every cube and hence every root, so \(P/G\) is reduced. Conversely, for a candidate cube table, a prime dividing every root divides \(P\). It is therefore coprime to \(G\) and must divide every offset. It then divides all four gap entries, contrary to their gcd one. This proves primitive normalization and uniqueness. Cube-root injectivity identifies the recovered array with the original on every accepted input. The reconstruction theorem is an if-and-only-if against the existing `candidates` predicate, the four-gap shape and the existence of two equal rectangle ratios. [Cardinality and membership certificates](../lean/WholeSquareRectangleDefectReconstruct.lean)

## Finite menus for general defect comparisons

The weighted construction works unchanged with an explicit finite set \(S\) of pairs of positive weights \((a,b)\). It reconstructs exactly the primitive full grids of the shape for which \(D_e/D_f=a/b\) on an enumerated oriented pair and some \((a,b)\in S\). The bound is \(72|S|\). If the condition is supplied without an orientation, include the reciprocal ratios. A profile containing several prescribed ratios can be handled by using one ratio to make the candidates and testing the others on that finite list. This does not depend on the rank of the supplied profile. [Weighted executable solver and proof](../lean/WholeSquareRectangleDefectReconstruct.lean)

For prescribed multiplicative relations the exact degeneracy can also be described. Let \(n_e\) be integer exponents, and let \(h_c=\sum_e n_e\) over rectangles whose opposite pair contains cell \(c\). On a fixed shape,
\[
 \prod_e D_e(t)^{n_e}
   =\left(\prod_e m_e^{n_e}\right)\prod_c(t-d_c)^{-h_c}.
\]
The right side is constant in \(t\) exactly when every \(h_c=0\), by distinctness of the linear factors. For a prescribed nonzero rational value and some \(h_c\ne0\), clearing these factors gives a nonzero rational polynomial of degree at most
\(\max(\sum_{h_c>0}h_c,\sum_{h_c<0}-h_c)\). Its rational roots are computably finite by the rational root theorem. 

The opposite-pair incidence graph has seven vertices and nine edges. To see the kernel explicitly, order the row and column pairs as \(01,02,12\). The zero endpoint sums at \((0,1),(1,0),(1,1),(2,1),(1,2)\) give
\[
 n_{10}=n_{01}=-n_{00},\quad n_{20}=-n_{02},\quad
 n_{22}=-n_{12},\quad n_{21}=n_{12}.
\]
The zero sums at \((0,2)\) and \((2,0)\) give \(n_{02}=0\) and \(n_{11}=n_{00}-n_{12}\). These two free exponents give a rank-two integer kernel. Each kernel vector has zero sums along both axes, so the mass factors also cancel and the constant is 1. Thus three independent prescribed exponent relations always include a nonconstant one. The executable module covers the degree-at-most-two weighted pair comparisons. The monomial calculation gives a written extension with the stated degree bound.

Global effectivity still needs a covering input. A finite ratio menu only gives a finite list **per normalized shape**, and repeated ratios provide only the menu \(\{1\}\) on their own locus. An explicit uniform bound on the four normalized gaps, together with a menu meeting some pair in every full grid, would suffice by direct finite enumeration. A bound linking the menu and the gaps that yields finitely many admissible shapes would also suffice. Neither bound follows from the per-shape quadratic solver. [Existing normalization and level restrictions](WholeSquareRectangleDefectShape.md)

## Verification

Lean 4.33.1 in the original environment via the shared slot, FormalConjectures rev. `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib rev. `0df444a360eaa60ab8c11dca51a86af692955474`. The nineteen declarations use only `propext`, `Classical.choice` and `Quot.sound`. Source SHA-256 `7b09f015f14c7b1c701ae96bda23095012c89e0fa081f30b1a4b169775aa0c64`. The imported sources `WholeSquareRectangleDefectBound.lean` and `WholeSquareRectangleDefectShape.lean` had SHA-256 values `bcf510efbe9541a32f59aaeabb5fd82faf52a4bf6bba806c5be00805182bf02c` and `23f38f2999c9841881ff73f00995fc31777b7c575216a736eb4153583f318603`, respectively. [Pinned kernel audit](../evidence/WholeSquareRectangleDefectReconstruct.kernel.log)
