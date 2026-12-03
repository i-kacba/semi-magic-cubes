# Six-gap upper-height test

Let \(Z=g_{22}\) be the largest root of a sorted additive cube grid. Let \(B=g_{12}\) and \(D=g_{21}\) be the middle roots of the two far lines, and let \(W\) be the product of their two ordinary Vandermondes. Write \(S_v,S_h\) for the full cube spans, and \(h_v,h_h\) for the smaller adjacent cube gaps on the two axes.

For each of the six gaps, the ordinary step is smallest on its far line. The mixed root difference of the rectangle comparing that line to either other line proves the claim. At any of the three positions, the ordinary step multiplied by the square of its larger endpoint lies between one third of the cube gap and the cube gap. The other axis follows by transposition.

Four of the six far-line quadratic norms use \(Z\) as their larger endpoint. The remaining two use \(B,D\). Their product gives
\[
  Z^8 W(BD)^2\ \le\ \Delta\ \le\ 729 Z^8 W(BD)^2 .
\]
Thus \(W(BD)^2\le C Z^5\) would give \(Z<(729C)^3\). A linear cap \(W\le CZ\) would in fact give \(Z\le25C\). The central rectangle gives \(Z^2\le25W\). Its two far steps incident to \(Z\) have product at least \(Z/5\). On each line the full span bounds another copy of that step, and the remaining step is a positive integer. [Full-grid Lean statements](../lean/WholeSquareGapUpperProduct.lean)

## Balanced and unbalanced spans

For either axis, if the adjacent cube gaps are \(x,y\), its exact factor is \(xy(x+y)\). It lies between \(\min(x,y)(x+y)^2/2\) and \(\min(x,y)(x+y)^2\), and is at most \((x+y)^3/4\). The exact two-sided comparison is
\[
  \tfrac14 h_v h_h(S_vS_h)^2 \ \le\ \Delta \ \le\ h_vh_h(S_vS_h)^2 .
\]

When both far middle roots are at least \(Z/2\), \(W(BD)^2\) lies between \(WZ^4/16\) and \(WZ^4\), and \(Z^{14}\le400\Delta\). If a far middle root \(B\) is below \(Z/2\), the opposite span satisfies \(8S_h\le Z^3\) and \(7S_h\le S_v\). Hence \(Z^{14}\le400\Delta\) whenever the aspect ratio of the two outer cube spans is less than seven. Its two integral steps also give \(2Z^2<B^3\). Writing \(x\) for the first adjacent cube gap on the far line with middle root \(B\), the mixed estimate is
\[
  4\Delta\ \le\ x Z^6 B^9.
\]
It retains \(x\) and uses the cube of the short opposite span. The unconditional axial lower bound and \(2Z^2<B^3\) give
\[
  307200 Z^{40} < (x Z^6 B^9)^3 .
\]
Bounding this mixed estimator by \(C Z^{13}\) would itself require \(307200Z<C^3\). [Balanced and mixed bounds](../lean/WholeSquareGapUpperProduct.lean)

## Primitive eight-cube obstruction

For every constant \(C\), the existing periodic Pell construction produces a primitive additive table with eight positive integer cube roots, nine distinct positive integer values, common gap gcd \(1\), and \(\Delta>C Z^{13}\). The largest value is the cube of the largest marked root \(Z=y_7\). The proof gives \(Z^{14}\le2^{29}\Delta\) along the family.

If the least marked root \(y_4\) is at most \(Z/2\), one full span is at least \(Z^3/4\), and each individual gap is at least \(Z^2/64\). The wide axis contributes a factor at least \(Z^8/2^{11}\) and the other at least \(Z^6/2^{18}\). If \(Z\le2y_4\), the three integral rectangles in the complete two-column strip give \(y_4^5\le 5H G\) for each vertical gap \(G\), where \(H\) is the smallest horizontal gap. The horizontal product is at least \(H^3\), giving \(y_4^{15}\le125\Delta\).

In the original Pell labels, the sole unmarked value is \(y_4^3+y_6^3-y_0^3\) at \((2,2)\). Requiring this value to be an integer cube is the exact remaining closure condition. Its positive real cube root gives all three gap representations at every gap and preserves the order after sorting the two axes. Whether any member has an integral ninth root remains open here, as does a uniform upper bound for primitive full grids. [Eight-cube Lean certificate](../lean/WholeSquareGapUpperEight.lean)
