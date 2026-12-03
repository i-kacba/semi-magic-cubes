# The exact slope budget in all nine charts

Use the chart omitting row \(i\) and column \(j\), with its other two indices on each axis in ascending order. Write \(m_A\) for the gcd of its four corner roots, \(M_A\) for their maximum, and \(B_A=D_A D_A^\top\) for the squared directional budget from the signed estimate. In particular \(M_A^2\le m_A^2B_A\). The signed formulas include the chart with the middle index omitted on either axis. [Signed chart construction](../lean/WholeSquareOuterSlopeSignedGrid.lean) · [Directional estimate](../lean/WholeSquareOuterSlopeSignedBound.lean)

For charts \(A=(i,j)\) and \(B=(k,l)\) with \(i\ne k\) and \(j\ne l\), let \(w\) be their shared corner root and put \(q=w/(m_A m_B)\). The crossing gcd theorem makes \(q\) a positive integer. If either chart contains \(Z\), then \(\max(M_A,M_B)=Z\). Otherwise the two omissions of the largest row and column must occur in different charts. The maxima are then \(g_{12}\) and \(g_{21}\), and the last rectangle gives \(Z^3=g_{12}^3+g_{21}^3-g_{11}^3\le 2\max(M_A,M_B)^3\). Put \(F=1\) or \(2\) in these two cases, respectively. Using \(w\le\min(M_A,M_B)\) gives
\[
  Z^2q^2\le F^2 B_A B_B .
\]
This covers all 18 unordered crossing pairs, with \(F=1\) for the 14 pairs with \(Z\) in at least one chart. A pair omitting the same row or column can have a nontrivial common content. Its lcm divides each shared root, with the content gcd remaining as a factor if the scale product is replaced by this lcm. [All crossing pairs](../lean/WholeSquareOuterSlopeAllCharts.lean)

## Dependence of the slope differences

For a pair of line slopes \(x,y\), with clearing denominator \(H=\operatorname{lcm}(\operatorname{den}x,\operatorname{den}y)\) and numerator difference \(\delta\), one has
\[
 \delta/H=|x-y|,\qquad
 \gcd(\operatorname{den} x,\operatorname{den} y)\delta
   =|x_{\rm num}y_{\rm den}-y_{\rm num}x_{\rm den}|.
\]
For a fixed choice of signed column ordering, the three horizontal slopes are strictly monotone in physical row order. They are decreasing when the middle column is omitted and increasing when an extreme is omitted. Consequently
\[
 \frac{\delta_{0j,h}}{H_{0j}}+\frac{\delta_{2j,h}}{H_{2j}}
   =\frac{\delta_{1j,h}}{H_{1j}}.
\]
The three comparisons obtained by changing the column ordering are linked as well. If the two ordinary increasing-order slopes are \(x,y\), the difference in an extreme-omitting chart is the original absolute difference divided by \((1-x)(1-y)\) or \(xy\), respectively. Thus the product of the three normalized differences for that pair is \(|x-y|^3/[xy(1-x)(1-y)]\). The same identities hold on columns by transposition. Reversing the selected endpoints replaces both slopes by \(1-s\). It preserves each reduced denominator and each absolute slope difference, so the lower-bound test also covers these reversals. [Slope determinant, transport and triangle](../lean/WholeSquareOuterSlopeDeltaTriangle.lean)

The two axes also use the same middle root. For the ordinary middle-row and middle-column slopes put \(U=g_{12}-g_{10}\), \(V=g_{21}-g_{01}\). Strict slope order gives the following affine coupling of the two adjacent comparisons:
\[
 g_{10}+U\left(s_0-\frac{\delta_{21,h}}{H_{21}}\right)
   =g_{01}+V\left(t_0-\frac{\delta_{12,v}}{V_{12}}\right)=g_{11}.
\]
Here \(V_{12}\) is the lcm for the vertical comparison and \(V\) is the actual column span. Both expressions must have cube \(g_{10}^3+g_{01}^3-g_{00}^3\). A common surrogate preserves the affine equality, so that equality by itself gives no restriction on the cubic residual. [Related six-score central conditions](WholeSquareRungeSixScore.md#what-the-central-cube-contributes-to-the-moving-determinants)

## The single missing cubic and the scales

Suppose \(F_{ij}\) are additive integer values, and an integer root array gives \(g_{ij}^3=F_{ij}\) except possibly at one site. Among the nine charts, the perimeter of exactly one chart omits that site as its middle. For every other chart, the three perimeter cubic equations hold if and only if the residual \(g_{ij}^3-F_{ij}\) vanishes. This follows by replacing every cube in those equations by its known additive value, plus the residual at the one site. Any two distinct perimeters together force the exact ninth cube.

The crossing gcd and quotient already hold for the same surrogate arrays with eight primitive marked roots. Indeed, deleting the unknown edge from the union of two crossing corner rectangles preserves connectivity on the row-column graph. The three other edges of a rectangle replace its deleted edge. If a prime divided both contents, the cubes on all known edges of the connected union would vanish modulo that prime. Additivity forces vanishing at all eight known sites, contradicting primitivity. This isolates the ninth requirement in the cubic perimeter equations, while every crossing content quotient is still present in the relaxation. [Exact defect and erasure](../lean/WholeSquareOuterSlopeChartDefect.lean)

## Simultaneous test on the existing six-score controls

Use the compact elliptic family of the six Runge scores, with fixed corners \((1,10;9,12)\), common clearing factor \(L\), and side denominators \(u,v\) with comparable log sizes. Its true missing cube value is a noncube, and for each fixed modulus there is an ordered, positive integer surrogate at the remaining site preserving the stated congruence. Use either the middle-hole family or the exterior-hole family with an exact central cube and a marked maximum. No new family construction is required. The infinitude with comparable logarithmic heights uses the elliptic heights, density and Faltings inputs in the earlier notes. [Existing controls and external hypotheses](WholeSquareRungeSixScore.md#a-simultaneous-eight-cube-control-at-arbitrary-prescribed-finite-precision)

For the middle-hole placement the ordinary slopes on rows 0 and 2 have denominators at least \(v\), and those on columns 0 and 2 have denominators at least \(u\). For example \((l-1)/9\) has denominator at least that of \(l\), since \(l=1+9(l-1)/9\). The same applies to the three other exterior linear formulas. For the exterior-hole placement use the two complete rows 0 and 1 and complete columns 0 and 2. A column slope \(d/(h-1)\) with fixed nonzero integer \(d\) has denominator \(|h_{\rm num}-u|/\gcd(|d|,|h_{\rm num}-u|)\gg u\) on the compact separated interval. Any pair of three lines includes at least one of these two complete lines on that axis. Signed rearrangement preserves the primitive coefficient height, and the compact slope window bounds the factors relating it to the new denominator. Thus every horizontal and vertical clearing denominator in all nine charts is \(\gg\min(u,v)\). [Denominator invariance of the full coefficient height](../lean/WholeSquareOuterSlopeCharts.lean)

The compact intervals keep the three true real slopes strictly separated on each axis. The surrogate perturbation is \(O(1/L)\) in normalized coordinates for a prescribed fixed precision, so these separations persist. The signed transforms preserve a uniform positive separation as well, by the difference formulas above. Let \(M\) be the least of the 18 horizontal and vertical clearing denominators. Then \(S,T\gg M\), \(\delta_s,\delta_t\gg M\) in every chart. The purely algebraic floor \(D\ge13122S^7T^{12}\delta_t^4\) gives a uniform lower bound on all four factors of any pair product \(J=B_A B_B\), even after using their exact differences. In particular \(J\gg M^{92}\). The real family gives \(M\ge Z^{1/2-o(1)}\) since \(Z\asymp L\) and \(L\le uv\). All exact crossing quotients satisfy \(q\le Z\), so
\[
  \min_{A,B}\frac{B_A B_B}{q^2}\ \gg\ Z^{44-o(1)}
\]
over the crossing pairs on the same surrogates. For same-axis pairs this lower estimate also applies when the quotient uses the lcm of the contents and any shared root. It applies to the budget ratio itself, without requiring the perimeter height inequality to hold for a chart through the surrogate. [Algebraic product floor](../lean/WholeSquareOuterSlopeAllCharts.lean)

The same data test the differences alone. The product \(\Delta_{A,B}\) of the four exact numerator differences in the two charts is \(\gg M^4\), so \(\Delta_{A,B}/q^2\gg Z^{-o(1)}\) simultaneously. The coupled triangle identities therefore permit all pair products to lack any fixed negative power of \(Z\) on this family.

On genuine grids an upper estimate of order \(Z^{2-\epsilon}\) for the minimum of the corrected pair budgets would give an absolute height. Such an estimate remains open. The eight-root example tests the need for that condition even when the exact clearing quotients, the coupled slope relations, and any fixed finite cubic congruence are retained.

## Verification

The full-grid crossing inequality, the floor for all pair budgets and the two results for primitive eight-root inputs were checked in the original environment by Lean 4.33.1. The source SHA-256 values are `ea8193754b505f8838649dc4b2084553d34aeeddf3b83f32f84ec29dd6183a90` for the all-chart bounds and `06baab8901b9ea660c01cf99f687d327e60a4c7ee685b72ab35c8090d1c753fb` for the defect and content proofs. The slope determinant, transport and triangle source is `5b61261de6505b38446d0d99c89dd804c1ed8953123e6295680d9aab15482a53`. The `#print axioms` outputs list `propext`, `Classical.choice` and `Quot.sound`. The compact escaping family and its asymptotic height comparison are written deductions using the cited elliptic inputs. [All-chart kernel](../evidence/WholeSquareOuterSlopeAllCharts.kernel.log) · [Slope identities kernel](../evidence/WholeSquareOuterSlopeDeltaTriangle.kernel.log) · [Signed source c705a812](../evidence/WholeSquareOuterSlopeSignedBound.kernel.log)
