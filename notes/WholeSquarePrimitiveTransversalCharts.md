# Exact content of the primitive transversal coordinates

Let $g$ be a sorted primitive grid of positive integer roots with additive cubes. Write $T_σ=\prod_i g_{i,σ(i)}$, let $G$ be the gcd of the opposite-corner products, and let $P$ be the product of the six shared widths. With $c_{ij}=\mathrm{crossGcd}(g,i,j)$, write $C_σ=\prod_i c_{i,σ(i)}$. The width decomposition gives $T_σ=G^2PC_σ$. [Widths](../lean/WholeSquareTransversalWidths.lean)

## The residual gcd

Every row and every column of $c$ has gcd 1. Fix a prime $p$ and put an edge at each cell where $p\nmid c_{ij}$. If there is a perfect matching, one $C_σ$ is a $p$-unit. Otherwise Hall's condition fails on two rows. A single row already has an edge and the three rows together meet all three columns. The two rows therefore meet just one column. The remaining two columns can meet only the third row, and both must do so. This gives a unique complementary $2\times2$ block of nonunits, with all four arms units.

Every transversal meets this block. Any corner in the block can be completed using two unit arms by matching the other row in the block to the omitted column and the omitted row to the other column in the block. The minimum of the six transversal valuations is thus the minimum of the four corner valuations. As each prime occurs in at most one block gcd, those nine gcds are pairwise coprime and their product is $\gcd_σ C_σ$. Lean checks the finite incidence argument directly on Boolean tables. [Matching proof](../lean/WholeSquareResidualMatching.lean) · [Kernel](../evidence/WholeSquareResidualMatching.kernel.log)

## Identification with the nine charts

For the chart omitting row $i$ and column $j$, let $L_{ij}$ be the physical corner gcd, $U_i,V_j$ the two complementary strip contents, and $\Gamma_{ij}$ the side-denominator overlap `overlap g i j` (the $G_{ij}$ of the chart notation). Dividing the physical corner gcd by $U_iV_j$ gives exactly the gcd of the four residual corners. At a prime carried by the row scales, the corresponding column scales are units. If the two corner rows have unequal depths, the lower row has unit residuals throughout. Otherwise a unit and a nonunit in that normalized row would produce a cube gap of exactly three times the lower depth. The additive cube relation makes the same gap divisible to at least three times the higher depth. Equal depths can be stripped from both rows. Transposition handles primes of the column scales.

Consequently $L_{ij}=U_iV_j\Gamma_{ij}$ and
$$
\gcd_{r\ne i,\,s\ne j}c_{rs}=\Gamma_{ij}.
$$
The center cancellation $W_{ij}=\gcd(L_{ij},g_{ij})$ is also $\gcd(\Gamma_{ij},c_{ij})$. The two strips are coprime to the omitted root, and the overlap is coprime to the root contents of the omitted row and column. The product of the physical corner gcds is $G^3\prod_{ij}\Gamma_{ij}$, since each strip occurs three times. [Nine charts](WholeSquareNineCornerCharts.md) · [Identification](../lean/WholeSquareResidualCornerCharts.lean) · [Kernel](../evidence/WholeSquareResidualCornerCharts.kernel.log)

## Effect on the smallest coordinate

Put $L=\prod_{ij}\Gamma_{ij}$. The checked exact formulas are
$$
\gcd_σ T_σ=G^2PL,\qquad K_σ=\frac{T_σ}{\gcd_τ T_τ}=\frac{C_σ}{L}.
$$
The identity still minimizes $K_σ$ by the sorted cube-rectangle comparisons. In particular the minimum is $c_{00}c_{11}c_{22}/L$, strictly below $c_{00}c_{11}c_{22}$ whenever $L>1$.

A transversal through $(i,σ(i))$ selects two complementary corners and the center of that chart. Its cell product contains $\Gamma_{i,σ(i)}^2W_{i,σ(i)}$. One overlap copy enters the common gcd. The three matched chart factors have disjoint prime support, so
$$
\prod_i\Gamma_{i,σ(i)}W_{i,σ(i)}\mid K_σ.
$$
For the identity this gives an explicit cost for the three matched charts. The other six charts have just one corner on the diagonal, so this cost does not bound their overlaps.

For a fixed $B$, the exact condition $C_σ\le BL$ for any nonidentity $σ$ gives finiteness of this slice under the existing genus-four rational-point and abelian integral-point inputs. The center is the ninth cube in that geometric reduction. A bound for the identity alone remains open as a finiteness criterion. It also remains open whether every full grid has $L>1$ or satisfies a bound $C_σ\le BL$ for some nonidentity $σ$ with $B$ uniform. [Exact coordinates and finiteness](../lean/WholeSquarePrimitiveTransversalCharts.lean) · [Kernel](../evidence/WholeSquarePrimitiveTransversalCharts.kernel.log) · [Geometric inputs](WholeSquareProjectiveTransversalFiniteness.md)
