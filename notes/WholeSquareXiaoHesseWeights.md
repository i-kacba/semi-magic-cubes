# The nine physical weights of the Hesse denominator excess

Let \(g\) be a positive sorted primitive full grid and \(Z=g_{22}\). Let \(L\) be the common transversal sum of cube values and \(Q=b/\gcd(b,B)\) the Hesse denominator excess. Write \(U_i,V_j\) for the removed scales of the crossed table. The position labels below are **physical** rows and columns. The prime at crossed position \((i,j)\) is attached to physical cell \((i-j,2i-j)\) with coordinates in \(\mathbb Z/3\mathbb Z\). Define
\[
 q_{rc}=\gcd(Q,U_{c-r}^3,V_{c+r}^3),\qquad
 R_r=\prod_c q_{rc},\qquad C_c=\prod_r q_{rc}.
\]
This \(Q\) is the Hesse excess in `hesseExcess`. The inert cofactor is the separate quantity `afterInert`. [Hesse excess and the full-grid divisibility](WholeSquareXiaoHesseDenominator.md#the-two-opposite-gaps-at-a-common-scale-prime)

## Exact weights and repeated payments

The nine \(q_{rc}\) are pairwise coprime and have product \(Q\). At a prime of \(Q\) there is one removed row scale and one removed column scale with nonzero depth. The depth of \(Q\) is no larger than either cubed scale depth, so the entire prime power is in the corresponding \(q_{rc}\). Put \(v_r\) and \(h_c\) for the gaps between the two remaining physical rows and columns. Then
\[
 R_r\mid v_r,\qquad C_c\mid h_c,\qquad
 q_{rc}^{,2}\prod_{i\ne r,\ j\ne c} q_{ij}\ \,\mid\,g_{rc}^3.
\tag{1}
\]
Indeed each prime power divides both of its opposite gaps, the four cube values in its complementary rectangle, and twice its depth in its intersection cube. Distinct primes paying the same gap or cell multiply. In particular \(Q\le\prod_{r:R_r>1}v_r\) and \(Q\le\prod_{c:C_c>1}h_c\). [Exact weight allocation](../lean/WholeSquareXiaoHesseWeights.lean)

For the row opposite gap \(v_r\), the two other cells in a column \(c\) are both divisible in cube values by \(R_r/q_{rc}\). If two distinct positive integer cubes are divisible by \(d\), then \(d\) divides the cube of their root gcd. Their larger cube is at least \(8d\), and their difference is at least \(7d\). This uses the two distinct positive integer quotients after removing the root gcd. Therefore
\[
          8 R_r\le Z^3 q_{rc},\qquad 7 R_r\le v_r q_{rc}.
\tag{2}
\]
An empty crossing in the row gives \(R_r\le\min(Z^3/8,v_r/7)\). Taking the smallest \(q_{rc}\) in the row also applies to a row with every crossing occupied. For the other axis the same inequality follows by interchanging physical row and column in (1). [Integer cube-pair bound](../lean/WholeSquareXiaoHesseWeights.lean)

The three vertical gaps satisfy \(v_1=v_0+v_2\), and the horizontal gaps satisfy the corresponding equation. With outer spans \(V=v_1\), \(H=h_1\) this gives, for every full grid,
\[
     4Q\le V^3,\qquad 4Q\le H^3,\qquad Q+V+H<3Z^3.
\tag{3}
\]
The first bound uses \(Q=R_0R_1R_2\le v_0v_2(v_0+v_2)\le V^3/4\). The upper bound follows from \(L=g_{00}^3+g_{11}^3+Z^3\), \(V+H=Z^3-g_{00}^3\) and \(g_{11}<Z\). The simultaneous constraints give the unconditional shape-dependent correction \(32Q<(3Z^3-Q)^3\). When just two row groups are occupied and their opposite gaps are both adjacent, \(4Q\le V^2\). If one of the paid gaps is the wide gap and the other is an adjacent gap of size \(h\), then \(Q\le Vh\). For three paid gaps the bound \(Q\le V^2\min(v_0,v_2)\) retains the smaller adjacent gap. The same choices apply on the horizontal axis. [Span inequality](../lean/WholeSquareXiaoHesseWeights.lean)

## Power bounds by the occupied positions

Call a set of positions nonattacking if all of its rows and columns are distinct. If a nonattacking subset has \(k\) entries and product \(T\), the charge in each of its cells includes \(Tq_{rc}\). Multiplying over the subset gives
\[
                             T^{k+1}\le Z^{3k}.
\tag{4}
\]
This also applies to a subset of a larger support. The remaining factors can be bounded by the product of the opposite gaps of their rows, or of their columns. If the remaining positions lie in rows whose opposite gaps have product \(G\), then \(Q^{k+1}\le Z^{3k}G^{k+1}\). This lets the smaller gaps bound the weights outside the chosen subset. A cell whose row and column are both unused carries \(Q\) in its cube by (1). Two such cells with distinct roots give \(8Q\le Z^3\). An occupied cell nonattacking with every other occupied cell satisfies \(Qq_{rc}\le Z^3\). [Subset, unused-pair and isolated-position bounds](../lean/WholeSquareXiaoHesseWeights.lean)

| Number of occupied positions | Layout | Bound |
| --- | --- | --- |
| 1 | Any | \(Q^2\le Z^3\) |
| 2 | Distinct rows and columns | \(Q^3\le Z^6\) |
| 2 | Common row or column | \(8Q\le Z^3\) |
| 3 | Distinct rows and columns | \(Q^4\le Z^9\) |
| 3 | All in one row or column | \(Q\le v_r\) or \(Q\le h_c\), both below \(Z^3\) |
| 3 | Two rows and two columns | \(Q\le Z^3\) |
| 3 | Two rows and three columns, or transposed | \(2Q\le Z^3\) |

The two aligned positions leave two cells in a common unused column or row, whose roots differ by strict order. The two-by-two layout leaves an unused row and column. The two-by-three layout on three occupied positions has a singleton row and three distinct columns, so its singleton is isolated. An empty support has \(Q=1\). This exhausts supports of size at most three. For larger supports, (1)–(4) and the unused or isolated criteria still apply.

## The remaining high-excess case

The two total removed scales \(A=\prod_i U_i\), \(C=\prod_j V_j\) satisfy
\[
  A^3=Q\alpha,\quad C^3=Q\beta,\quad L=Qm,\qquad \alpha\beta\mid m.
\tag{5}
\]
The first two divisibilities come from the prime depth bound by each cubed scale. The last condition follows by cancelling \(Q^2\) in \((AC)^3\mid LQ\). If \(Q>Z^3\), then \(m\le2\). The positive integers \(\alpha,\beta\) have product at most two and their ratio is a cube, so both equal one. This forces \(Q=A^3=C^3\), \(L\in\{Q,2Q\}\), and every \(q_{rc}\) is a cube. Thus the outstanding branch above \(Z^3\) has at least four occupied positions and an exact integral cube constraint on all the weights. [Integer quotient and high-excess branch](../lean/WholeSquareXiaoHesseWeights.lean)

For a dense allocation with comparable \(q_{rc}\) of size \(Q^{1/9}\), the cell charges in (1) have size \(Q^{2/3}\). These charge inequalities alone leave room for \(Q\) of order \(Z^3\). The calculation concerns the inequalities. Realization by full rational cube grids and a uniform power saving for the remaining supports are open.

Lean checks the weight partition, the combined divisibilities, the integer two-cube estimate, the span and subset inequalities, and the large-excess condition. The small-support table uses the indicated finite layout decomposition. [Lean](../lean/WholeSquareXiaoHesseWeights.lean) · [SHA and kernel audit](../evidence/WholeSquareXiaoHesseWeights.kernel.log)
