# Reconstruction from two disjoint groups of four cells

Let \(g=(g_{ij})\) be a positive, pairwise distinct additive \(3\times3\) integer table. Let \(A,B\) be disjoint groups of four cells and \(m\) the omitted cell. The groups need no pencil or plane hypothesis.

## A rectangle determines the relative scale

Among the five rectangles avoiding \(m\), some rectangle contains one or two cells of \(B\). For a direct check, permute the two axes so that \(m=(2,2)\). Each of the eight available cells is contained in at most three of the five rectangles. If each rectangle met \(B\) in at least three cells, the incidence count would be at least \(15\) and at most \(12\). If none meets \(B\) in one or two cells, some rectangle is therefore disjoint from \(B\) and consists of all four cells of \(A\). Every rectangle avoiding \(m\) has another such rectangle sharing exactly two cells with it. For each of the four noncentral rectangles one can use the northwest rectangle. For the northwest rectangle one can use any of the other four. The second rectangle then meets \(B\) in exactly two cells. Lean also verifies the finite incidence certificate over labelled omissions and groups.

Write \(g_e=a u_e\) on \(A\) and \(g_e=b v_e\) on \(B\), where \(u,v\) are positive integral representatives and \(a,b\) are rational scales. Let \(\alpha,\beta\) be the two partial signed sums in the chosen rectangle, with the two diagonals carrying opposite signs. The one or two terms in \(\beta\) cannot cancel. In the case of two opposite signs, the two entries differ by injectivity of \(g\). The rectangle gives \(a\alpha+b\beta=0\) and hence \(b/a=-\alpha/\beta\). This is [recover_scale](../lean/WholeSquareArrangementPacketHeight.lean).

## An integral lift and the bound

Suppose \(u_e\le M\) on \(A\) and \(v_e\le N\) on \(B\). The multiplier \(\beta/a\) gives the integers \(\beta u_e\) on \(A\) and \(-\alpha v_e\) on \(B\), of absolute value at most \(2MN\). The omitted cell is reconstructed as \(g_x+g_y-g_z\) in any rectangle containing it, so the multiplier also gives an integer there. Its reduced denominator divides all nine entries. If \(g\) is primitive the multiplier itself is a nonzero integer. The original eight values are therefore at most \(2MN\), and positivity of \(g_z\) gives \(g_m\le4MN\). This is [primitive_representatives](../lean/WholeSquareArrangementPacketHeight.lean).

For a pivot \(p\in A\) write \(K_A(p)=\prod_{e\in A\setminus\{p\}}H(g_e/g_p)\), with \(H\) the maximum of the absolute reduced numerator and the denominator. The product of the three denominators clears the group. In each resulting integer at most one factor is a numerator and the others are denominators, so every integer is at most \(K_A(p)\). The same applies to \(K_B(q)\). The bound is
\[
H_{\rm val}\le 4K_A(p)K_B(q).
\]
In a primitive root grid the cubed value grid is primitive, since a prime dividing a cube divides its root. With each of the six ratios of height at most \(R\), this gives \(Z^3\le4R^6\). The result is pointwise for all nine cells and specializes to the maximum corner on a sorted grid. [primitive_ratio_product and cube_grid_bound](../lean/WholeSquareArrangementPacketHeight.lean)

## What averaging still needs

For each pair of groups and pivots, put \(S_{A,B,p,q}=\log K_A(p)+\log K_B(q)\) and \(h=\log H_{\rm val}\). Every choice satisfies \(S_{A,B,p,q}\ge h-\log 4\). If there is a uniform effective upper bound \(S_{A,B,p,q}\le(1-\delta)h+C\) for the best choice, with \(\delta>0\), then \(h\le(C+\log4)/\delta\). The same upper bound on an average over any nonempty collection of choices would suffice. For the mean of the six logarithmic ratio heights the corresponding slope is strictly below \(1/6\). More generally, the transfer rules out any grid for which the best choice has \(h-S_{A,B,p,q}>\log4\).

Additivity, positivity, pairwise distinctness and finitely many local cube conditions give no such saving. For positive integral \(t\), consider
\[
g_{ij}(t)=(10+3i+j)t+(i+1)^3,\qquad 0\le i,j\le2.
\]
The table is additive and sorted. Its entries are pairwise distinct, the first two have gcd one, and its maximum is \(18t+27\). Every pair of distinct entries has gcd dividing the nonzero determinant of its two linear forms. The determinants are nonzero since the three rows have disjoint ranges of slope divided by intercept, and that quotient is strictly increasing across each row. Hence every nontrivial raw log ratio height is \(h+O(1)\), with a constant uniform over cell labels. Lean proves the numerical lower bound \(t\le500H(g_e/g_f)\) for every \(e\ne f\). The upper bound \(H(g_e/g_f)\le H_{\rm val}\) follows by reduction. [affine_additive and affine_ratio_lower](../lean/WholeSquareArrangementPacketHeight.lean)

At \(t=0\) the entries are the nonzero cubes \(1,8,27\). For any finite list of primes, sufficiently divisible \(t\) keeps all entries in the open sets of nonzero local cubes at those primes. The example can lie on a plane with two disjoint four-line pencils. In the coordinates \((A,H,V,X,Y)\) of the [moving-pencils construction](WholeSquareArrangementPencils.md#two-fixed-pointed-configurations-with-moving-heights), span the table with \(P=(0,0,0,1,1)\) and \(Q=(1,0,0,0,0)\). At \(P\) the four northwest forms vanish and their restricted lines are distinct because the four table values differ and the four values at \(Q\) are one. At \(Q\) the four arm forms vanish. Their values at \(P\) are one and their table values satisfy \(X<X+V<Y<Y+H\), so those lines are also distinct. For this family all six-term sums equal \(6h+O(1)\), even after minimizing over pivots and admissible groups.

This family certifies the limit of deducing savings from incidence and finitely many local tests. A bound for full grids still requires arithmetic from all nine rational cubes that controls the best calibrated ratios or improves the transfer where those ratios stay large. [Pinned Lean audit](../evidence/WholeSquareArrangementPacketHeight.kernel.log)
