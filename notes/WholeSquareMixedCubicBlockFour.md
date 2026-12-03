# A fixed menu on the four cards of a complete block

Let $V_i,H_j$ be the positive physical gaps for the rectangle omitting row $i$ and column $j$. Fix a finite menu in $\mathbb Q^\times/\mathbb Q^{\times3}$. Only finitely many primitive full grids have the four classes of $V_iH_j$ in the menu on some complete $2\times2$ block of omitted indices. All five unselected classes are unrestricted. The argument works with every placement of the block.

The relevant relation is a monomial of elliptic ordinates obtained from the additive cube determinant. The four ratio coordinates have no universal monomial of their own. The earlier five-card argument used a different, odd monomial of ratios. [Five-card ratio argument](WholeSquareMixedCubicBlock.md) · [Anchored determinant](WholeSquareRectangleTorus.md)

## Orient the four ratios at the complementary cell

Use the physical root at the complementary cell as the pivot and divide the grid by it. Label that row and column zero and label the others $1,2$, in either order. For the four selected rectangles take the anchored ratios
$$
 R_{ij}=\frac{g_{00}g_{ij}}{g_{i0}g_{0j}},\qquad i,j\in\{1,2\}.
$$
Each $R_{ij}$ is the corresponding sorted physical ratio $r_{ij}\in(0,1)$ or its inverse. For a representative $d_{ij}>0$, the physical identity supplies
$1-r_{ij}^3=d_{ij}z_{ij}^3$ with $z_{ij}>0$. In the inverted orientation use $y_{ij}=-z_{ij}/r_{ij}$. In the other orientation use $y_{ij}=z_{ij}$. In both cases
$$
 1-R_{ij}^3=d_{ij}y_{ij}^3,\qquad y_{ij}\ne0.
$$
Rational Fermat excludes cubic $d_{ij}$ from the sorted equation, even when the anchored ordinate has negative sign. [All orientations and the Fermat check](../lean/WholeSquareMixedCubicBlockFourRatios.lean)

Set $L_{ij}=1-R_{ij}^3$. The additive cube equation gives
$$
 L_{ij}=a_i b_j,\qquad a_i=1-(g_{00}/g_{i0})^3,\qquad
 b_j=1-(g_{00}/g_{0j})^3 .
$$
Each of the four factors is nonzero, $a_1\ne a_2$, and $b_1\ne b_2$. These inequalities follow from distinct roots along the pivot row and column. Hence any two entries of $L$ sharing a row or column are unequal. The determinant now gives
$$
 \left(\frac{y_{11}y_{22}}{y_{12}y_{21}}\right)^3
   = \frac{d_{12}d_{21}}{d_{11}d_{22}} .
$$
For fixed coefficients the ordinate ratio is fixed whenever there is a rational point. A noncube on the right gives empty rational incidence. Representatives in the same class can be identified by rational scaling of $Y$ on their elliptic curves. That identification changes the ordinate ratio by a fixed scalar and leaves each oriented defect $d_{ij}y_{ij}^3$ unchanged. [Rank-one identity and unequal defects](../lean/WholeSquareMixedCubicBlockFourRatios.lean) · [Ordinate ratio in Lean](../lean/WholeSquareMixedCubicBlockFour.lean)

## The ordinate divisor on a rational coset

Use the product of the four curves $E_d:X^3+dY^3=W^3$, with origin $[1:0:1]$. Take the closure of all rational determinant points with nonzero ordinates. Mordell–Lang gives finitely many translates whose rational points are dense on the relevant components. Choose on each such component a rational point $Q$ with nonzero ordinates, so the translating subgroup is over $\mathbb Q$ and the ordinate monomial is a rational-function identity on it.

The rational isogeny calculation and choice of direction are the same as for the five-card argument. Inequivalent classes have no cross homomorphisms over $\mathbb Q$, and $\operatorname{End}_{\mathbb Q}(E_d)=\mathbb Z$. Pull back the subgroup by a rational isogeny from products of the elliptic factors. In a block of one isogeny type, choose an integer direction avoiding the kernels of every nonzero projection and every nonzero sum and difference between two of them. The projections on the direction through $Q$ are $[m]P+A$ with $m$ integral and $A$ rational. All the nonconstant projections vary, and equality of two coefficients up to sign detects equality up to sign of the global projections. [Rational isogeny and common parameter](WholeSquareMixedCubicBlock.md) · [Mordell–Lang](https://doi.org/10.1016/B978-0-12-197270-7.50012-7)

On $E_d$, let $S_X,S_Y,S_W$ denote the three sections cut by $X=0,Y=0,W=0$, treated as disjoint sets of three simple points. These points lie in $E_d[3]$ by the flex criterion, and $S_X,S_W$ exclude the origin. For noncubic $d$, $E_d(\mathbb Q)[3]=0$. The function $y=Y/W$ has divisor $S_Y-S_W$. Inversion is $[X:Y:W]\mapsto[W:-Y:X]$, so $y(-P)=-Y/X$ has divisor $S_Y-S_X$.

In the monomial, give the two diagonal factors exponent $+1$ and the other two exponent $-1$. Normalize a negative coefficient $m$ by using $|m|$, negating its translation, and using the second divisor type. The exponent is preserved. For equal positive $m$, two distinct rational translations have disjoint torsion supports, since any intersection would make their difference rational $3$-torsion. With equal $m$ and translation, let $a,b$ be the sums of exponents of the two respective types. Their combined divisor on the target is
$$
 (a+b)S_Y-aS_W-bS_X.
$$
If $a\ne0$ the entire $S_W$ contributes; if $b\ne0$ the entire $S_X$ contributes. Neither selected pole set contains the origin. If both sums vanish, the terms of each type cancel in pairs.

Suppose a group with maximal $m$ has one of these full pole sets contributing. Its preimage has $3m^2$ points. A smaller multiplicative coefficient $n<m$ and translation $B$ can cover at most $3\gcd(m,n)^2$ of those points. Indeed set $h=\gcd(m,n)$. At an overlap with images $U,V\in E_d[3]$,
$$
 [n/h]U-[m/h]V=[n/h]A-[m/h]B\in E_d(\mathbb Q)[3]=0.
$$
If $3\mid m/h$, this forces $U=0$, excluded on the selected pole set. Otherwise each $U$ determines at most one $V$. The two preimage equations then have at most $h^2$ simultaneous solutions, since their common kernel is $E_d[h]$. Thus each smaller map covers at most $1/4$ of the maximal pole fibre. There are at most three smaller maps, so they cannot cover that fibre. [Finite counting lemma](../lean/WholeSquareMixedCubicBlockFour.lean)

It follows, by removing balanced maximal groups and continuing, that every nonconstant factor is paired with an identical ordinate of its class and opposite determinant sign. Equal type, equal positive coefficient and equal normalized translation give equal original signed coefficients and translations. The direction was chosen to distinguish the global homomorphisms up to sign, so these pairings are global on the coset. In particular they imply equality of the two oriented defects.

Opposite determinant signs always correspond to two cards sharing a row or a column, where the physical defects are unequal. Thus every projection is constant on the coset. There are only finitely many oriented ratio tuples for each fixed class assignment and placement, and hence finitely many sorted ratios. The existing two-rectangle theorem gives finiteness of the primitive full grids, using the genus-four rectangle and genus-two shift fibres. [Two-rectangle theorem](../lean/WholeSquareTwoRectangleLines.lean)

## Fifth class and the physical lift

Write the two selected vertical gaps as $V_0,V_1$, and the two selected horizontal gaps as $H_0,H_1$. Put $u=V_1/V_0$, $v=H_1/H_0$, using positive sorted gaps. The remaining vertical gap is $\epsilon_0 V_0+\epsilon_1 V_1$, with $(\epsilon_0,\epsilon_1)=(1,1)$ for the outer gap and the appropriate signed difference otherwise. The analogous signs for the horizontal gap are $\eta_0,\eta_1$. The complementary class is exactly
$$
 [V_0H_0]\,[\epsilon_0+\epsilon_1 u]\,[\eta_0+\eta_1 v]
       \quad\text{in }\mathbb Q^\times/\mathbb Q^{\times 3}.
$$
The four classes fix $[u]$ and $[v]$. The ordinate argument shows that the four anchored ratios belong to a finite set. The complementary oriented ratio satisfies
$$
 \frac{g_{11}g_{22}}{g_{12}g_{21}}=\frac{R_{11}R_{22}}{R_{12}R_{21}}.
$$
The sorted complementary ratio $r_*$ is this quantity or its inverse. Thus the complementary class $[1-r_*^3]$ belongs to a finite set by the physical defect identity. [Signed ratio cocycle](../lean/WholeSquareMixedCubicBlockRatios.lean)

For a fixed anchored ratio shape, the rank-one factors still have one free scale $t=a_1$. In normalized roots they are
$$
 a_2=(L_{21}/L_{11})t,\qquad b_1=L_{11}/t,\qquad b_2=L_{12}/t.
$$
The four boundary roots satisfy $g_{i0}^3=(1-a_i)^{-1}$ and $g_{0j}^3=(1-b_j)^{-1}$; the interior roots are $R_{ij}g_{i0}g_{0j}$. Extraction is a finite Kummer cover after the scale is included. The determinant shape itself leaves a one-parameter fibre. The argument above already fixes the ratios before imposing rationality of the lift. The two-rectangle theorem handles the required fully rational grids. [Exact reconstruction and lift conditions](WholeSquareRectangleTorus.md)

## Three classes and the global support bound

The physical mixed products themselves form a rank-one matrix. Thus three prescribed classes at three corners of a block suffice for finiteness. The fourth class belongs to $M\cdot M/M$, obtained by multiplying the two classes adjacent to the missing corner and dividing by the opposite class. The same completion applies after either axis is relabeled. [Cube witness for completion](../lean/WholeSquareMixedCubicBlockFourRatios.lean)

Fix a finite prime set $S$ and mark a card when the valuation of its mixed product is divisible by three at every prime outside $S$. Its class then belongs to a menu of size $3^{|S|}$. Outside a finite set of primitive grids the marked cards contain no three corners of a block. Regard them as edges between the three row vertices and the three column vertices. Three corners form a path of length three. Without such a path, every nontrivial component is a star, since an edge between two vertices of degree at least two would extend to a path of length three. A single star has at most three edges, and with at least two nontrivial components there are at most $6-2=4$ edges. Thus at least five cards have a prime outside $S$ with valuation nonzero modulo three. Equivalently, on any sequence of pairwise distinct primitive grids, the fifth smallest positive cube-free representative of the nine mixed classes tends to infinity.

## Checked implication

Lean checks physical orientation, Fermat exclusion, rank-one factorization, unequal opposite defects, constancy of the ordinate product, the finite counting obstruction, completion of the fourth class, and finiteness for every block placement. The final declaration `finite_four_mixed_classes` has the written Mordell–Lang and divisor argument as the explicit premise `OrdinateCosetPairing`, together with `FibreFinite` and `ShiftFiniteness`. This yields qualitative finiteness for a supplied menu. [Lean reduction](../lean/WholeSquareMixedCubicBlockFour.lean) · [Kernel output](../evidence/WholeSquareMixedCubicBlockFour.kernel.log)
