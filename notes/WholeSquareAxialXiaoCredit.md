# Physical line contents in the transversal residue budget

For a sorted positive primitive additive grid write \(d_i=\gcd_j g_{ij}\), \(e_j=\gcd_i g_{ij}\) and \(Z=g_{22}\). Let \(V_i\) and \(H_j\) be the positive cube gaps opposite row \(i\) and column \(j\), respectively. Define \(w_i=\gcd(d_{i+1},d_{i+2})\) and \(w'_j=\gcd(e_{j+1},e_{j+2})\), with indices taken modulo three. Write \(W=\prod_i w_i\prod_j w'_j\). These six contents of pairs of lines are pairwise coprime. A perpendicular shared prime propagates from its two full lines to the whole grid, and two different pairs on one axis cover all three lines. [Strip coprimality](../lean/WholeSquareTwistMenuDescentStripHeight.lean)

## The three gaps and the two axes

Put \(D=\operatorname{lcm}_i d_i\) and \(E=\operatorname{lcm}_j e_j\). Cubing a divisor of a full line gives a divisor of all three cube gaps parallel to that line. A shared content of two lines also divides their perpendicular difference after cubing. Perpendicular contents are coprime, so
\[
  (E w_i)^3\mid V_i,\qquad (D w'_j)^3\mid H_j.
\]
At a prime dividing \(w_i\), the omitted row consists of units by primitivity. Both other vertical gaps are consequently units. If \(v_p(d_{i+1})\ne v_p(d_{i+2})\), a column containing a cell of least depth in the shallower row gives \(v_p(V_i)=3v_p(w_i)\). Equal depths permit cancellation in \(V_i\). Also \(\prod_i d_i=D\prod_i w_i\) and \(\prod_j e_j=E\prod_j w'_j\). Each identity follows by ordering the three depths at a prime and using that their minimum is zero. This uses all three gaps even when several rows or columns share a divisor. The earlier normalization keeps the corresponding raw gap gcd in the lcm of the primitive gap contents. Runge uses the same strip factors to divide the two determinants and the terminal root-difference product. [Exact gap lcm and widths](WholeSquareNormGapLcm.md) · [Runge terminal estimates](WholeSquareRungeTerminal.md)

The same depths give an exact cancellation in the ordinary residual matrix \(u_{ij}=g_{ij}/(d_i e_j)\). If \(G_v=\gcd_i V_i\) and \(G_h=\gcd_j H_j\), then
\[
 \gcd_i(d_i^3 V_i)=G_v(\prod_i w_i)^3,\qquad
 \gcd_j(e_j^3 H_j)=G_h(\prod_j w'_j)^3.
\]
At a prime present in one row there is an omitted unit row whose opposite gap pairs a unit and a nonunit, so both sides have order zero. With two present rows of depths \(m\le n\), the three orders on the left are \(3m,3n,\ge3m\) and \(G_v\) is a unit. At every other prime the gcd is that of the \(V_i\). Transpose for the second identity.

The unsigned complementary cube minors \(\mu_{ij}\) of \(u\) are proportional to \((d_i^3 V_i)(e_j^3 H_j)\) by the additive rectangle identity. Dividing each of the two vectors by its gcd gives primitive integer vectors \(a,b\), with \(\mu_{ij}=\gcd(\mu)\,a_i b_j\). Hence if \(s_i=d_i/(w_{i+1}w_{i+2})\) and \(t_j=e_j/(w'_{j+1}w'_{j+2})\), then \((s_i t_j)^3\mid\mu_{ij}\). Each minor is at most the cube of the product of its four residual roots. Multiplying the nine bounds gives
\[
   \left(\frac{\prod_i d_i\prod_j e_j}{W^2}\right)^3
     \le \left(\prod_{ij} u_{ij}\right)^4.
\]
Thus the ordinary residue product controls the depth carried by only one line. The shared depths are explicitly absent from that primitive cofactor calculation. This is a written consequence of the valuation identities and the ordinary rectangle formula. [Ordinary rectangle minors](WholeSquareCentreMinor.md#nine-complementary-faces)

## A weighted height inequality

Use the crossed matrix of Xiao and write a physical cell in that chart as \(g_{ij}=U_{j-i}\,r_{j-i,j+i}\,V_{j+i}\), with \(P=\prod U\prod V\) and \(B=\prod r\). A prime of a physical row content makes the three cubes in each row congruent modulo that prime. A transversal meets every row, so a prime also dividing its transversal content would force all nine roots to be divisible. The column argument is identical after transposition. Thus every physical content is coprime to \(P\), and \(d_i e_j\mid r_{j-i,j+i}\) since \(d_i,e_j\) are coprime. In particular \((\prod d_i\prod e_j)^3\mid B\). [Xiao normalization](WholeSquareXiaoHeight.md) · [Physical factors in Lean](../lean/WholeSquareAxialXiaoCredit.lean)

Set
\[
 C_r=(d_0d_1)^3(\prod_j e_j)^2,\quad
 C_c=(\prod_i d_i)^2(e_0e_1)^3,\quad C_*=\min(C_r,C_c).
\]
The product of the six residues outside physical row 2 is divisible by \(C_r\), and outside physical column 2 it is divisible by \(C_c\). If \(T\) is the larger of the two residual products through \(Z\), then \(C_*T\le B\). Combining with \(Z^3<36T^3\) gives the checked inequality
\[
                     (Z C_*)^3<36 B^3 .
\]
This bounds \(Z\) on a bounded \(B/C_*\) slice. It also bounds \(C_*\) on a bounded \(B/Z\) slice. Each of \(C_r,C_c\) is divisible by \(W^3\). For a parallel strip, at least one of its two retained lines is outside the deleted line. For a perpendicular strip, four of its cells are outside. The six strip factors are coprime. [Earlier marked estimate](WholeSquareXiaoMarkedBudget.md) · [Weighted height in Lean](../lean/WholeSquareAxialXiaoCredit.lean)

## Removing shared content from the minor charge

The crossed minor complementary to physical \((i,j)\) is the difference of the cubes of the two residual arm products on row \(i\) and column \(j\). Multiplying these products by the common residue at \((i,j)\) and then by \(P\), a zero minor becomes equality of the two full physical line products.

There is at most one zero minor. Two distinct matches force a third by equality of the total products. Both line-product lists are strictly increasing, so three matches agree on the diagonal. Write the additive values as \(a_i+b_j\) and choose \(i\) maximizing \(a_i-b_i\). Every cell on row \(i\) has value at least its transposed cell. At least one of these comparisons is strict since all nine cells are distinct. The corresponding diagonal line products cannot agree.

At any marked cell lying in a strip of content \(w\), each arm product uses at least one residue divisible by \(w\). Its nonzero minor therefore contributes \(w^3\) to \(K\), the product of the absolute nonzero minors. A strip retains six cells and at least five have nonzero minors. Thus \(W^{15}\mid K\). The exact Xiao deficit \(A=P^3/\gcd(P^3,L)\) divides \(K\) and is coprime to \(W\). In fact \(A W^{15}\mid K\). This removes shared physical content from the charge without weakening the divisor of the common transversal sum \(L\). [Minor identity, uniqueness and divisibility in Lean](../lean/WholeSquareAxialXiaoMinors.lean)

## Limits of the comparison

Both weights can be one in primitive local models at any prescribed finite set of places. For example take integer values \(1+M(a_i+b_j)\), with \(a=(0,9,25)\), \(b=(0,1,3)\) and \(M=t^3\), where \(t\) is divisible by \(28!\) and by sufficiently high powers of the tested primes. At those primes all nine values are cubes by Hensel at 1. The table is sorted, positive, distinct and additive, with least value one. There is no three-term arithmetic progression among the nine offsets. The entries in a single row are not an arithmetic progression, the inter-row distances exceed the within-row span, and twice the largest middle-row offset is less than the first offset on the last row. On a physical line or a transversal, any common prime of the three integer values must divide \(M\) or a nonzero offset difference of magnitude at most 28. In either case it divides \(M\) and so cannot divide a value. Consequently all physical and transversal cube contents are exactly one, as are both weights and the deficit. The archimedean product of the nine real roots divided by their largest root is unbounded as \(t\) grows. The value \(1+t^3\) is between consecutive integer cubes, so this control supplies no primitive full integer grid. The known eight-root Runge family gives a separate obstruction on actual integer perimeter roots.

The weighted height criterion and the cancellation of the minor charge apply to every full grid. Bounding \(B/C_*\) on that locus still requires a global constraint from simultaneous rational cubeness. [Runge eight-root family](WholeSquareRungeTerminal.md#eight-cubes-with-all-six-primitive-line-heights-large)

[Weighted height kernel](../evidence/WholeSquareAxialXiaoCredit.kernel.log) · [Minor kernel](../evidence/WholeSquareAxialXiaoMinors.kernel.log)
