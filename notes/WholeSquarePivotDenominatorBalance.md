# Reduced denominators at all nine pivots

Write the additive cube values as \(F_{ij}=a_i+b_j\). Define the signed numerator and the positive raw denominator at each pivot by
\[
 N_{ij}=\prod_{k\ne i}(a_k-a_i)\prod_{l\ne j}(b_l-b_j),\qquad
 D_{ij}=\prod_{k\ne i}F_{kj}\prod_{l\ne j}F_{il}.
\]
Put \(Q_{ij}=N_{ij}/D_{ij}\), \(C_{ij}=\gcd(D_{ij},N_{ij})\), and \(\Delta=\prod_{i<k}(a_k-a_i)\prod_{j<l}(b_l-b_j)\). If \(F_{ij}=u_{ij}^3\) and \(M=\prod u_{ij}\), then
\[
 \prod Q_{ij}=\frac{\Delta^6}{M^{12}},\qquad
 \left(\prod\operatorname{num}Q_{ij}\right)\left(\prod C_{ij}\right)=\Delta^6,\qquad
 \left(\prod\operatorname{den}Q_{ij}\right)\left(\prod C_{ij}\right)=M^{12}.
\]
Each unordered gap occurs in both orientations three times. Each cell belongs to exactly four crosses. The identities also hold with an algebraic ninth root, since \(M^{12}=(\prod F_{ij})^4\). [Lean balance](../lean/WholeSquarePivotDenominatorBalance.lean)

For any prime \(p\), write \(R_{ij}=v_p(D_{ij})\) and \(G_{ij}=v_p(|N_{ij}|)\). For distinct positive values these numbers are finite. The loss is \(\min(R_{ij},G_{ij})\) and the remaining denominator depth is \((R_{ij}-G_{ij})_+\), with the latter identity proved by `depth`. On an integral cube grid, \(R_{ij}\) is three times the sum of the four root depths. Hence
\[
  \sum R_{ij}=12v_p(M),\qquad
  \sum G_{ij}=6v_p(\Delta),\qquad
  v_p\!\left(\prod\operatorname{den}Q_{ij}\right)=\sum(R_{ij}-G_{ij})_+.
\]
These are identities at every prime, including \(2\) and \(3\).

## Chambers and the finite-menu reduction

With increasing rows and columns the sign of \(Q_{ij}\) is \((-1)^{i+j}\) for indices \(0,1,2\), since exactly a middle index has incident gaps of opposite signs. The two remaining rows and columns can be matched in either order. If \(r,s\) are the two opposite-root-product ratios, each with the pivot in the numerator, the rectangle identity gives \(Q_{ij}=(1-r^3)(1-s^3)\). It is nonzero by distinctness. If it were \(1\), then \(r^{-3}+s^{-3}=1\), impossible for nonzero rational \(r,s\) by exponent-three Fermat. The same equation
\[
 Y^2=X^6+(4Q_{ij}-2)X^3+1,\quad X=r/s,\quad Y=2r^3-(X^3+1)
\]
works in every chamber. Its discriminant condition is \(Q_{ij}(Q_{ij}-1)\ne0\). The pair \(r,s\) is recovered from the point. In a rectangle with sorted axes, its opposite-root-product ratio is either the sorted least-corner ratio or its reciprocal. The finite-fibre result for the sorted ratio therefore applies to either orientation and gives a finite menu for the roots of both rectangles up to scale. The rectangles share the pivot and together supply all four normalized arms. Additivity then supplies the other cells. Under smooth-sextic finiteness, an absolute bound on the minimum **height** of \(Q_{ij}\) over nine pivots suffices for finiteness of primitive grids. This uses the same curve and rectangle-fibre input as the least-pivot proof. [Least-pivot argument](WholeSquareCornerComplementProduct.md) · [Rectangle fibres](../lean/WholeSquareScoreSexticLift.lean)

## One root can affect four cancellations

At a place where exactly one cube value, say \(F_{00}\), is a nonunit of depth \(3s\), every gap with one index zero is a unit. The other potentially nonunit gaps are \(b_2-b_1\) and \(a_2-a_1\), with depths \(H,V\). The only raw denominators with positive depth belong to pivots \((0,1),(0,2),(1,0),(2,0)\), and each has depth \(3s\). The first two retain \((3s-H)_+\) each and the last two retain \((3s-V)_+\) each. The other five reduced denominators have depth zero. Thus both the horizontal and vertical cancellation can be charged to the same root.

Both cancellations can be complete in the same primitive local table. For \(p\ge5\), \(p\equiv2\bmod3\), take \(s\ge1\) and
\[
 F_{ij}=p^{3s}+a_i+b_j,\qquad
 a=(0,1,1+p^{3s}),\qquad b=(0,3,3+2p^{3s}).
\]
The eight other cells are units with residues \(1,3,4\). Their cube roots lift in \(\mathbb Z_p\) because cubing permutes \(\mathbb F_p^\times\). The ninth root is \(p^s\). The nine values are positive and distinct, and \(H=V=3s\). The raw denominators at the four pivots have arbitrarily large valuation and all four reduced denominators are units. For a full primitive grid the general shape of the roots of depth at least \(s\) is also constrained: the cells are the disjoint rectangles \(a_i\equiv -b_j\bmod p^{3s}\) obtained by matching residue classes on the two axes. At most six cells qualify, or at most five when both residue triples are nonconstant, by the partitions of three elements into classes. This support restriction still allows the example with one nonunit and full cancellation at four pivots.

The same raw balance also permits a different reduced product. For an inert prime \(p\ge11\), keep the pivot value \(p^{3s}\) and put \(a=(0,1,2)\), \(b=(0,3,3+p^{6s})\). Again there is exactly one nonunit cell, all nine values are positive and distinct, and all nine roots are in \(\mathbb Z_p\). Now \(H=6s\) and \(V=0\). Both tables have \(v_p(M)=s\) and \(v_p(\Delta)=6s\), and the sum of reduced denominator depths in the second table is \(6s\), compared with zero in the first. The position of the gap depth is material even with the actual local cube-root constraints.

## All nine denominators can grow with eight exact integer roots

Use the existing ellipse specialization in the layout
\[
 (A^3,D^3,U^3;\ C^3,B^3,U_2^3;\ S^3,S_2^3,W),\qquad
 W=U^3+S^3-A^3.
\]
The eight quadratic root polynomials give exact additive incidence. For \(n\ge100\) all values are positive and distinct with both axes increasing. Use three parameter residues on this one family.

- If \(n\equiv1\bmod17\), the only nonunit value is \(A^3\), and \(W\equiv5^3\bmod17\).
- If \(n\equiv6\bmod11\), the only nonunit value is \(D^3\), and \(W\equiv4^3\bmod11\).
- If \(n\equiv4\bmod53\), the only nonunit value is \(U^3\), and \(W\equiv26^3\bmod53\).

In each case all six gaps are units. The corresponding root polynomial has a simple zero modulo its prime. The integer lift `n ← n − inv·f(n)` adds one digit of divisibility of \(f(n)\), using a fixed inverse of the derivative modulo \(p\). CRT then gives, for every \(k\ge1\), a single \(n\ge100\) imposing the three \(p^k\) divisibilities and simultaneously \(n\equiv-1\bmod31\). Every pivot sees one of the three upper-row roots in its cross, so its reduced denominator is divisible by one of \(17^{3k},11^{3k},53^{3k}\). Its height is therefore at least \(11^{3k}\), irrespective of its sign or chamber. The ninth value is a local cube at each of these three primes and a noncube modulo \(31\).

The three cube scores within each parity are pairwise distinct modulo each of \(17,11,53\), by the same residue calculation. Their constituent roots exist in \(\mathbb Z_p\) at these places. A unit difference of cube scores forces a unit difference of root scores by the difference-of-cubes factorization. The gcd of the two score-difference products therefore has depth zero at every prime forcing the nine denominators to escape.

The escape also stays away from the real boundaries \(Q=0,1\). Divide the value table by \(n^6\) and use the cubes of the eight leading root coefficients in their respective positions. The last coefficient is \(181596^3+140676^3-26048^3\). Direct comparison of the signed numerators with the positive denominators places the limiting \(Q_{00},Q_{11},Q_{22}\) in \((0,1)\) and the limiting \(Q_{02},Q_{20}\) above \(1\). The other four limits are negative. All three chambers occur along the same family with all nine heights escaping.

One can divide all eight marked roots by their common gcd. Its cube divides the ninth value by additivity, so the resulting table is still integral in value coordinates and has primitive marked roots. Each \(Q_{ij}\) is unchanged by this rescaling. At the three witnessing primes the common gcd is a unit, since the seven other marked roots are units there. The modulus \(31\) obstruction likewise survives division. Thus an upper bound from the nine-parameter product and the exact reduction budget would have to use arithmetic beyond the eight rational roots and ninth local cubeness at the primes supplying the large denominators in this family. Whether the ninth rationality condition forces a bounded-height pivot remains open.

[Ellipse construction](WholeSquareMovingUnits.md#what-the-moving-primes-do-to-the-nine-cell-height) · [Lean escape](../lean/WholeSquarePivotDenominatorEscape.lean)

Lean checks the two product identities with cancellation, the exact primewise denominator depth, additive incidence, positivity and distinctness of the ellipse values, the local cube and score certificates, the quadratic lifting and CRT, and the exclusion of a rational ninth root. The finite-menu argument for all chambers, the two local cancellation profiles, and the limiting real chamber comparisons are given above. The builds used Lean 4.33.1 in the original environment at Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. [Source hashes and axiom audit](../evidence/WholeSquarePivotDenominatorBalance.kernel.log)
