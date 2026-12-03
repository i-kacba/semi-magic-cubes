# Mixed cube classes on eight rational cubes

Given a finite menu \(T\subset\mathbf Q^\times/\mathbf Q^{\times 3}\), a finite set \(S\) of prescribed rational primes, and an additional finite set \(K\) of primes to avoid, there is a positive, strictly ordered additive table with eight distinct rational cube roots and one missing rational cube root. The missing value is a cube over every \(\mathbf Q_p\) with \(p\in S\). The card omitting the last row and last column has the fixed class \([728\cdot999]\). Every one of the other eight cards has a nonzero digit modulo three at its own distinct witness prime outside \(S\cup K\) and outside the support of \(T\). The menu enlarged by \([728\cdot999]\) hits exactly the fixed card. If the original menu omits that class, it hits none. [Perimeter and finite-menu exclusion in Lean](../lean/WholeSquareMixedCubicPerimeter.lean)

## The two elliptic strips

Use the transpose of the core \(1,9;10,12\). The eight labelled roots and missing value are
\[
 \begin{pmatrix}1&10&Z\\9&12&W\\X&Y&*\end{pmatrix},\qquad
 Y^3=X^3+999,\quad W^3=Z^3+728,\quad N=X^3+Z^3-1 .
\]
The three vertical and horizontal gaps, indexed by omitted position, are respectively
\[
 V=(X^3-729,\ X^3-1,\ 728),\qquad
 H=(Z^3-1000,\ Z^3-1,\ 999).
\]
With \(12<X<20\) and \(22<Z<30\), the labelled roots satisfy \(12<X<Y<Z<W\) and \(W^3<N\). The ninth value is positive and distinct. One common clearing denominator followed by division by the gcd of the eight roots gives a primitive integral perimeter. This scales each gap by a rational cube, each mixed product by a sixth power, and the missing value by a cube. At every place all cube-class and local cubeness statements survive. [Eight-cell geometry](../lean/WholeSquareTwistMenuDescentStripEscape.lean) · [Earlier seed and strip arguments](WholeSquareTwistCoupling.md#earlier-local-comparison)

For each strip there are only finitely many points for which a chosen moving gap has cube support in a proposed finite set. The earlier genus-two reduction uses \(t=X^3\) and, for \(X^3-a^3=cq^3,\ Y^3=X^3+h\), gives \(c^2z^3=t(t+h)(t-a^3)^2\) with \(z=XYq^2\). The branch points \(0,-h,a^3,\infty\) are distinct. At any finite set the actual valuation digits of nonzero rational functions are locally constant. On each positive-rank elliptic strip, taking sufficiently divisible multiples of a nontorsion rational point stays in specified open cosets at those finite places. Their translates are dense on the connected real elliptic curve, so any real open arc remains available. This verifies the recurrence input on the chosen open sets, also after further digits are frozen. [Genus-two reduction and fresh-prime induction](../lean/WholeSquareTwistCouplingEscape.lean) · [Positive rank and real density](single_gap_limits.md#passing-from-rational-pairs-to-integer-pairs)

For the prescribed local places, take \(X\) close to \(1\) at each \(p\in S\), using the rational pair \((1,10)\) on its strip. Use the fixed second pair
\[
 Z_*=\frac{384234031}{14329251},\qquad W_*=\frac{389010439}{14329251}.
\]
The first neighborhoods can be chosen so that \(N(X,Z_*)\) is sufficiently close to the nonzero cube \(Z_*^3\). After fixing \(X\), keep \(Z\) sufficiently close to \(Z_*\) at those places. Nonzero cubes form an open subgroup of \(\mathbf Q_p^\times\), also at \(p=3\). Include in the initial avoidance set the primes through \(3\) and the numerator and denominator primes of the seed roots, the two fixed gaps, \(Z_*,W_*,Z_*^3-1,Z_*^3-1000\). [Second strip seed](../lean/WholeSquareNineRankSample.lean#L82) · [Adelic input used by Lean](../lean/WholeSquareMixedCubicPerimeter.lean)

The fresh-prime induction chooses three distinct witnesses for each moving vertical gap while retaining the prescribed neighborhoods. At any of the six fresh primes, the private-gap lemma gives a positive valuation on the chosen gap and valuation zero on the other moving vertical gap. Thus \(X^3\) reduces to \(1\) or \(9^3\). At these primes choose \(Z\) close to \(Z_*\) too. The three horizontal gaps remain units, and \(N\) reduces to the nonzero cube \(Z_*^3\) or \(W_*^3\). Hensel ensures cubeness of \(N\) at all six places. These neighborhoods verify the written input StripNeighbourhoods. [Private-gap predicate](../lean/WholeSquareTwistCouplingEscape.lean) · [Hensel lift near a unit](../lean/RowPrimePatternControl.lean)

On this second open strip choose one fresh prime for each moving horizontal gap, avoiding the first six and the support of all vertical gaps. One may also exclude the support of \(X,Y\). Then at each such prime \(Z^3\) reduces to \(1\) or \(10^3\), and \(N\) reduces to the unit cube \(X^3\) or \(Y^3\). This gives local cubeness at the two additional witness places as well. Freeze the two new digits and use recurrence once more. With \(X\) fixed, only finitely many \(Z\) give a ninth cube over \(\mathbf Q\), by the genus-two shift reduction. Removing those values leaves infinitely many choices. Thus all eight marked digits coexist with the prescribed local cubeness and failure of rational cubeness. [Fixed-arm completion finiteness and frozen digits](../lean/WholeSquareTwistCouplingEscape.lean)

## Nine labels, eight different witnesses

The three primes for each moving vertical gap mark the three cards in its row. At each of these primes its vertical digit is nonzero and the opposite horizontal gap is a unit. The two fresh horizontal primes mark the remaining two cards in row \(2\). Their vertical gaps are units. This gives an injective prime assignment to all eight nonfixed cards, including cards using the same moving gap. To exclude a finite menu it suffices to add all numerator and denominator primes of its chosen representatives to the avoidance set. Multiplication by a rational cube leaves the detected residue unchanged. The fixed product is \(728\cdot999=727272\) in the chart with least root one. [Formal pairing and exclusion](../lean/WholeSquareMixedCubicPerimeter.lean)

Taking one private prime per moving gap already distinguishes all nine classes on the same perimeter. At such a prime every other axial gap is a unit. The four marked digits record which of the two moving rows and two moving columns occur in a label. They also show that the six axial classes are linearly independent. The four private witnesses eliminate the four moving coefficients, and the classes of \(728=2^3\cdot7\cdot13\) and \(999=3^3\cdot37\) are independent. The mixed classes have rank five, the maximum given their form \(v_i+h_j\). A linear combination with coefficients \(m_{ij}\in\mathbf F_3\) vanishes exactly when its row sums all vanish and its column sums all vanish, by expanding in the six independent axial classes. [Private gap lemma](../lean/WholeSquareTwistCouplingEscape.lean) · [Formal class sums](../lean/WholeSquareMixedCubicPerimeter.lean)

## What the actual ninth cube adds

The nine mixed classes sum to zero. A row sum is \([\prod_j H_j]\), a column sum is \([\prod_i V_i]\), and every transversal sum is the same \([\Delta]\), where \(\Delta=(\prod_i V_i)(\prod_j H_j)\). These statements require only the form \(v_i+h_j\). On the rational perimeter each axis product has a fresh prime with nonzero digit and the other axis product a unit there. Their classes are distinct, and the common transversal sum escapes any preassigned finite support. This family therefore leaves open the case of eight rational roots with a *fixed* class of \(\Delta\). The separate one-place construction keeps that class fixed and realizes nine roots over \(\mathbf Z_p\). Its inputs are integer values and local roots. [Formal class sums](../lean/WholeSquareMixedCubicPerimeter.lean) · [Fixed-class local obstruction](WholeSquareMixedCubicMarks.md#fixed-class-of-the-six-gap-product) · [Conditional product-class finiteness](WholeSquareTwistCoupling.md#two-products-using-all-nine-cells)

There is an exact full-grid cube constraint once the actual differences of matching products are kept. For positive additive values \(f_{ij}\), the two transversals through \((i,j)\) differ by the opposite pairing of its complementary rectangle. Orient their product difference \(E_{ij}\) so it is positive. Then
\[
 E_{ij}=f_{ij}V_iH_j,\qquad
 \prod_{i,j}E_{ij}=\left(\prod_{i,j}f_{ij}\right)\Delta^3.
\]
Thus the product of those nine differences is a rational cube on every full grid. With the eight known rational cubes its class is exactly \([N]\). The equivalence with the ninth cube is exact, with no restriction on the support of \(\Delta\). At the eight known positions the difference has class \([V_iH_j]\). At the missing position it has class \([V_2H_2]+[N]\), in additive class notation. Changing the signs of some differences to the fixed even–odd convention does not affect the classes. This identifies the extra global datum lost when only gap classes are retained. The existing conditional results for full grids supply no uniform support bound on the nine gap labels once this extra class is imposed to vanish. [Signed full-grid edge identity](../lean/WholeSquareTwistMenuDescent.lean) · [Product formula and cube equivalence in Lean](../lean/WholeSquareMixedCubicPerimeter.lean)

The failure of \([N]=0\) can even occur at a prime invisible to **all nine** mixed classes. In the last second-strip selection keep the infinite set of points with the eight witness digits frozen. Set \(a=X^3-1>728\). For any candidate class \(c\), the equations \(Z^3=t\), \(W^3=t+728\) and \(N=t+a=cq^3\) imply
\[
 c^2(ZWq^2)^3=t(t+728)(t+a)^2 .
\]
This has four distinct branch points \(0,-728,-a,\infty\), giving the same genus-two finiteness input. Hence bounding the prime support of \([N]\) would leave only finitely many second-strip points. Choose a nonzero ninth digit at a prime outside the prescribed places, the eight witnesses, and all numerator and denominator primes of \(X,Y,999,V_0,V_1,V_2\). At that prime \(N=Z^3+a\) and \(a\) is a unit. Unequal valuations of \(Z^3\) and \(a\) would make the digit of \(N\) zero. Consequently \(Z\) is a unit and \(v_p(N)>0\). The moving horizontal gaps are \(N-X^3\) and \(N-Y^3\), so they are both units. All six gaps have valuation zero there. This selection preserves the earlier local cubeness and every card witness. [Genus-two support reduction and invisibility at the new prime](../lean/WholeSquareMixedCubicPerimeter.lean)

The construction uses the four-branch finiteness and elliptic recurrence inputs described above. The restriction \([N]=0\) cuts each fixed-first-arm fibre down to a finite set. Controlling the mixed classes uniformly on the union of those fibres as the first arm varies remains open. The escaping perimeters fail \([N]=0\), so they give no counterexample among full rational grids. [Fixed-arm theorem](../lean/WholeSquareMixedCubicPerimeter.lean) · [Uniform band menu question](WholeSquareMixedCubicBand.md)

[Source SHA-256 and pinned kernel output](../evidence/WholeSquareMixedCubicPerimeter.kernel.log)
