# Reciprocal rectangle bounds and the full cofactor

Let \(g\) be a sorted positive primitive integral root grid. Write \(Z=g_{22}\), \(D=\det g\), \(K\) for the adjacent mixed-difference determinant, \(\Delta\) for the six-gap product, and \(N=DK/\gcd(\Delta,DK)\). Let \(E=\mathrm{afterInert}(g,S)\) for eligible \(S\). The paid determinant estimate is \(4Z^4N<E\). [Paid estimate](../lean/WholeSquareDeterminantPaid.lean)

## What the two orientations give

In the rectangle \((a,b;c,d)\), let \(H=b^3-a^3=d^3-c^3\), \(V=c^3-a^3=d^3-b^3\), and \(m=bc-ad>0\). Put \(Q(x,y)=x^2+xy+y^2\). The factor common to all four side norms divides \(\gcd(H,V)\), including the part removed by \(m\). For two independent blocks
\[
G\mid\gcd(Q(a,b),Q(c,d)),\qquad F\mid\gcd(Q(a,c),Q(b,d)),
\]
the norm difference \(Q(b,d)-Q(a,c)\) is a positive multiple of \(F\) and at most \(3d((b-a)+(d-c))\). Each step in the parentheses is at most \(H/G\). Transposing gives a second real bound.
\[
F\le 6d\,H/G,\qquad G\le 6d\,V/F.
\]
These bounds apply even to coprime blocks supported on primes private to the respective gap. They use the full perpendicular gap left after dividing by its block. In §3 of the squares manuscript the corresponding word norms after division are \(25(f/F)^2\) for the same \(f\) and rational lift in both inequalities. Here \(H/G\) and \(V/F\) are different integers. The other presentations place further factors in these integers and in other rectangles. [Four-norm lemma](../lean/WholeSquareEisensteinRectangleBlocks.lean) · [Reciprocal bounds](../lean/WholeSquareRectangleCofactorCover.lean)

## Coverage on the whole grid

For each gap \(L\), let \(u_0,u_1,u_2\) be its three positive ordinary steps and write \(L=u_j q_j\). Define the two medians.
\[
B_L=\operatorname{lcm}_{j<k}\gcd(u_j,u_k),\qquad
P_L=\operatorname{lcm}_{j<k}\gcd(q_j,q_k).
\]
At each prime the two median depths add to \(v_p(L)\), so \(L=B_LP_L\). For any box, the product of the perpendicular pair gcds of ordinary steps divides its minor \(m\). The valuation lemma for four roots with arbitrary content applies to those two pair gcds at once, including at \(3\). Multiplying on both axes accounts for every \(B_L\).
\[
\prod_L B_L\mid A,\qquad A=\prod_{\mathrm{rect}}m.
\]
Thus the six median norm factors and the nine minors account for all of \(\Delta\).

Use the carrier \(T=A\prod_{\mathrm{rect}}\gcd(H,V)\) and set \(C=\gcd(E,T)\), \(U=E/C\). Every four-norm common block divides the corresponding factor of \(T\). The median identity, \(E\mid\Delta\), and cancellation of \(\gcd(E,T)\) give
\[
U\mid\prod_L P_L,\qquad 4Z^4N<CU.
\]
This covers the entire remainder on every grid, including nonunit primes and primes supported on more than one gap. When \(p\) divides a single gap \(L\), is retained by the prime filter, and misses all nine minors, its whole surviving depth \([v_p(L)-v_p(DK)]_+\) enters \(U\). At \(43\) the exact nine-unit lift with ratio phases \((1,\omega,\omega^2)\) has just this property at arbitrary depth. It has a unit in every ordinary minor and in both determinants. The two columns with nontrivial phases place the full depth in their parallel norm gcd. [Whole-grid divisibility and local lift](../lean/WholeSquareRectangleCofactorCover.lean)

## Test of the combined size estimates

In the comparable separated real chamber, each root and ordinary step has exponent \(1\) in \(Z\), each gap exponent \(3\), and every complementary norm \(Q(ad,bc)\) exponent \(4\). The exact identity \(mQ(ad,bc)=HV\) therefore sets the exponent of each minor to \(2\). The earlier profile for the inert secant test supplied only \(5/3\) to each minor in the symmetric allocation and \(15\) to their product in any allocation. Its existing gap support cannot supply the missing three powers in the product. [Exact rectangle identity](../lean/WholeSquareCrossNormHeight.lean) · [Earlier profile](WholeSquareInertSecantCofactor.md)

The following revised allocation meets the exact complementary norm degree on all nine boxes. The two orientations use identical weights, with placements balanced across the respective three choices.

| Contribution | Weight and placement |
|---|---|
| Inert double lines | \(7/50\) per unit-row or unit-column choice as a nonunit root depth |
| Inert single-gap digit | \(1/20\) per gap |
| Split three-distinct phase | \(11/100\) per gap for each position of its unique ordinary step |
| Split nontrivial repeated pair | \(33/40\) per gap split evenly across the three choices of its matching pair |
| Split all-equal nontrivial phase | \(23/200\) per gap, hitting all three minors and the root determinant |

For the double-column lift, the box with two nonunit columns pays twice the nonunit depth to its minor and the other boxes pay it once. After transposition the same counts apply for double rows. The leading root products in the two-column box are unequal because the cubes of the normalized ratios are \(1+1/a_i^3\) for distinct unit \(a_i^3\). In the one-column boxes the leading difference is between distinct scaled roots. The all-equal phase has a unit mixed determinant and root determinant of precisely one gap depth. It therefore supplies minor mass without contributing to \(E\). The local seed for this additional phase and its exact lift are in the Lean module. [Double-line lifts](../lean/WholeSquareInertSecantCofactor.lean) · [Split controls](../lean/WholeSquareRectangleCofactorCover.lean)

Each gap gets depth \(3\) and each ordinary step depth \(1\). Each minor gets depth
\[
8(7/50)+2(1/20)+2(23/200+(33/40)/3)=2.
\]
In each orientation the full parallel norm gcd of any box has exponent \(161/100\). The two gcds together use \(161/50<4\) in the reciprocal inequality, even counting the factors later removed from \(E\). The root and mixed determinants use exponents \(267/100\) and \(198/100\) on this support. The gcd of their product with \(\Delta\) has exponent \(435/100\), since a single inert unit gap pays its depth only once to that gcd. The discarded inert portion has exponent \(672/100\). After allocating the remaining determinant capacity outside the six gaps,
\[
\log_Z E=693/100,\quad
\log_Z C=99/20,\quad
\log_Z U=99/50,\quad
\log_Z N=13/20 .
\]
All nine minors and complementary norms meet their exact degree balances, and \(693/100>4+13/20\). This certificate is for the stated size and valuation constraints. The local lifts and the comparable real chamber are verified separately. The six signed cofactor sums exclude this allocation on a primitive rational grid. They require exponent 12.81 in a nonzero product bounded by the twelfth power of the largest root. [Affine product and overload](WholeSquareAdjugateCofactorBudget.md) [Exponent certificate](../lean/WholeSquareRectangleCofactorCover.lean)

The missing bound is a joint size estimate for the actual retained part of the median norm product and the part already carried by \(T\). A bound \(CU\le B N Z^{4-\epsilon}\) with fixed \(B,\epsilon>0\) would give \(Z^\epsilon<B/4\). In the tested profile the minor-carried part \(C\) alone already exceeds the exponent of \(Z^4N\). An estimate for \(U\) alone that leaves the present envelope for \(C/N\) would therefore fail to give the cutoff.

## Verification

The pinned audit records the Lean version, dependency revisions, source SHA-256 values and the axiom reports. [Kernel transcript](../evidence/WholeSquareRectangleCofactorCover.kernel.log)
