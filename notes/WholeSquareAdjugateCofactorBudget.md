# The cofactor matrix excludes the 6.93 profile

Let \(D=\det(g)\), \(K\) be the mixed-difference determinant, and \(\Delta\) be the product of the six cube gaps of a sorted positive primitive grid. Use the covered and uncovered factors \(E=CU\) and the paid determinant numerator \(N=DK/\gcd(\Delta,DK)\). Write \(R=\Delta/(E\gcd(\Delta,DK))\), so \(E/N=\Delta/(DKR)\). [Rectangle cover](WholeSquareRectangleCofactorCover.md) · [Paid determinant](../lean/WholeSquareDeterminantPaid.lean)

## What the nine Desnanot–Jacobi equations measure

Write \(b=\operatorname{adj}(g)^{\mathsf T}\), the matrix of signed ordinary cofactors. The existing \(\operatorname{cof}(b)=Dg\) and the primitive gcd of its nine entries already give the second Smith divisor credit. The new row overlap bound uses two complementary DJ equations at once. For distinct columns \(j,k\) in cofactor row \(i\), let \(\ell\) be the omitted column, and let \(a,c\) be the other two rows. Then
\[
\gcd(b_{ij},b_{ik})\ \mid\ D\,\gcd(g_{a\ell},g_{c\ell}).
\]
The transpose gives the column bound. At a prime avoiding \(D\) and the roots, the marked cofactors form a partial matching. If a prime of \(C\) forces extra depth in \(D\), that depth first consumes the gap allocation. The exact \(E\) and \(N\) are coprime. [Existing double-cofactor identity](../lean/WholeSquareFaceNormCofactor.lean) · [Smith credit](../lean/WholeSquareDeterminantLattices.lean) · [Overlap and coprimality](../lean/WholeSquareAdjugateCofactorBudget.lean)

For each entry \(Dg_{ij}=P_{ij}-Q_{ij}\), with \(P_{ij},Q_{ij}\) the two signed products in its DJ relation, put \(B_{ij}=\gcd(P_{ij},Q_{ij})\) and \(W_{ij}=(P_{ij}-Q_{ij})/B_{ij}\). Thus
\[
\prod_{ij}B_{ij}\prod_{ij}W_{ij}=D^9\prod_{ij}g_{ij}.
\]
In the exact ratio \(CU/N\), the left side substitutes for \(D^9\prod_{ij}g_{ij}\). The six permutation products of \(b\) have a common divisor of \(D^2\). The double-cofactor equations and \(\det b=D^2\) recover \(b=\operatorname{cof}(g)\) whenever \(D\ne0\). [Product, determinant and recovery](../lean/WholeSquareAdjugateCofactorBudget.lean)

On the previous profile a retained prime repeated on just two nontrivial phases marks exactly one entry of \(b\). Its whole depth can occur in \(C\) while every \(B_{ij}\) stays a unit there. The three-distinct phase stays in \(U\). At each double-line prime of root depth \(s\), the cofactor depths in one orientation are \(s,s,2s\) by columns. The DJ product gcd has depth \(2s\) at a unit root and \(3s\) at a nonunit root, exactly the depth of \(Dg_{ij}\). A private ordinary digit and an all-equal nontrivial stripe each mark a single cofactor line. A DJ block containing that line has common depth \(s\), and the other blocks have common depth zero and cancellation of depth \(s\) between units.

Summing over the profile gives \(2.90\) for each \(B_{ij}\) and \(1.10\) for each \(W_{ij}\). Their totals \(26.10+9.90=36\) meet the full product with \(\log_Z D=3\) and nine root exponents \(1\). Cofactor entry content has exponent \(0.84\), and transversal content has exponent \(4.35\). These satisfy the Smith and determinant-square bounds. The allocated determinant depth outside \(\Delta\) can be tested at simple zeros of \(D\) and of \(K\) with all ordinary cofactors units. At the two off-gap seeds the first row can be shifted in cube values, and the respective derivatives in that shift are units. In the written lifting argument, at precision \(p^s\) the adjustment \(p^s h\) changes each root in the first row by \(p^s h/(3g_{0j}^2)\) modulo \(p^{s+1}\). The checked affine dependence of \(D\) and \(K\) on this row then permits arbitrary prescribed finite depth by successive adjustment. These are local compatibility checks. [All-place exponent test and seed derivatives](../lean/WholeSquareAdjugateCofactorBudget.lean)

## The six signed sums give a contradiction

The three signed row sums of \(b\) and the three signed column sums are the affine minors of the two axes, with fixed indexing signs. Their absolute product \(\mathcal A\) is positive and at most \(Z^{12}\). The relevant affine minor on two columns \(a,b\), for example, is the determinant of their two adjacent vertical steps. Each step is at most \(Z\), and the determinant is the positive difference of two nonnegative products. [Signed cofactor sums](../lean/WholeSquareDeterminantLattices.lean) · [Affine minors and bordered identity](../lean/WholeSquareUncreditedGapNorm.lean) · [Height bound](../lean/WholeSquareAdjugateCofactorBudget.lean)

The previous profile must satisfy three further divisibilities on the same six integers.

- For two nonunit columns, write their roots with a common factor \(t=p^s\). Every vertical difference in the other column is divisible by \(t^3\) in the double-line template. The three column-pair affine minors carry depths at least \(2s,4s,4s\). Each row-pair affine minor carries at least \(s\), using the ordinary difference between the two nonunit columns. Hence \(t^{13}\mid\mathcal A\). This uses the depth \(3s\) of the actual unit-column **root steps**, in addition to the depth \(s\) of the ordinary cofactors.
- For a private gap with three ordinary agreements at depth \(s\), each of the three affine minors on the transverse pairs and the one on the colliding pair carries \(s\). Hence \(p^{4s}\mid\mathcal A\).
- A row pair proportional modulo \(p^s\) with equal nontrivial phase fixes one affine minor to depth at least \(s\). Hence \(p^s\mid\mathcal A\).

The divisibilities hold in both orientations. Applying them over the separately allocated prime powers forces the profile to pay
\[
6(13\cdot 7/50+4\cdot 1/20+23/200)=12.81
\]
to \(\mathcal A\). The double lines and ordinary inert digits alone pay \(12.12\). This excludes the profile \(E\) of exponent \(6.93\) even though its DJ product and content pass. [Exact affine divisibilities and exponent arithmetic](../lean/WholeSquareAdjugateCofactorBudget.lean)

## What an unmodeled prime contribution must supply

The obstruction allows unequal weights on all positions. In the separated comparable chamber write \(L,I,A,B,F\) for the **total** logarithmic weights of the double-line scale, private inert ordinary digit, three-distinct phase, repeated nontrivial phase, and all-equal nontrivial phase. The exponent of the gap product, the eighteen-step product, and the nine-minor product is \(18\) for each. The corresponding contributions from these five families are
\[
12L+I+A+B+F,\qquad 18L+3I+A,\qquad 12L+3I+B+3F.
\]
Their determinant and affine product costs are at least \(2L+I+F\) and \(13L+4I+F\), with capacities \(3\) and \(12\). Let \(g_*,s_*,m_*,d_*,a_*\) denote contributions from the remaining primes to the three products and the two costs, in that order. Multiplying the loss in degree by the coefficients that cancel \(L\) and \(F\) gives the necessary bound
\[
11(s_*+m_*-g_*)\ \ge\ 6+9I+8d_*+14a_*.
\]
The five families alone violate it for every placement and allocation of their weights. The missing contribution must make a positive net gain in steps and minors over cube gaps after paying for its determinant and affine factors. The exact ratio \(\Delta/(DKR)\) still requires a size comparison for those remaining contributions on all grids. This argument supplies a whole-grid obstruction for the five-family allocation in the comparable chamber. An unrestricted upper bound for \(CU/N\) remains open. [Aggregate inequality](../lean/WholeSquareAdjugateCofactorBudget.lean)

## Verification

The pinned audit records the Lean version, dependency revisions, source SHA-256 values and the axiom reports. [Kernel transcript](../evidence/WholeSquareAdjugateCofactorBudget.kernel.log)
