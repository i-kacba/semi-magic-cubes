# Outer face norms and the two cubic slope weights

For an outer face with known corners \(a,b,c\) and variable corner \(z\), put \(N=b^3+c^3-a^3\), \(H=b^3-a^3\), and \(V=c^3-a^3\). The signed norm residual is
\[
 (bc-az)((bc)^2+bcaz+(az)^2)-HV=-a^3(z^3-N).
\]
For \(a\ne0\) these are equivalent equations. [Exact identity](../lean/WholeSquareOuterNormSlope.lean)

On each axis, reduce the two complete ordinary slope pairs by their step gcds. Write these pairs as \((m_0,n_0),(m_1,n_1)\) and set
\[
 P=n_0n_1,\qquad Q=m_0m_1,\qquad R=(n_0-m_0)(n_1-m_1).
\]
If the remaining triple is \((l,m,z)\), its step gcd \(c\) and the fully reduced weight \(\Sigma\) obey
\[
 c\Sigma=A z+B,\qquad A=P-R,\qquad B=-Al+(R-Q)(m-l).
\]
In particular \(A,B\) involve only marked roots. Write \(A',B'\) for the transposed chart. The gcd of the two fully reduced weights divides all three of
\[
 AB'-A'B,\qquad A^3N+B^3,\qquad {A'}^3N+{B'}^3.
\]
These use the known reductions on four lines. For a modulus on which \(A\) is a unit, vanishing of the first two resultants is equivalent to simultaneous solvability of the two affine equations and the corner cube equation in the residue ring. This statement concerns the affine weights before cancelling \(c\) on either axis. The resultants have raw degrees five and nine. A uniform estimate on their common divisor that would bound either median remains open. [Clearing, divisibility and unit-chart equivalence](../lean/WholeSquareOuterNormSlope.lean)

## Eight exact entries with the outer norm enforced

Place the missing cell at the center. The normalized root array is
\[
 \begin{pmatrix}1&l&10\\h&*&k\\9&m&12\end{pmatrix},
 \qquad k^3-h^3=999,\qquad m^3-l^3=728.
\]
The four outer roots already satisfy the exact norm equation. With \(2<h<3\) and \(1<l<2\), the additive values satisfy
\[
 1<l^3<h^3<h^3+l^3-1<729<m^3<1000<k^3<1728.
\]
The two positive strips have infinitely many rational points in these intervals. Indeed the diagonal elliptic curves for \(999\) and \(728\) have the positive rational pairs \((1,10)\) and \((1,9)\), respectively. These give nontorsion points, and the real loci are connected, so the cyclic subgroups are dense. [Positive-pair torsion and density](single_gap_limits.md)

For a fixed rational \(h\) in the indicated interval, a rational center would give \(z^3=l^3+C\) with \(C=h^3-1\in(7,26)\). Take \(t=l^3\) and \(w=lmz^2\). The cubic cover \(w^3=t(t+728)(t+C)^2\) has four distinct branch points \(0,-728,-C,\infty\), each of index three. Its smooth model has genus two by Riemann–Hurwitz. Faltings gives finitely many \(t\) and hence finitely many positive strip pairs \((l,m)\) with rational center. These density and finiteness statements are the explicit external inputs to the Lean theorem. [Faltings](https://doi.org/10.1007/BF01388432) · [Lean selection and primitive clearing](../lean/WholeSquareOuterNormEight.lean)

Each of the four slopes \((h-1)/8,(k-10)/2,(l-1)/9,(m-9)/3\) is injective on its own strip. For any fixed denominator bound, choose a pair on each strip avoiding both finite sets of small slopes, then avoid the finite lift set on the second strip. Primitive clearing preserves the four slopes and the noncube center. Any real completion preserves the signed polynomial determinant identities. The arithmetic bound with three integral step gcds per axis requires an integral center, as does the assertion that the signed root determinant is integral. Two of the three ordinary slopes are already large on each axis before this last condition is imposed. [Lean eight-entry criterion](../lean/WholeSquareOuterNormEight.lean) · [Full-grid integral determinant budget](../lean/WholeSquareCubicSlopeGrid.lean)

The signed root determinant of the completed sorted chart is \(D=(ad-bc)z+C_D\), where \(C_D=clk+bhm-akm-dhl\) and \(a,b,c,d\) are the four outer roots in row order. The coefficient is \(-78 L^2\) after clearing by \(L\). The polynomial \((T-C_D)^3-(ad-bc)^3N\) is defined using the eight marks, where \(N\) is now the center value. Its rational-root condition is equivalent to \(N\) being a rational cube. For integral marks the equivalence also holds over the integers, since a rational cube root of an integer is integral. [Signed determinant and elimination](../lean/WholeSquareOuterNormEight.lean) · [Integral lifting](../lean/WholeSquareNinthCornerCover.lean)

## A separate joint relation between the nine face norms

Use the cyclic complementary indices \(i_+=i+1, i_-=i+2\) and likewise for \(j\). Let \(C_{ij}\) be the signed root cofactor and \(M_{ij}\) the Eisenstein norm of the two opposite root products in that face. With \(V_i,H_j\) the corresponding signed gaps, \(C_{ij}M_{ij}=-V_iH_j\). The cofactor of the cofactor matrix is \(D g_{ij}\), where \(D=\det g\). In the complementary two-by-two block around \((i,j)\), this gives
\[
 Dg_{ij}\,M_{++}M_{+-}M_{-+}M_{--}
 = V_{i_+}V_{i_-}H_{j_+}H_{j_-}
   (M_{+-}M_{-+}-M_{++}M_{--}).
\]
Thus any valuation excess of the four norms over the four gaps appears in the difference of the two norm products. The same \(D\) enters all nine identities. For primitive roots the gcd of their nine normalized integer minors is exactly \(|D|\). A height argument here still needs a simultaneous upper estimate for the resulting norm-minor factors or a bound on their common divisors. [Signed cofactor identity](../lean/WholeSquareFaceNormCofactor.lean)
