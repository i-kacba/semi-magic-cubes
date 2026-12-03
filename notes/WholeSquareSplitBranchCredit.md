# Split branches and the mixed-minor residual

Let \(g\) be a \(3\times3\) integer grid satisfying \(g_{ij}^3+g_{00}^3=g_{i0}^3+g_{0j}^3\). Let \(D=\det g\), let \(K\) be the determinant of the four adjacent mixed root differences, and let \(\Delta=VH\) be the product of the three vertical and three horizontal cube gaps. In a row, call the roots compatible modulo \(p\) if equal cube residues in that row always have equal root residues. Use the same definition in a column.

**Full credit.** For every prime \(p\ne3\), if all nine roots are units modulo \(p\) and every row and column is compatible, then
\[
 p^{v_p(\Delta)}\mid K,\qquad p^{v_p(\Delta)}\mid D.
\]
The theorem requires neither sorting nor primitivity. It applies to split primes, including cases with distinct root residues at off-axis cells having the same cube residue. If only the rows are compatible, \(p^{v_p(H)}\) still divides both determinants. Transposition gives the corresponding vertical assertion. [Proofs of full and one-axis credit](../lean/WholeSquareSplitBranchCredit.lean)

To construct the interpolating polynomial, use the two coordinates \(a_i=g_{i0}^3,\ b_j=g_{0j}^3-g_{00}^3\). Inside a block with fixed residues of \(a_i\) and \(b_j\), moving first along a column and then along a row shows that every root has the same residue. Finite-field indicator polynomials realize this assignment modulo \(p\). If a polynomial \(F\) realizes it modulo \(p^k\), the integer polynomial
\[
 F+(X+Y-F^3)(3F^2)^{p-2}
\]
realizes the roots modulo \(p^{k+1}\). The product of the two Vandermondes divides the determinant of a bivariate polynomial grid and the determinant after adding one to all entries. Their difference equals \(K\). [Interpolation](../lean/WholeSquareSplitBranchCredit.lean) · [Bivariate determinant factorization](../lean/ThreeGapDeterminant.lean)

**Actual residual support.** On a sorted root grid put \(R_K=\Delta/\gcd(\Delta,K)\). Every prime divisor of \(R_K\) has at least one of the following properties. It equals 3, it divides a root, or it is split and has an axial pair of distinct root residues with equal cubes. The new `branchUncoveredProduct` retains the full powers of \(\Delta\) only on this remaining support. The kernel proves \(R_K\mid\texttt{branchUncoveredProduct}\mid\texttt{uncoveredProduct}\). With unit roots and horizontal compatibility, the measured loss satisfies \(v_p(R_K)\le v_p(V)\). A uniform bound \(\texttt{branchUncoveredProduct}\le C\,(\min\mathrm{Gap})^5\) would imply \(2^{22}\cdot972\,(g_{22}-1)^4<C^9\). The existence of such a global bound remains open. [Residual and height theorems](../lean/WholeSquareSplitBranchCreditResidual.lean)

**Why one compatible direction cannot force full local credit.** For arbitrary \(s,h\ge0\), take the positive integer values \(A_i+B_j\), where
\[
 A=(0,T,3T),\quad T=13^{s+1},\qquad B=(1,8+26h,12+39h).
\]
The nine values are distinct and strictly increasing along both axes. The horizontal adjacent gaps \(7+26h\) and \(4+13h\) are coprime since twice the second minus the first is one. All values have cube roots in \(\mathbb Z_{13}\) with residue matrix
\[
 \begin{pmatrix}1&2&12\\3&2&12\\1&6&12\end{pmatrix}.
\]
Every row is compatible, while the first column has distinct roots of the same cube residue. The kernel gives \(K\equiv8\), \(D\equiv5\bmod13\), and \(v_{13}(\Delta)=3(s+1)\). For arbitrary nonnegative \(M,C\) the parameters can make all six gaps exceed \(M\) and the lost power of 13 exceed \(C\) times the fifth power of a horizontal gap. The roots in this family are 13-adic. An argument for global integer roots must supply information beyond this one-place condition. [Local family and unbounded loss](../lean/WholeSquareSplitBranchCreditControl.lean)

[Lean 4.33.1 kernel transcript and verification hashes](../evidence/WholeSquareSplitBranchCredit_kernel.log)
