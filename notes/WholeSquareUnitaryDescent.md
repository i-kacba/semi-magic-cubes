# Arithmetic descent of the unitary lift

Let \(M=(m_{ij})=(x_{ij}^3)\) be in the original row and column order, with all entries positive and all six sums equal to \(S\). Write \(J=\operatorname{disc}(M)\) for the common Heron discriminant in the parent construction. The lift with a multiplier \(l>0\) has entry norms \(l m_{ij}\) and \(AA^*=lS I\), since the diagonal of \(AA^*\) gives the row sums. [Common discriminant](WholeSquareUnitaryCubes.md)

## Complex and rational lifts

Over \(\mathbb C\), a lift exists exactly when \(J\ge0\). For the first two rows, the three numbers \(A_{0j}\overline{A_{1j}}\) sum to zero. Their squared lengths are \(p_j=m_{0j}m_{1j}\) at multiplier one, and their Heron discriminant is four times the square of the imaginary part of the product of the first number and the conjugate of the second. Conversely, the construction below embeds into \(\mathbb C\) by sending \(\sqrt{-J}\) to \(i\sqrt J\). Its diagonal adjustments have positive real squared lengths. For nonzero rational cube data the parent FLT3 argument removes \(J=0\). The chamber \(J>0\) is an additional real condition. Both signs occur for positive distinct real cube tables, using the real cube roots of the two rational value tables in `sign_controls`. Whether genuine rational cube grids have a forced sign is a separate arithmetic question. [Complex criterion](../lean/WholeSquareUnitaryDescent.lean) · [Signs and boundary](../lean/WholeSquareUnitaryCubes.lean)

For \(J>0\), put \(K=\mathbb Q(\sqrt{-J})\) and \(N=N_{K/\mathbb Q}\). For each fixed \(l>0\), a standard lift over \(K\) exists if and only if
\[
l m_{ij}\in N(K^\times)\qquad\text{for all }i,j .
\]
The norm of \(u+v\sqrt{-J}\) is \(u^2+Jv^2\). Thus at \(l=1\) the exact tests are that all nine \(x_{ij}\) are norms, since \(x_{ij}^2\) is the norm of the rational element \(x_{ij}\). A common multiplier exists exactly when all the \(m_{ij}\) have the same class in \(\mathbb Q^\times/N(K^\times)\). Equivalently, all \(x_{ij}/x_{00}\) are norms. The allowable multipliers form the inverse of that common class, and \(l=1/m_{00}\) works whenever the class condition holds.

The determinant satisfies \(N(\det A)=(lS)^3\), so \(lS=N(\det A/(lS))\). This norm condition follows from the individual tests by the construction. In particular \([S]=[m_{00}]\) when the multiplier exists. One can choose \(l=1/S\) and obtain \(AA^*=I\) with entry norms \(m_{ij}/S\). [Lean criteria and determinant](../lean/WholeSquareUnitaryDescent.lean)

## Construction with two Hermitian forms

Write \(\eta=\sqrt{-J}\), \(a=m_{00}\), and \(T_{rc}\) for the trace term of the rectangle with line pairs indexed by \(r,c\) in the parent convention. Define \(P_{ij}=m_{i0}m_{0j}\) on the first row and column. For \(i,j\in\{1,2\}\) put
\[
P_{ij}=\frac{-T_{i-1,j-1}+(-1)^{i+j}\eta}{2}.
\]
The common Heron identities give \(N(P_{ij})=a m_{i0}m_{0j}m_{ij}\) even on the first row and column. The six equal sums give the weighted Gram identity
\[
P\,\operatorname{diag}(1/m_{0j})\,P^*
  = S\,\operatorname{diag}(a m_{i0}).
\]
For the diagonal entries, substitute the entry norms and sum the rows. For the other entries, use the four free entries in the top-left block and the common sum to fill the table. The real and imaginary parts of the three upper off-diagonal entries then vanish by polynomial identities after multiplying by the first-row denominators.

For the standard lift take \(A_{ij}=r_i P_{ij} c_j\) with \(N(r_i)=(a m_{i0})^{-1}\) and \(N(c_j)=l/m_{0j}\). These factors exist under the entrywise tests. For the first one use the inverse of \((l a)(l m_{i0})/l^2\), and for the second use \((l m_{0j})/m_{0j}^2\). Substitution into the entry norms and the weighted Gram identity proves sufficiency without choosing rational square roots of the entries.

For the unconditional weighted lift put \(R_i=m_{i0}/a\), \(C_j=m_{0j}\), and \(B_{ij}=P_{ij}/(m_{i0}m_{0j})\). Then
\[
R_i C_j\,N(B_{ij})=m_{ij},\qquad
B\,\operatorname{diag}(C_j)\,B^*=S\,\operatorname{diag}(1/R_i).
\]
These are positive definite Hermitian forms for positive input. This construction records the exact nine squared magnitudes with the weights included. The rectangle products only yield the class identity \([m_{ij}]=[R_i][C_j]\). In the cube case the Heron identities make all rectangle products of roots norms as well, since the norm quotient has exponent two. This yields a row-and-column factorization of the classes, while the standard lift requires equality of all nine classes. [Lean construction](../lean/WholeSquareUnitaryDescent.lean) · [Root rectangle norms](../lean/WholeSquareUnitaryCubes.lean)

## Local obstruction and uniformity

The checked table of sum \(755\) has positive distinct values and exact unit cube roots over \(\mathbb Q_5\). Its \(J>0\) has valuation one at five. All rectangle products are norms there. A unit norm for the ramified quadratic extension reduces to a square, because the two terms in \(u^2+Jv^2\) have valuations of opposite parity. The ratio \(278/226\) reduces to \(3\), which is a nonsquare. Thus even a \(\mathbb Q_5^\times\) multiplier fails. `local_model_obstructs_standard_lift` transfers the obstruction to rational matrices over \(\mathbb Q(\sqrt{-J})\) on this same value table. The model tests the real chamber and exact cubic data at the obstructing place. The implication from simultaneous global rational cubeness to equality of the nine entry norm classes remains open. [Local control](WholeSquareUnitaryFiveControl.md) · [Lean bridge](../lean/WholeSquareUnitaryDescent.lean)

The quadratic fields used by a fixed rational unitary group can be identified with \(K_0=\mathbb Q(\sqrt{-J_0})\) exactly on the square class \(J=J_0 t^2\), with \(t\in\mathbb Q^\times\). The conjugation-preserving map sends \(\sqrt{-J}\) to \(t\sqrt{-J_0}\). A common rational rescaling of the entries multiplies \(J\) by a fourth power and preserves this obstruction. For a fixed unitary Hecke correspondence one also needs to transport the actual Hermitian frames and the lattice or level data to the chosen group. The weighted construction supplies those frames over each individual \(K\). It provides neither a fixed field menu for the rational cube problem nor a uniform Hecke level.

If the proposed Hecke comparison instead uses a fixed rational Mordell curve, the short models \(Y^2=X^3-16J\) are identified by rational Weierstrass scaling exactly when \(J/J_0\) is a sixth power. Over \(\overline{\mathbb Q}\) the \(j\)-invariant is always zero. For comparisons via isogenies one would need a separate uniform statement taking the nine marked points to a fixed target with controlled degrees. [Square class and scaling](../lean/WholeSquareUnitaryDescent.lean) · [Existing marked Hecke setting](WholeSquareMarkedHecke.md)
