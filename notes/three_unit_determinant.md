# Sharp determinant bounds for nine 3-adic unit cube roots

Let \(G=(x_{ij})\in M_3(\mathbb Z_3)\) have nine unit entries and additive cube values, meaning \(x_{ij}^3+x_{00}^3=x_{i0}^3+x_{0j}^3\) for every \(i,j\). Write \(D=\det G\) and let \(\Delta\) be the product of the three pairwise cube differences along the first row and the three along the first column, with each difference taken in increasing index order.

**The sharp universal exponent is 5.** Every such determinant is divisible by \(243\). If all nine roots have the same residue modulo 3, the sharp exponent is **9**. Both minima occur on positive, strictly increasing, pairwise distinct additive integer value grids with cube roots in \(\mathbb Z_3\). The lower bounds allow repeated values and hold for integer roots as well. [Formal proofs](../lean/ThreeUnitDeterminant.lean)

## All six gaps at arbitrary depth

For every \(n\ge0\), \(3^n\mid\Delta\) implies \(3^n\mid27D\). If all nine roots have one residue modulo 3, this implication is an equivalence for every \(n\), including when \(\Delta=0\). On a sorted integer root grid the gaps and determinant are positive. Write \(e=\sum_L\max(v_3(L)-1,0)\) for the exponent credited by the earlier six-gap bound. Then
\[
v_3(D)\ge e+1,\qquad v_3(D)=e+3\quad\text{if all nine roots agree modulo 3.}
\]
Every unit cube is \(1\) or \(-1\bmod9\). Additivity forces the root residues to be constant down each column or across each row. On the constant axis all three pairs collide, and the other axis has one or three colliding pairs. Each collision contributes one to \(v_3(\Delta)-e\) and its gap is divisible by 9. Thus \(v_3(\Delta)\ge8\) in the mixed case and \(v_3(\Delta)\ge12\) in the uniform case. [Integer discrepancy and local divisibility](../lean/ThreeUnitDeterminant.lean) · [Previous credit](three_gap_determinant.md)

There is also an exact test for an extra power in the mixed case. Transpose if necessary so that each column has constant root residue. Put \(t_j=x_{0j}\), \(w_i=(x_{i0}^3-x_{00}^3)/9\), and assume \(n=v_3(\Delta)<\infty\). Then
\[
3^{n+1}\mid27D
\quad\Longleftrightarrow\quad
1+(w_0+w_1+w_2)(t_0^3+t_1^3+t_2^3)\equiv0\pmod3 .
\]
For a mixed grid this congruence detects precisely when \(v_3(D)\ge e+2\). It only uses integer boundary values modulo 27. In the uniform case the second sum vanishes modulo 3, giving \(v_3(D)=v_3(\Delta)-3\). [Next-power test](../lean/ThreeUnitDeterminant.lean)

## Why the next digit is determined

Normalize the roots by \(x_{ij}=t_j(1+3z_{ij})\) and set \(s_j=t_j^{-3}\). The equation for each cell becomes \(z+3z^2+3z^3=w_i s_j\). Starting at \(F_0(Y)=Y\), the iteration \(F_{m+1}(Y)=Y-3F_m(Y)^2-3F_m(Y)^3\) gains a digit at each step. To arbitrary finite precision the normalized entries therefore come from evaluating \(1+3Y-9Y^2-9Y^3+27P(Y)\) at \(Y=w_i s_j\).

Reduce each power of each variable on its three nodes by the monic cubic with those nodes as roots. The evaluation matrix factors through the two Vandermonde matrices. Extracting factors \(1,3,9\) from the coefficient matrix leaves determinant \(-1-(\sum_i w_i)(\sum_j s_j)\bmod3\). Undoing the normalization gives, for each \(m\), some \(d\in\mathbb Z_3\) such that
\[
27(t_0t_1t_2)^5D\equiv
\Delta\bigl(1+(\textstyle\sum_i w_i)(\textstyle\sum_j s_j)+3d\bigr)
\pmod{3^m}.
\]
Taking \(m=n+1\) gives the test above since \(t_j^{-3}\equiv t_j^3\bmod3\). The finite polynomial proof also applies over characteristic-zero integral domains with the stated unit boundary and column divisibility hypotheses. [Boundary formula](../lean/ThreeUnitDeterminant.lean)

## Sharp local controls

The following integer cube values have row offsets \(0,9,18\) and column offsets \(0,16,52\). The matrix on the right contains the residues of their 3-adic roots modulo 729.
\[
\begin{pmatrix}1&17&53\\10&26&62\\19&35&71\end{pmatrix},
\qquad
\begin{pmatrix}1&590&584\\13&575&695\\466&146&95\end{pmatrix}.
\]
Entrywise Hensel lifts give genuine unit cube roots. Checking cubes modulo \(2187\) determines each displayed root residue modulo \(729\). Their determinant is \(486\bmod729\), so \(v_3(D)=5\). Here \(v_3(\Delta)=8\) and \(e=4\). [Control and certificate](../lean/ThreeUnitDeterminant.lean)

For the uniform branch take the positive integer values \(1+9\cdot3^k(i+4j)\), \(0\le i,j\le2\), for every \(k\ge0\). The nine values are distinct and increasing in both indices. The congruence \((1+3u)^3\equiv 1+9u\bmod27\) supplies the Hensel hypothesis, and every resulting root is \(1\bmod3\). The six differences give \(\Delta=256\cdot3^{6k+12}\). Hence \(v_3(D)=6k+9\), attaining the uniform minimum at \(k=0\) and exact excess three at unbounded depths. These controls establish local sharpness. Existence of a sorted grid of nine positive integer cube roots remains open. [Uniform family](../lean/ThreeUnitDeterminant.lean)

Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, checked the module against formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. For each of the 15 public theorems, `#print axioms` reports exactly `propext`, `Classical.choice`, and `Quot.sound`.
