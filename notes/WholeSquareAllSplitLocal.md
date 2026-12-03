# Complete local loss at every split prime

Fix a prime \(p\equiv1\pmod3\) and an exponent \(s\) with \(L=p^s>26\). Set \(c=(1,8,27)\) and \(B_{ij}=iL+c_j\) for \(0\le i,j\le2\). The six axial gaps are \(L,2L,L,7,26,19\). Their minimum is 7, their gcd is 1, and their product is \(\Delta=6916L^3\). All nine integer values are positive and distinct, and the last value of each row is smaller than the first value of the next. [Integer grid and gaps](../lean/WholeSquareAllSplitLocal.lean)

Choose either nontrivial cube root of unity \(\omega\in\mathbb F_p\). It lifts to a cube root of unity \(\zeta\in\mathbb Z_p\). There is a matrix \(g\) over \(\mathbb Z_p\) with \(g_{ij}^3=B_{ij}\) and
\[
  g\equiv \begin{pmatrix}1&2&3\\ \zeta&2&3\\ 1&2\zeta&3\end{pmatrix}\pmod{p^s}.
\]
Each model entry \(a\) has \(a^3=c_j\) and unit derivative \(3a^2\). Hensel's lemma gives a root \(x\) reducing to \(a\) modulo \(p\). The factor \(x^2+xa+a^2\) reduces to \(3a^2\), so \(x^3-a^3=iL\) gives \(p^s\mid x-a\). [Phase lifting and full precision](../lean/WholeSquareAllSplitLocal.lean)

For the determinant \(K\) of the four adjacent mixed root differences, substitution gives
\[
 K\equiv 2(\zeta-1)^2\pmod{p^s},\qquad
 v_p(K)=0,\qquad v_p(\Delta)=3s+v_p(6916).
\]
The lost exponent is \(3s+1\) for \(p=7,13,19\) and \(3s\) for every other split prime, since \(6916=2^2\cdot7\cdot13\cdot19\). At \(p=31\), taking \(\omega=5\) gives \(K\equiv1\bmod31\) because \(2(5-1)^2=32\). The higher-precision formula uses the lifted \(\zeta\). [Mixed minor and exact loss](../lean/WholeSquareAllSplitLocal.lean)

These arrays exclude an argument bounding the split-prime loss using only such data at a single prime. They also admit a separate integral obstruction. In the second row, two integers whose cubes were \(L+1\) and \(L+8\) would satisfy \(4\le a<b\), hence \(b^3-a^3\ge(a+1)^3-a^3>7\). The kernel verifies that the family has no integral root matrix. The question of a uniform bound for grids with nine integer roots remains open. [Integral obstruction](../lean/WholeSquareAllSplitLocal.lean) · [Lean 4.33.1 kernel log](../evidence/WholeSquareAllSplitLocal_kernel.log)
