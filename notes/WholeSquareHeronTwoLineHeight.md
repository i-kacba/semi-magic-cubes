# Height from two projective Fermat-line coefficient triples

Let \(g\) be a primitive labelled positive integer root grid with nine distinct cells and common cube sum. Write \(Z=\max_{i,j}g_{ij}\). Choose either axis, and choose one of the three rows on that axis as row zero. Suppose the products on the two pairs with that row are \(g_{0j}g_{1j}=c_1 a_j\) and \(g_{0j}g_{2j}=c_2 b_j\) with positive integer contents and \(a_j\le H_1, b_j\le H_2\). The two contents can be the respective gcds of the triples. Then

\[
                  Z^3 < 12(H_1H_2)^6 .
\]

In particular a numerical bound \(H_1H_2\le K\) gives the integer box \(1\le g_{ij}\le\lfloor\sqrt[3]{12K^6-1}\rfloor\). The pair and orientation may vary with the grid. The existence of one common \(K\) covering every grid is equivalent to finiteness of the set of primitive grids. This criterion currently supplies a computable box only for families with a supplied \(K\). [Formal height and equivalence](../lean/WholeSquareHeronTwoLineHeight.lean) · [Kernel audit and digests](../evidence/WholeSquareHeronTwoLineHeight.kernel.log)

Put \(d=\gcd(c_1,c_2)\), \(A_j=c_1a_j/d\), and \(B_j=c_2b_j/d\). Homogeneity of the nonzero Heron invariant gives \((c_1/d)^6\mid |F(b)|\) and \((c_2/d)^6\mid |F(a)|\). The bounds for the sextic form imply \(M^6\le 3(H_1H_2)^6\), where \(M\) is the maximum of the six integers \(A_j,B_j\). [Scale divisibility and conversion](../lean/WholeSquareHeronLineScales.lean)

For cyclic indices write \(U_j=A_j^3+B_j^3\) and \(n_j=g_{0,j+1}g_{0,j+2}\). The row and column sums give

\[
              2n_j^3=d^3(U_{j+1}+U_{j+2}-U_j).
\]

At every prime, \(d^3\mid 2n_j^3\) implies \(d\mid n_j\), including at two. Consequently \(e_j=n_j/d\) is integral and \(0<e_j^3<2M^3\). Form the table with entries \(e_{j+1}e_{j+2}, A_je_j, B_je_j\) in its three rows. It is the original grid multiplied by \(P/d^2\), where \(P=g_{00}g_{01}g_{02}\). Its entries are integers. Primitivity of the original grid implies \(d^2\mid P\), so the table dominates the original grid entrywise. Cubing its entries gives \(Z^3<4M^6\). The formal proof works for every labelled grid and checks invariance of \(Z\) under the permitted changes of coordinates. [Primitive cancellation](../lean/WholeSquareCanonicalPrimitive.lean) · [Reconstruction](../lean/WholeSquareHeronTwoLineHeight.lean)
