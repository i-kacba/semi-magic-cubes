# Arithmetic of the cyclic transversal coordinates

Let \(g=(g_{ij})\) be a primitive, positive, sorted integral root grid with
additive cubes. Write \(Z=g_{22}\), and let \(G\) be the gcd of the eighteen
products of two roots in different rows and columns. For a permutation
\(\sigma\), write \(T_\sigma=\prod_i g_{i,\sigma(i)}\) and
\(A_\sigma=T_\sigma/G^2\).

## Exact content and the six gaps

Let \(r_i\) be the gcd of the six roots outside row \(i\), and \(c_j\) the
corresponding gcd outside column \(j\). Put \(R=\prod_i r_i\), \(C=\prod_j c_j\).
The six factors are pairwise coprime and \(G=RC\). In fact \(p^n\mid G\),
for \(p\) prime and \(n>0\), exactly when \(p^n\) divides one of the six
factors. Choose a unit pivot modulo \(p\). Its complementary \(2\times2\)
is zero modulo \(p^n\). An opposite pair of arms has one nonunit. Cube
additivity propagates this arm along its line and forces the entire
transverse line through the pivot to consist of units. Cancelling units in
the opposite products then forces the other two lines to vanish modulo
\(p^n\). The converse uses the fact that opposite cells cannot both lie in
a single row or column.

Write \(g_{ij}=(R/r_i)(C/c_j)u_{ij}\), where every \(u_{ij}\) is a positive
integer. Then \(A_\sigma=\prod_i u_{i,\sigma(i)}\). The opposite-product gcd of \(u\) is one. Use \(i+1,i+2\) modulo
three for the two lines complementary to \(i\), in that order. Write \(V_i\)
and \(H_j\) for the corresponding signed cube gaps. Each has the exact
factorization
\[
 V_i=(r_iC)^3 S_i,\qquad H_j=(c_jR)^3 D_j.
\]
To see the vertical divisibility, use the two rows divisible by \(r_i\) and
then represent the gap in a column in each of the \(c_j\) strips. Coprimality
allows all four cube divisors to be multiplied. If \(\Delta\) is the
positive product of the six cube gaps, then
\[
 \Delta=G^{12}\Delta',\qquad \Delta'=\left|\prod_i S_i\prod_j D_j\right|.
\]
Every factor \(r_iC\) and \(c_jR\) is strictly below \(Z\), by the size of its
cube gap. In particular \(RC^3<Z^3\) and \(R^3C<Z^3\).

## Joint growth of the two cycles

Use \(a,b,c\) for the three even normalized products (diagonal and the two
cycles), and \(x,y,z\) for the products of the two adjacent swaps and the
reverse permutation. Exchange \(b,c\) if necessary so that \(b\le c\).
The ordered rectangle inequality gives
\[
  0<a<x,y<b\le c<z .
\]
The determinant of the additive cube array gives
\(a^3+b^3+c^3=x^3+y^3+z^3\). Consequently
\(0<z^3-c^3<b^3\), and integrality gives \(3c^2<b^3\).

The product of the nine positive even/odd cube differences is
\((abc)^3(\Delta')^3\). The complementary rectangle for each difference
contributes the cube of its common cell and one residual gap on each axis.
Five differences are at most \(b^3\), and the other four are at most
\(2c^3\). Thus \((\Delta')^3\le16b^{12}c^9\). Using \(Z^{40}<\Delta^3\)
and squaring yields
\[
 Z^{80}<256G^{72}b^{51}.
\]
In particular a fixed cap \(b\le B\) would require \(G\gg_B Z^{10/9}\).
The two gap capacities give \(G\le Z\min(R,C)^{2/3}\), so
\(Z^8<256B^{51}\min(R,C)^{48}\). A family of unbounded height with one
bounded cyclic coordinate would need content growing on both axes at least
as \(Z^{1/6}\). A bounded smaller cycle also bounds the larger one and all
nine \(u_{ij}\), since every cell lies on an even transversal and
\(a<b\le c\).

The content classification and gap capacities leave room for \(G\) between
the necessary scale \(Z^{10/9}\) and the trivial upper scale \(Z^{3/2}\).
They give no uniform upper bound for \(b\). In particular, proving such a
bound in the \(G=1\) case already entails a height bound in that case.

## Exact test of the remaining equations

For a fixed smaller cycle \(b\), enumerate \(a,x,y\) with
\(0<a<x,y<b\). One has \(abc=xyz\) because both are the product of the
nine normalized roots. The remaining two products obey
\[
 xy<ab,\qquad
 c^3=\frac{(xy)^3(a^3+b^3-x^3-y^3)}{(ab)^3-(xy)^3},\qquad
 z=\frac{ab\,c}{xy}.
\]
Keep the positive integral cube and exact integral quotient with \(b\le c<z\).
The three even products partition the cells. Factor each into three ordered
positive factors to enumerate \(u\), then check the three odd products.
This step is finite for each prescribed \(b\).

Set \(U_{ij}=u_{ij}^3\). Form the nine signed normalized complementary
minors
\[
 K_{ij}=U_{i+1,j+2}U_{i+2,j+1}-U_{i+1,j+1}U_{i+2,j+2}.
\]
The face identity gives \(K_{ij}=S_iD_j\). None vanishes on a sorted grid.
Their signs are the outer product of \((+,-,+)\) with itself. Test all integer
factorizations by enumerating the positive divisors \(S_0\) of \(K_{00}\),
then set \(D_j=K_{0j}/S_0\) and \(S_i=K_{i0}/D_0\). Check exact divisions
and all nine products.

For each such choice, the remaining vertical equations are linear in the
six unknown cubes \(\rho_i=r_i^3,\ \gamma_j=c_j^3\).
\[
 S_i\gamma_j=\rho_{i+1}U_{i+2,j}-\rho_{i+2}U_{i+1,j}.
\]
The transposed equations use \(D_j\rho_i\). There is a common nonzero pivot
\(S_2\), so choices of the two positive cubes \(\rho_0,\rho_1\) determine all
three \(\gamma_j\) and then \(\rho_2\).
\[
 \gamma_j=(\rho_0U_{1j}-\rho_1U_{0j})/S_2,\qquad
 \rho_2=(\rho_0 U_{20}+S_1\gamma_0)/U_{00}.
\]
Keep solutions with all six coordinates positive integral cubes. Reconstruct
the roots, test primitivity, distinctness and the strip gcds, and check the
prescribed signs. The nine vertical equations alone imply cube additivity of
the reconstruction. The transposed equations certify its prescribed
horizontal gaps. This test covers any content distribution, including \(G=1\).
The unresolved step is a bound for \(b\) or an argument controlling the
integral cubes in this linear system as \(u\) varies.

## Integral control for the linear test

Let \(L=208\cdot74^3\), \(M=7\cdot141^3\), \(P=141(2L-M)\),
\(Q=74(L-2M)\) and \(W=67(L+M)\). For every positive integer \(k\), take
\[
 u=\begin{pmatrix} kQ&kW&kP\\1&2&6\\1&1&1\end{pmatrix}.
\]
It has opposite-product gcd one. Its six transversal coordinates obey the
strict inequalities, the product identity and the cube balance. In
particular, the two cyclic products are \(kP\) and \(6kW\).

All nine signed minors factor with \(D=(208,-215,7)\) and
\(S=(1,-\alpha,-\beta)\), where
\[
 \alpha=k^3(P^3-W^3)/208,\qquad
 \beta=k^3(216W^3-8P^3)/208.
\]
The three rows of \(U\) are \(\alpha(1,8,216)+\beta(1,1,1)\),
\((1,8,216)\), and \((1,1,1)\). This yields an explicit solution of both
systems of residual linear equations with positive integral weights
\[
 \rho=(449\alpha+2\beta,449,2),\qquad \gamma=(447,433,17).
\]
The weights are pairwise coprime at \(k=1\). The first weight at general \(k\)
is \(k^3\) times its value at one, so pairwise coprimality persists for every
\(k\) coprime to \(2\cdot449\cdot447\cdot433\cdot17\).

Any actual lift would have positive \(S_0\) dividing both \(208\) and
\(215\), hence \(S_0=1\). The \((0,0)\) vertical equation would then be
\(r_2^3+c_0^3=r_1^3\), which is impossible by Fermat for exponent three.
This family leaves the required cube condition as a genuine additional
constraint even after checking the whole linear system and coprimality.
The weighted cube values have gcd \(k^3\). The case \(k=1\) also passes
the primitivity test on the weighted values. The unbounded sequence
addresses the normalized gcd and the linear equations before that test. An
upper bound for the full-grid cyclic coordinates remains open.
