# Congruence lattices of integral readouts

Fix integral readings \(v=(V_1,\ldots,V_m)\) on one grid and a positive
modulus \(H\). Write \(L=\{c:H\mid v\cdot c\}\) and
\(K_0=\{c:v\cdot c=0\}\). For a nonzero row let \(d=\gcd_i |V_i|\),
\(\beta=v/d\) and \(h=H/\gcd(H,d)\). Bézout gives \(u\in\mathbb Z^m\)
with \(\beta\cdot u=1\). Every integer coefficient vector decomposes
uniquely as \(c=c_0+tu\) with \(c_0\in K_0\) and \(t=\beta\cdot c\).
In these coordinates
\[
 L=K_0\oplus h\mathbb Z u,\qquad
 [\mathbb Z^m:L]=h,\qquad
 v(L)=dh\mathbb Z=\operatorname{lcm}(H,d)\mathbb Z.
\]
For a zero row both lattices are \(\mathbb Z^m\), with index and
ambient covolume one. [Exact index and image](../lean/WholeSquareReadoutLattice.lean)

The volume of \(L\) in \(\mathbb R^m\) is \(h\). The rank-\((m-1)\)
lattice \(K_0\) has covolume \(\|\beta\|_2\) in its own hyperplane.
Indeed a basis of \(K_0\) and \(u\) form a unimodular basis with matrix
\(U\). Write \(B\) for the matrix of the \(K_0\) columns, placing \(u\)
first in \(U\). The row \(\beta\) is the first row of \(U^{-1}\), so
the first row of \(\operatorname{adj}(U)\) is \(\det(U)\beta\).
The leading principal cofactor of \(U^{\mathsf T}U\) is
\(\det(B^{\mathsf T}B)=\sum_i\beta_i^2\).
This gives the Euclidean covolume on taking the square root. The
layers of \(L\) perpendicular to \(\beta\) are spaced by
\(h/\|\beta\|_2\). The integer splitting and Gram identity are checked
in Lean, with the usual basis interpretation of lattice volume.
[Strict kernel and Gram identity](../lean/WholeSquareReadoutLattice.lean)

Every lattice point with \(|v\cdot c|<H\) is in \(K_0\). More precisely,
a nonzero evaluation has absolute value at least \(dh\). The first
Minkowski bound in coefficient sup norm is at most \(h^{1/m}\).
The same bound for integral coefficients follows by taking differences
of the \((\lfloor h^{1/m}\rfloor+1)^m>h\) points of a nonnegative
coefficient box. This supplies a strict relation whenever
\[
 m\max_i|V_i|\,h^{1/m}<dh.
\]
For the minimal carrier \(H\) on a sorted grid, \(H>4Z^4\).
If all \(|V_i|\le C Z^3\) and \(m=9\), then the Minkowski-sized
box gives only strict relations for sufficiently large \(Z\), since
\(9C Z^3 H^{1/9}<H\) when \(9C<4^{8/9}Z^{5/9}\).
An escaping vector with coefficients bounded by \(T\) must satisfy
\(4Z^4<mT\max_i|V_i|\). Linear independence of symbolic forms on the
nine cells does not change the rank of the specialized integer row.
The Minkowski statement and its box proof are written explanations.
[Verified escape bound](../lean/WholeSquareReadoutLattice.lean) · [Minimal carrier](../lean/WholeSquareOrdinaryResultantBudget.lean)

For the nine actual center readings \(V_{ij}=r-g_{ij}\), their
content divides 6 on a primitive grid. Every prime of \(H\) is
split, so the index is exactly \(H\). Also
\(0<V_{ij}\le 3Z\), giving the explicit escape condition
\(4Z^3<27T\). The content and split-prime inputs are previous
kernel-checked grid theorems.
[Center index and escape](../lean/WholeSquareReadoutLattice.lean) · [Center content](../lean/WholeSquareCofactorCenterMasks.lean) · [Split support](../lean/WholeSquareRamifiedNumerator.lean)

## Several rows and the mixed minor

Let \(M\) have rows \(u,v\) and two columns, and impose an \(A\)
congruence on the first evaluation and a \(B\) congruence on the
second. The standard Smith index calculation gives
\[
 [\mathbb Z^2:L_{A,B}]
 =\frac{AB}{\gcd(AB,Bu_0,Bu_1,Av_0,Av_1,\det M)}.
\]
Indeed \(L_{A,B}\) is the kernel of the map to
\(\mathbb Z/A\times\mathbb Z/B\). To find the cokernel, add the two
period columns \((A,0),(0,B)\) to the columns of \(M\). The gcd in
the formula is the maximal-minor gcd of this matrix, hence the
index of its column lattice in \(\mathbb Z^2\). Lean checks the exact
index \(AB\) for \(\gcd(AB,\det M)=1\) by explicit surjectivity using
the adjugate. The general formula above uses Smith normal form.

For any independent pair \(C\) of inputs satisfying both congruences,
\[
 AB\mid \det M\det C .
\]
This follows by taking the determinant of \(MC\). Take \(M\) to be the
adjacent mixed-difference matrix of the actual grid, with determinant
\(K\), and suppose each coefficient of \(C\) has absolute value at most
\(T\). Then
\[
 \frac{AB}{\gcd(AB,K)}\le|\det C|\le2T^2 .
\]
This applies for unequal moduli and arbitrary overlap with the minor.
Using \(0<K\le Z^2\) and \(H>4Z^4\), the choice \(A=B=H\)
requires \(8Z^6<T^2\). If the two moduli share the task with
\(H\mid AB\), the same argument requires \(2Z^2<T^2\).
A bound on \(H\) from this mechanism needs an upper bound on the area
of an independent pair in the actual congruence lattice. The index
alone supplies the same area scale. [Mixed rows and area bounds](../lean/WholeSquareReadoutLattice.lean)

For a common modulus \(Q\), if the evaluating matrix has determinant
coprime to \(Q\), its adjugate makes the input congruences equivalent
to coordinatewise divisibility by \(Q\). The statement also holds
over the local integer ring when the determinant is a unit.
It applies to the two mixed rows or to the full three root rows.
Applying the latter independently to the three columns of a coefficient
matrix gives all nine conditions, with kernel exactly \(Q\) times the
whole coefficient module. Both determinants are units in the verified
three-phase frame at 13, with least local carrier depth \(3s\) for six
gaps of depth \(s\). The exact coordinate period at that depth is
\(13^{3s}\) on both the two mixed inputs and the nine root-row inputs.
Thus the frame realizes the full cost of independent rows without
cancellation from the small minor. The local model concerns congruence
information. A uniform height bound on rational grids still requires
additional arithmetic input. [Adjugate and column conditions](../lean/WholeSquareReadoutLattice.lean) · [Exact local frame](../lean/WholeSquareOrdinaryResultantBudget.lean)
