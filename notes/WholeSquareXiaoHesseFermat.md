# The six coupled Fermat points above the largest cell cube

Let \(g\) be a positive sorted primitive full grid, \(Z=g_{22}\), and \(Q\)
the Hesse excess \(b/\gcd(b,B)\). Use \(U_i,V_j\) for the removed scales
of the crossed table and \(r_{ij}\) for its remaining roots, so
\(g^\times_{ij}=U_iV_jr_{ij}\). Write \(q_{rc}\) for the weight at physical
position \((r,c)\). [Weight construction](WholeSquareXiaoHesseWeights.md)

## Up to three occupied positions

The following four cases exhaust subsets of the nine physical positions
of size at most three.

- All occupied positions are in one row.
- All occupied positions are in one column.
- There is a cell whose physical row and column are both unused.
- There is an occupied position with no other occupied position in its
  physical row or column.

The first two cases charge \(Q\) to the opposite gap. In the third case
\(Q\) divides the cube of the unused intersection. The fourth charges
\(Qq_{rc}\) to the indicated cell cube. This gives \(Q\le Z^3\) for every
full grid with at most three occupied positions. Lean checks the finite
classification and its arithmetic implication. [Lean](../lean/WholeSquareXiaoHesseFermat.lean)

## Exact reduction on both transversal families

If \(Q>Z^3\), then \(Q=t^3\), \(t>Z\), and
\[
  t=\prod_i U_i=\prod_j V_j,\qquad L=kt^3,\qquad k\in\{1,2\}.
\]
In this case \(P^3=t^6\), where \(P=(\prod U_i)(\prod V_j)\).
The identity \(Q\gcd(P^3,L)=P^3\) yields \(\gcd(t^3,k)=1\), so \(t\)
is odd when \(k=2\). Saturation also gives
\[
  q_{rc}=d_{rc}^3,\qquad d_{rc}=\gcd(U_{c-r},V_{c+r}),\qquad
  \prod_{r,c}d_{rc}=t.
\]
The \(d_{rc}\) are pairwise coprime. The small-support theorem requires
at least four of them to exceed one, hence \(t\) has at least four
distinct prime divisors.

The six primitive Fermat presentations have exact equations
\[
 \sum_j(V_jr_{ij})^3 = k\Big(\prod_{a\ne i}U_a\Big)^3,
 \qquad
 \sum_i(U_ir_{ij})^3 = k\Big(\prod_{b\ne j}V_b\Big)^3 .
\]
Each RHS denominator is reduced as a common denominator of its three
coordinates. A prime of that denominator belongs to a different scale
in the same family. It also belongs to one scale in the other family.
A complementary entry is a unit at that prime. At the intersection
of two points, their common coordinate satisfies
\[
 \frac{V_jr_{ij}}{t/U_i}=\frac{U_ir_{ij}}{t/V_j}
   =\frac{g^\times_{ij}}{t},
 \qquad
 \gcd(t,g^\times_{ij})=\operatorname{lcm}(U_i,V_j).
\]
A full prime power of \(t\) occurs in one scale of each family. A cell
in either of those transversals carries the full power. Every cell
outside the two is a unit at that prime, by primitivity and the equal
sums. Consequently the reduced denominator at \((i,j)\) is
\[
  \operatorname{den}(g^\times_{ij}/t)
     =\gcd(t/U_i,t/V_j).
\]
The equations allow unit scales. At most one of the six scales can be
a unit. Two units in the same family leave a scale equal to \(t\),
contradicting \(U_iV_j\le Z<t\). A unit in each family leaves two
scales in each whose product is \(t\). Multiplying two disjoint cross
products from these scales gives \(t^2\), although each is below \(t\).
[Formal equations, primitivity and coordinate gcd](../lean/WholeSquareXiaoHesseFermat.lean)

## Physical denominators and opposite gaps

Set \(D_r=\prod_c d_{rc}\), \(E_c=\prod_r d_{rc}\), and let
\(b_{rc}=\operatorname{den}(g_{rc}/t)\). A prime power allocated to a
physical pivot appears in the denominators at exactly the four arms
in the pivot's row or column. Its two crossed transversals are the
pivot together with the four nonattacking cells. This gives
\[
 b_{rc}=\frac{D_rE_c}{d_{rc}^2},\qquad
 \prod_{r,c} b_{rc}=t^4,\qquad \gcd(D_r,E_c)=d_{rc}.
\]
For distinct columns \(c_1,c_2\) and remaining column \(c_0\),
\(\gcd(b_{r,c_1},b_{r,c_2})=d_{r,c_0}\). The corresponding identity
holds for distinct rows in a column. Thus the original weight roots
can be read from either axis of reduced denominators.

Write \(v_r,h_c\) for the positive cube gaps opposite a physical row
and column respectively. Then
\[
  v_r=D_r^3m_r,\qquad h_c=E_c^3n_c,\qquad
  D_0^3m_0+D_2^3m_2=D_1^3m_1,\qquad
  E_0^3n_0+E_2^3n_2=E_1^3n_1 .
\]
Here \(m_r,n_c\) are positive integers by the weight divisibilities.
For the two remaining rows \(a<b\), the pair
\((g_{bc}/D_r,g_{ac}/D_r)\) lies on \(x^3-y^3=m_r\) and both
coordinates have exact denominator \(d_{rc}\). A prime of \(D_r\)
in column \(c\) sees both roots as units. A prime of \(D_r\) in
either other column sees both roots as multiples of its full power
in \(D_r\). Interchanging rows and columns gives the three pairs on
\(x^3-y^3=n_c\) and the same exact denominators.

These two gap descriptions also share an equality of two sums of
positive integer cubes at every physical pivot. Divide its four
complementary roots by \(d_{rc}\) and write them as \(A,B,C,D\) in
physical row order. Then
\[
 A^3+D^3=B^3+C^3,\qquad
 C^3-A^3=(D_r/d_{rc})^3m_r,\qquad
 B^3-A^3=(E_c/d_{rc})^3n_c.
\]
The scale factors \(D_r/d_{rc}\) and \(E_c/d_{rc}\) are coprime.
When \(d_{rc}=1\), the two normalized opposite-gap pairs are
integral and the same equality applies. These are written consequences of the coordinate gcd and gaps.
[Weight divisibilities](../lean/WholeSquareXiaoHesseWeights.lean)

## Finiteness with seven bounded weights

For either \(k\), allowing two arbitrary weights and bounding the
other seven gives only finitely many \(t\). This uses the shared
denominators to fix two rational marks when the arbitrary weights
lie on a common physical line.

First, the numerator of \(g_{rc}/t\) in lowest terms is
\(d_{rc}r_{c-r,c+r}\), by the coordinate gcd. Thus
\(d_{rc}<b_{rc}\) since \(g_{rc}<t\). If the two arbitrary positions
are nonattacking, each of their denominators is a product of four
bounded weight roots. Both weights are then bounded effectively.
More precisely, if \(J\) is the product of the seven bounded weight
roots, each arbitrary weight root is less than \(J\), so \(t<J^3\).

For two arbitrary positions in the same row \(r\), take the remaining
column \(c_0\). The two entries \(u=g_{ac_0}/t\), \(v=g_{bc_0}/t\) in
the other rows \(a<b\) have bounded reduced denominators by the
physical formula. Their numerators are positive and smaller than
their denominators, so there are finitely many pairs \(u,v\). Fix
one such pair. For either remaining column \(c\), set \(A=g_{ac}/t\),
\(B=g_{bc}/t\), and let \(C\) be the normalized root in row \(r\) on
the transversal through \(A\) and \(v\). Additivity and the common
sum give
\[
 B^3-A^3=v^3-u^3=\delta>0,\qquad
 A^3+C^3=k-v^3=M>0 .
\]
Over \(\overline{\mathbb Q}\), the cube \(w=A^3\) exhibits the smooth
projective model as the degree-27 Kummer cover obtained by adjoining
cube roots of \(w,w+\delta,M-w\). The three classes are independent
by their valuations at \(0,-\delta,M\). The only branch points are
those three and infinity, each with inertia of order \(3\).
Riemann–Hurwitz gives \(2g-2=-54+4\cdot18=18\), so \(g=10\).
Faltings gives finitely many triples \(A,B,C\) for each mark pair
and each \(k\). Applying this to both remaining columns leaves
only the entry in row \(r\), column \(c_0\), which is determined by
the common sum. The column-aligned case uses transposition.
The integer \(t\) is the least common multiple of the nine reduced
denominators, by primitivity of \(g\). Each normalized grid
therefore gives at most one \(t\).
[Genus calculation for the common-decomposition curves](WholeSquareCommonDecompositions.md)

The finiteness for aligned weights uses Faltings and gives no
explicit list. With three or more arbitrary weights, the
denominator formula alone gives no bounded pair of marks. Exclusion
and effective finiteness of the unrestricted high-excess branch
remain open for both \(k=1\) and \(k=2\).
