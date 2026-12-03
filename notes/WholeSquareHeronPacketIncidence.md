# Incidence of the six Heron packets

Fix a positive semi-magic table of nine distinct root cubes. Write
\(D=-J\) for its raw signed Heron invariant and \(d=D/u^6\) for its
reduction at positive root scale \(u\). The ordered mark array has entries
\((X_{rc},W_{rc})\) indexed by retained original row and column pairs.
Its three rows and three columns are the six packets on
\(W^2=X^3+B\), where \(B=16d\). Each packet satisfies
\[
  xy+xz+yz=-B,\qquad x+y>0,\quad x+z>0,\quad y+z>0.
\]
For instance, on a row packet the pair sums are eight times the three
positive reduced pair products of the cube values. Transpose for a
column. These sums also recover the unordered product triple by taking
positive cube roots after division by eight. Thus equality of unordered
ordinate triples would imply equality of shapes in the six-shape theorem.
[Six distinct shapes](WholeSquareHeronSixShapes.md) · [Packet equations](../lean/WholeSquareHeronFixedTwist.lean)

## Intersections and repeated marks

For slots in different original row-pair and column-pair packets, the
omitted original cells have both indices different. The rotation
\((i,j)\mapsto(i+j,i-j)\bmod3\) sends them to cells sharing exactly one
additive axis. On an additive crossing the signed pencil formula is
\[
  W(Y-T)=B-YT,\qquad W^2-B=X^3>0.
\]
The three \(Y\)'s and the three \(T\)'s are separately injective. On either
axis the pencil coordinates are affine functions of distinct cube values
with nonzero coefficient. With \(Y\) fixed, two values of \(T\) giving the
same \(W\) would force \(Y=W\), then \(W^2=B\). With \(T\) fixed, the same
argument would force \(T=-W\). Hence ordinates in slots off both original
axes are different. [Signed pencil dictionary](WholeSquareHeronPencilCoupling.md)

Every row-packet and column-packet pair intersects in **exactly one
ordinate with multiset multiplicity one**, at its crossing slot. A shared
ordinate in any other value would require two off-axis slots. If both
packets contained a second copy of the crossing value, those copies would
also be off both axes. Two parallel packets can share at most one entry
counting multiplicity. Indeed, any shared pair \(x,y\) specifies the third
as \(-(B+xy)/(x+y)\), and the distinct shapes exclude equal bags.

Each ordinate class lies on one line as soon as it repeats. A repeat on a
row forces every other copy to have that row index, since a slot outside
it cannot share both column indices. The same holds for columns. A class
of multiplicity \(t\) labels a star of \(t\) edges in the bipartite
\(K_{3,3}\). A repeated value is positive by the pair-sum inequality. If
\(d>0\), each packet has exactly one negative ordinate, since with all
entries nonnegative the trace would be nonnegative and two negative
entries would break pair-sum positivity. The negative edges form a
perfect matching and have distinct ordinates by off-axis injectivity.

If a line is constant with ordinate \(a>0\), its three positive product
roots agree, forcing \(d=-3t^6\) for some positive rational \(t\). No other
slot can have ordinate \(a\). A horizontal repeat off a constant row
would make two columns share two entries, forcing the same shape. A
vertical repeat below the constant row gives a column \((a,x,x)\).
Its trace equals that of \((a,a,a)\), so \((x-a)(x+3a)=0\), and
\(a+x>0\) forces \(x=a\). The transpose handles a constant column.
There are exactly seven distinct ordinates in this case.

With no constant line, four double classes would occupy four disjoint
pairs of slots. Each line can contain at most one such pair. The
horizontal-vertical split \(3+1\) is impossible because the two rows used
by the vertical pair force the other two columns to share both of their
horizontal classes. Transpose for \(1+3\). For \(2+2\), the two
horizontal pairs must omit different columns, since otherwise two
columns share both horizontal values. The third row and the two holes in
the first two rows must then support the two vertical pairs. Up to
permutation the table is
\[
 \begin{pmatrix}b&a&a\\ c&d'&c\\ b&d'&e\end{pmatrix}.
\]
The four occupied lines give a four-cycle
\(a\mapsto b\mapsto c\mapsto d'\mapsto a\) under
\(F(x)=-(B+x^2)/(2x)\). All repeated entries are positive. If \(0<x<y\)
and \(u=F(x), v=F(y)\) with \(v>0\), the identities
\(x^2+2xu=y^2+2yv=-B\) force \(v<u\). Applying this comparison twice
contradicts the strict order of \(a,c\) in either direction. Thus there
are **at least six distinct ordinates** on every grid, and at least three
are singletons. Three double classes must use both axes. If all three
were horizontal, they would omit different columns. Choose the smallest
repeated ordinate \(a\). Its row is \((a,a,b)\) and the column through
\(b\) is \((b,c,e)\) with \(c,e>a\). Equal traces imply
\((b+a)^2=(b+c)(b+e)\), contradicting pair-sum positivity. Transpose for
three vertical doubles.

## Catalogue transfer and its limit

Let \(F_d\) be a complete finite catalogue of ordered packets on the twist.
From two first-row packets, the existing block decoder reconstructs all
nine entries. Retain the ordered pair only when it reproduces the given
rows, all six reconstructed packets lie in \(F_d\), all six unordered
bags are distinct, and the off-axis inequality holds. Write \(C_d\) for
this filtered set. The map from labelled primitive grids on the twist to
\(C_d\) is injective, so
\[
  \#\mathcal G_d\le |C_d|\le |F_d|(|F_d|-1).
\]
One can equivalently start from unordered shapes, expand their at most six
orders, and use the same test. On a positive twist the negative matching
leaves at most 24 pairs of orders for two given unordered shapes. Each
of up to six orders of the first shape leaves at most four orders of the
second that place the negative entry in a different column. In the
bipartite incidence graph on shapes
an edge is eligible when its intersection has multiplicity one. An ordered
\(K_{3,3}\) with distinct vertices determines its labelled mark array
by its nine edge values. The catalogue filter imposes compatibility of
these row and column reconstructions. The inverse recovers the primitive
roots on physical inputs. Counting compatibility pairs gives a bound
without enumerating all bipartite subgraphs. Summing \(|C_d|\) over any supplied twist set
bounds its total primitive count. An explicit finite cover gives an
explicit height bound by applying the existing grid decoder to the
retained pairs and taking the maximum decoded height. A per-twist packet
count supplies neither the finite twist cover nor the packet coordinates.
[Block reconstruction](WholeSquareHeronTwoPackets.md) · [Grid decoder](../lean/WholeSquareHeronGlobalMenu.lean)

The quadratic exponent is sharp for this incidence test even on positive
distinct semi-magic **real-root** grids with one fixed twist. Take
\(B=-48\) and write \(W=\sqrt{48}\cot\theta\) near \(\pi/3\). The packet
trace equation becomes \(\theta_1+\theta_2+\theta_3=\pi\) in this
neighborhood. For real semi-magic value tables near the all-ones table
with sum fixed at 3, let \(h_{ij}\) be their first-order deviations.
The derivative of the product of two retained values in a column is
\(-h_{ij}\) in the omitted row. Consequently the derivative of
\(\operatorname{traceTerm}_{rc}\) is \(2h_{ij}\) at the omitted cell
\((i,j)\). The derivative of \(D\) vanishes there, since the three product
derivatives sum to zero. Scaling the values by \((-3/D)^{1/4}\) fixes
\(D=-3\) and leaves this derivative unchanged. The resulting angle map
has invertible derivative on the four-dimensional spaces of tables with
fixed line sums, because omission permutes the entries independently on
each axis and the derivative of arccot is nonzero. Its image therefore
contains an open angle neighborhood. It also contains an open box in
the four free angle coordinates with distinct values and distinct
ordinates. Indeed each collision equality has nonzero first-order
difference at the all-ones table, and the complement of the finitely many
corresponding tangent hyperplanes gives a nearby point with no collisions.
Choose angles of the form \(\pi/3+k/T\) in that box and complete the
others by the line sums. There are \(\gg T^4\) labelled arrays in a
catalogue of \(O(T^2)\) packets, as each packet has only two free integers
of size \(O(T)\). These arrays satisfy the full intersection test. The
unresolved rational estimate is a bound for the occupation of the
compatible incidence pairs across the moving sextic classes.

## Moving real twists and cubic-field controls

In additive order take \(V_{ij}=i+1+jn\) for \(i,j=0,1,2\), then rotate
back to original order. For integral \(n\) sufficiently large the entries
and their real cube roots are positive and distinct. In additive order
the nine trace polynomials, with \(p=i+1\), are
\[
  -2n^2+A_p,\qquad 2n^2+2pn+A_p,\qquad 2n^2+4pn+A_p,
  \qquad (A_1,A_2,A_3)=(-1,5,7).
\]
Their coefficients separate all nine ordinates, and
\(D=4n^4-44n^2-72n-23\). This family survives the incidence test for
infinitely many rational sextic classes of the coefficient. For an
irreducible factor of this quartic with multiplicity \(e\), Schur's
theorem gives infinitely many primes dividing its integer values.
Outside the finitely many discriminant, content and resultant primes,
choose a simple zero modulo such a prime and a lift to have valuation
exactly one on the factor. The valuation of \(D\) is then \(e\in[1,4]\),
and the choice of a residue modulo the square of the prime allows
arbitrarily large \(n\). Infinitely many primes occur with nonzero sextic
digits, which excludes a finite class menu for these real grids.

For the archived Euler branch take \(m=1\) and
\(n\equiv-1\pmod{31R}\), where \(R=119505420288\). The established bands
and closures give positive distinct values. The modulo-31 certificate
makes the ninth value a noncube, so adjoining its positive real cube
root gives a cubic field with the other eight roots rational. The values
are homogeneous forms of degree six in \((n,m)\). The trace forms have
degree twelve and the discriminant has degree twenty-four. Their leading
coefficients at \(m=1\) are the values at \((1,0)\). Lean verifies this
single leading vector has all nine traces distinct and nonzero
discriminant. Thus every sufficiently large parameter in the progression
passes the incidence test, with rational ordinates and all roots in the
cubic field. In both families all ordinates are distinct. At a fixed
nonzero \(D\), equality up to positive scaling of two product triples
would force the scale to be one by homogeneity and hence equal ordinate
bags. These controls give no rational-root square.
[Euler progression](WholeSquareRarityEulerDensity.md)

The kernel checks the signed incidence bridge, off-axis and crossing
restrictions, repeat support, the negative matching, the double-mark
comparison, the forbidden four-cycle, the two triple-repeat identities, the finite catalogue
transfer, decoded height bound and both families' polynomial certificates. The double-pair
case reduction, geometric sharpness and asymptotic control arguments are
written above. [Lean](../lean/WholeSquareHeronPacketIncidence.lean) · [Pinned audit](../evidence/WholeSquareHeronPacketIncidence.kernel.log)
