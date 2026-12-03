# Large Heron twists with marked rank two

Put \(E:y^2=x^3+16\), \(K_0=\mathbb Q(\zeta_3)\), and let \(V^\circ\subset E^9\)
be the exact normalized image on the nonzero root chart. This includes
all six packet equations and the rational inverse to the original root
grid. Each packet equation is \(y_1y_2+y_1y_3+y_2y_3=-16\), and the open
chart has all nine abscissae finite and nonzero. We use the closure only
for taking limits and normalize each curve before counting its branches.
The physical primitive grids are the positive distinct rational grids
in this chart. [Exact image and inverse](WholeSquareHeronAbelOrbit.md)

## A finite family of translated surfaces

Fix \(\epsilon>0\), and let \(Z\) be the largest primitive root and \(d\)
the signed sixth-power-free Heron representative. When \(|d|\ge Z^\epsilon\),
the nine marks have maximum Néron–Tate height \(B<2\log Z+2\) and the
least nontorsion height on \(y^2=x^3+16d\) is \(\mu>(\log |d|)/36-2\).
For \(L=\log Z\ge\max(2,144/\epsilon)\) this gives \(B\le3L\) and
\(\mu>\epsilon L/72\). We use the explicit height comparison on the
fixed curve and Voutier–Yabuta's lower bound as in the cyclic-packet
case. [Height bounds and cyclic-packet cutoff](WholeSquareHeronCyclicPacket.md)

For marked rank two take two independent marks in the lattice generated
by all nine modulo rational torsion. A disk of radius \(\sqrt\mu/2\) embeds
in its flat torus, so the covolume is at least \(\pi\mu/4\). Cramer's rule
writes the nine lattice vectors as \((n_i P+m_i Q)/k\) for a common positive
pivot determinant \(k\), with \(k,|n_i|,|m_i|\le4B/(\pi\mu)<288/\epsilon\) by Hadamard.
Rational torsion is killed by six. After normalization to \(E\), choose
\(k\)-division points of \(P,Q\). The tuple lies on a surface
\[
        A+T=\{([n_i]U+[m_i]V+T_i)_{i=1}^{9}:U,V\in E\},
        \qquad T_i\in E[6k].
\]
This gives the finite family without requiring the two division points
to be defined over the normalization field. Galois descent below uses
the image tuple, of degree at most six. [Rational torsion bound](WholeSquareHeronTransversalIsogeny.md)

## Dimension and the polar test

A positive-dimensional abelian translate contained in the full matching
locus through the open would have a positive-dimensional image in at
least one packet. This contradicts the elliptic-coset exclusion on the
open of that packet. In particular \((A+T)\cap V^\circ\) has dimension at
most one. A remaining curve cannot have genus zero, since an abelian
variety contains no rational curves, or genus one, since a morphism from
an elliptic curve to an abelian variety is a translated homomorphism.
If a packet has slope rank one, the curve projects to a point in that
packet, since its full elliptic image would be excluded. The fibre in a
surface is a union of elliptic translates, so this also excludes a curve.
Hence every nonconstant packet on a remaining curve has slope rank two.
For a packet with all slopes zero the tuple is constant torsion, which
cannot occur at an actual rational physical grid because the packet sum
is nontorsion. [Coset exclusion](WholeSquareHeronFixedTwist.md) · [Nontorsion packet sums](WholeSquareHeronTransversalIsogeny.md)

Let \(L_i(v)=n_i v_1+m_i v_2\) be the linear forms on the tangent space
of the surface, using its local isogeny from \(E^2\). At a branch of a
curve \(C\) in the matching locus, lift locally to the product formal
logarithm and write its first nonzero vector as \(v t^s\). The pullbacks
of the marks are analytic in that logarithm, so their first log readings
are \(L_i(v)t^s\). Since some mark varies on \(C\), its map to the proper
curve \(E\) hits the origin. At any such branch record the set of marks
at the origin as poles of their ordinates.

1. No packet has exactly two poles. If their orders are \(u,w>0\), the
   product of the two pole terms uniquely has order \(-(u+w)\). Thus
   the nonempty pole footprint is a partial matching, one full line,
   a full row-column cross, or all nine slots. To see the classification,
   if a full row has any pole outside it, the column containing that
   pole must also be full. Any further pole outside the cross would
   force two full rows or columns and hence the whole array.
2. In a three-pole packet the initial vector satisfies
   \(\sum_i L_i(v)^3=0\). If all three readings are nonzero, the leading
   ordinate coefficients in order \(-3s\) are \(-L_i(v)^{-3}\), so the
   trace identity gives the claimed sum on multiplying by their
   product of cubes. If exactly one reading vanishes, its pole order
   is higher. The two products with this higher pole force the sum of
   the other inverse cubes to vanish. If two readings vanish, the two
   higher poles give a unique leading term, which is impossible. The
   three forms have rank two, so they cannot all kill \(v\).
3. For exactly one pole, write \(L_1\) for the pole form and \(e>0\) for
   the log order of that mark. Let \(u,w\) be the local logs of the
   other two marks at their finite values. At the pole the two finite
   ordinates are opposite, and their abscissae have equal cubes. The
   trace equation forces the sum of their ordinates to vanish to order
   at least \(3e\). If their abscissae are nonzero, a cube-root CM phase
   \(\rho\) gives \(P_2=-[\rho]P_3\) at the point. In logs the sum of
   ordinates is a unit times \(u+\rho w\), since \(y'=3x^2\ne0\).

   At zero abscissae the finite marks are \((0,4),(0,-4)\), in either
   order. At a point \((0,b)\) the ordinate has series \(b+F(u^3)\),
   \(F'(0)=64\), by the order-three CM symmetry and the invariant
   derivatives. Negation gives the companion series at \((0,-b)\).
   Their sum is a unit times \(u^3+w^3\), and the numerator
   \(16+y_2y_3\) has order at least \(3m\), where
   \(m=\min(\operatorname{ord}u,\operatorname{ord}w)>0\). If both logs
   are constant, the curve misses the nonzero-abscissa open. Otherwise
   the sum has order at least \(3e+3m\). Consequently one phase factor
   \(u+\rho w\) has order at least \(3e+m\), because two of the three
   factors have order \(m\). This also holds with infinite vanishing
   order if the phase factor is identically zero on the germ.

   In either case the form \(L_2+\rho L_3\) is independent of \(L_1\).
   A nonzero proportional form would have log order \(e\). A zero form
   would give \(P_2=-[\rho]P_3\) identically on the translated surface,
   using their values at the pole. Along \(C\) the trace equation would
   then force \(y_2^2=16\) and \(x_2=0\). Thus the transverse form gives
   the necessary tangent equation \((L_2+\rho L_3)(v)=0\).

This is a finite **matrix-only exclusion test**, uniform in the torsion
translation. For each nonempty footprint retain only its possible phases
and the resulting equations on \([v_1:v_2]\in\mathbb P^1\). If all these
systems are inconsistent, the matching locus on that surface is finite.
The 49 nonempty footprints use at most six phase choices of three
values each. On the finite loci the exact inverse gives a computable
primitive root bound by algebraic elimination for supplied rational
\(\epsilon\). This is an elimination criterion for coefficient matrices.
In a partial matching the same pole gives one transverse form on each
axis. A lone full line or a cross supplies at least two such forms in
separate perpendicular lines. For the whole array there are in
particular two binary cubics from disjoint rows. In the first cases the
necessary determinants are nonzero polynomials in the matrix entries
for every phase choice, since the two forms involve disjoint slope
variables. In the last case the resultant of the two cubics is a
nonzero polynomial, as seen by specializing the two triples of forms
to copies of \(v_1\) and of \(v_2\), respectively. Thus the test excludes
curves for a nonempty Zariski-open set of matrices. This conclusion is
geometric and does not assert that every bounded physical matrix lies
in that open.

Every pole branch on a remaining curve lies over a bounded torsion
point of the source surface. If a line has three poles, two independent
forms in it give two torsion readings. Otherwise a one-pole line gives
both \(P_1=O\) and \(P_2+[\rho]P_3=O\) at the point, with independent
forms as above. If the translations are killed by \(m_0\) and the
CM determinant is \(\Delta\ne0\), the two source coordinates are killed
by \(m_0 N_{K_0/\mathbb Q}(\Delta)\), by the adjugate and the conjugate
CM endomorphism. If all integer slopes have size at most \(M\), the norm
is at most \(16 M^4\). The branches may still have high contact or share
one torsion image. This support statement alone gives no genus bound
for a quotient or restriction to a fixed finite set of rational primes.

## The quotient required by a single rational twist

Take a fixed number field \(K\supset K_0\) defining all geometric
components of the finite family, with its torsion translations. The
family is invariant under the diagonal \(\mu_6\), which commutes with
the integer slope maps. Discard the finitely many isolated points,
singular points, and intersections of distinct curve components from
this discussion. For a common normalized tuple \(P\) on \(C\) the action
for every \(\sigma\in\operatorname{Gal}(\overline K/K)\) is the same
CM scalar in all nine coordinates, with scalar given by
\(\sigma(\delta)/\delta\), where \(\delta^6=d\). Since \(C\) is defined
over \(K\), that scalar must preserve \(C\) setwise. Let \(H\le\mu_6\)
be this character image. The point on the normal curve quotient
\(C/H\) below \(P\) is \(K\)-rational. Its fibre is finite, and the nine
root ratios recovered from the chart are invariant under the same
common action. Thus every such component with \(g(C/H)\ge2\) supplies
only finitely many primitive grids by Faltings. This includes \(H=1\)
because \(g(C)\ge2\). The other possible character orders are \(2,3,6\).
If a scalar \(\eta\in H\) stabilizes \(C\), its translated surface also
stays fixed, since the two translates of the same subgroup meet.
Thus \((\eta-1)T\in A\). For a primitive sixth root, \(\eta-1\) is a CM
unit, so full sextic characters occur only on the unshifted subgroup.
Testing just for arbitrary points of degree at most six would discard
this common-character restriction. For example geometric gonality
\(>12\) is sufficient to prove finite bounded-degree points by Frey's
criterion, but the genus test can apply to the particular quotient even
when the original curve has small gonality. [Normalization and common action](WholeSquareHeronAbelOrbit.md) · [Frey, Curves with infinitely many points of fixed degree](https://link.springer.com/article/10.1007/BF02758637)

Write \(R_H=\sum_{\eta\in H,\ \eta\ne1}\#\operatorname{Fix}_C(\eta)\),
counting on the smooth normalization. Riemann–Hurwitz gives a convenient
sufficient test \(R_H<2g(C)-2\). If the curve is smooth in the translated
surface, fixed-point sets on that surface are empty or torsors under
the scalar kernels. Their sizes are at most \(16\) for inversion, \(9\)
for either order-three unit and \(1\) for either primitive order-six
unit. Indeed the norms of \(\eta-1\) are \(4,3,1\), respectively, and the
kernel size on an abelian surface is the square of the norm. These give
sufficient genera \(10,11,20\) for the three orders. At singularities it
is necessary to count branches rather than just distinct ambient fixed
points. The exact unresolved rank-two locus consists of curves on the
matrices surviving the polar test, meeting the physical open, with an
admissible nontrivial common character and quotient of genus at most
one. One can test each such algebraic locus by explicit curve and
quotient calculation for a supplied matrix menu. The remaining
uniform exclusion or arithmetic finiteness on those quotients is open.

There is a corresponding tame-prime filter. Outside a fixed finite set
of rational primes, choose a place over \(p>3\) with good models for the
curve and action and with \(K/\mathbb Q\) unramified. At this place the
Kummer extension \(K(\delta)/K\) with \(\delta^6=d\) has inertia of order
\(6/\gcd(6,\nu_p(d))\). The sixth root of a unit is unramified, so the
order comes from the uniformizer factor. The corresponding diagonal
scalar fixes the reduction of the normalized tuple on the smooth proper
curve, since inertia acts trivially on the residue field. If that scalar
has no fixed point on the characteristic-zero curve, its fixed scheme
on the proper model is empty away from finitely many places. Thus that
type of nonzero sextic digit is confined to a fixed finite set for this
component. In particular a digit \(1\) or \(5\) at a good prime requires
an order-six fixed branch above the all-origin tuple. If the six
three-pole binary cubics have no common projective root, the curve has
no such branch. For inversion, every finite coordinate at a fixed point
has ordinate zero, so every line must contain a pole. Its footprint is
then a perfect matching, a full cross or the whole array. These filters
still allow infinitely many possible supports in the orders with fixed
branches.

## Higher ranks and anomalous intersections

For a rank-\(r\) ambient translate and a chosen ordering of packets, let
\(s_j\) be the rank of the slopes in the first \(j\) packets and put
\(\Delta_j=s_j-s_{j-1}\). Over a fixed earlier packet image, the new
packet sees finitely many translated subgroup images of dimension
\(\Delta_j\). When \(\Delta_j>0\), the packet equation cuts each such
image properly at its nonzero-abscissa locus. Successive projection
therefore bounds the dimension of the full matching locus by
\(r-\#\{j:\Delta_j>0\}\) once the accumulated slopes span all \(r\).
One can optimize the order and apply the curve descent whenever this
gives dimension one. In larger dimensions the one-pole proof still
imposes two independent torsion readings, giving translated loci of
codimension two at such boundary points.

The torsion-anomalous viewpoint recognizes that a curve in the
intersection of a fourfold in \(E^9\) with a translated surface is
above the expected dimension. For an actual point of full marked rank
two in such a surface, one cannot apply an isolated torsion-anomalous
point height bound to the entire positive-dimensional component.
Finiteness of maximal anomalous components would leave the arithmetic
of each surviving curve, which is the role of the common-character
quotient above. [Checcoli–Veneziano–Viada, On the Explicit Torsion Anomalous Conjecture](https://arxiv.org/abs/1605.04801)

Lean checks the footprint classification, local power-series coefficient
and divisibility implications, tangent determinant, torsion adjugate,
coefficient cutoff, dimension arithmetic, scalar unit, component
stabilizer and Riemann–Hurwitz thresholds.
The production of the germs, curve dimension and normalization, generic
resultant argument, and Galois, tame-prime and Faltings transfers are
written proofs.
[Lean](../lean/WholeSquareHeronRankTwoMatching.lean) · [Pinned audit](../evidence/WholeSquareHeronRankTwoMatching.kernel.log)
