# Joint local packets on one global Heron twist

The tame support of the common Heron coefficient \(D=-J\) is unbounded on the
adelic solutions of the full row and column packet equations, even after imposing
neutral global cubic Selmer classes on all fifteen marks and cubic neutrality of
the complementary norms. The same signed sixth-free representative can pass
every fixed finite depth of cubic descent. A rational grid would also have to
realize the norm elements themselves, with their conjugate differences and
primitive integral coordinates.
[Sextic menu and conductor](WholeSquareHeronSexticMenu.md) · [Packet convention](WholeSquareHeronTransversalIsogeny.md)

## One global coefficient, arbitrary prescribed support

There is a fixed finite set of primes \(F\), including \(2,3\), with the following
property. Choose any finite set \(T\) outside \(F\), digits \(e_p\in\{1,\ldots,5\}\)
and local coefficient classes of these digits at \(p\in T\). There is a negative
signed sixth-free integer
\[
d=-4q\prod_{p\in T}p^{e_p}
\]
with a single auxiliary prime \(q\notin F\cup T\), realizing the prescribed
classes. For each fixed \(N=3^k\), there is an adelic family of tables on this
same \(d\), with the following properties at every place \(v\).

- All nine roots are nonzero and their cubes are distinct, with common sum
  \(S=1\). The roots are positive at the real place and integral and primitive at
  all finite places. They are units outside \(F\).
- The raw invariant is \(D_v=d u_v^6\). The local \(u_v\) is nonzero and is a
  unit at almost every prime and at \(T\cup\{q\}\). The nine rectangles on
  \(E_d:y^2=x^3+16d\) and the six signed packet marks on
  \(E'_d:y^2=x^3-432d\) lie in the images of \([N]\). Their divisions can be
  chosen to satisfy the six packet sums under the dual isogeny and the exact
  row–column sum of the signed marks.
- Put \(A=\prod x_{ij}\), and let \(P_j,R_j\) be the opposite rectangle and
  complementary cross products at an omitted cell \(j\). In the local quadratic
  algebra of \(\sqrt d\), the two norm elements
  \(\alpha_j=(t_j+\sqrt D)/2\) and
  \(\beta_j=(U_j+(S-m_j)\sqrt D)/2\) are cubes. The rational-slot product \(A\)
  is a local cube as well. All these conditions use the same local table for
  the two axes.

The corresponding global classes can all be taken to be zero. In particular
the tame conductor radical of the common fixed model can contain
\(\prod_{p\in T}p\) in its all-unit part. The adeles can vary with \(N\).

## The fixed-sum boundary with cube product

Use the geometrically integral projective Heron boundary on the root fourfold.
In a root pivot chart regard \(S,A\) as functions by dividing the original
sections by the cube and ninth power of the pivot, respectively. On the
normalized boundary, a generic valuation above the all-unit tangency at \(S=0\)
has orders \(v(S)=2,\ v(A)=0\), by the tangent formula for \(J\). Above a
generic single-zero cusp \(w^2=u_0x_{00}^3\), with unit \(u_0\) and nonzero
pivot, the orders are \(v(S)=0,\ v(A)=2\). These private orders make the two
Kummer classes independent over algebraically closed constants. Adjoin a cube
root \(s\) of \(S\) and divide all roots by \(s\). The resulting model has
\(S=1\) and recovers \(s\) as the reciprocal of the normalized pivot. The
product changes by \(s^9\), a cube. Thus the fixed-sum boundary with
\(\rho^3=A\) is geometrically integral, by Kummer theory in its function field.
[Tangency, cusp and geometric integrality](WholeSquareHeronBoundary.md) · [Kummer theory](https://stacks.math.columbia.edu/tag/09I6)

Use its open with all cells nonzero and distinct and a unit value-chart
derivative of \(D\) with \(S\) held fixed. This is nonempty in characteristic
zero by the orthogonal-frame control on the value chart and étaleness of
taking the roots of its nonzero values and product. The smooth open spreads
out, and Lang–Weil gives a point on it over every sufficiently large
\(\mathbb F_p\). Enlarge \(F\) once to include all exceptions. These rational
residue points supply nine actual roots and a cube root of their product.
[Fixed-sum transverse control](WholeSquareHeronBoundary.md#repulsion-and-the-precise-height-gap) · [Lang–Weil](https://doi.org/10.2307/2372655)

## Lifting on the common twists

At \(p\in T\cup\{q\}\), Hensel on the transverse parameter gives \(D=d\)
with \(u_p=1\), lifting all nine unit roots and \(\rho\). Write \(a,b,c\) for the
three paired products of a packet and \(H,N_0\) for its symmetric polynomials,
so \(D=4H^3-3N_0^2\) and \(N_0=s_1H-s_3\). At the boundary, \(H=0\) would
force \(N_0=0\) and contradict \(s_3\ne0\). Thus every marked abscissa on both
curves is a unit. The minimal models at \(p\ge5\) have cuspidal reduction
because \(1\le v_p(d)\le5\). The marks reduce into the nonsingular subgroup.
Here \([3]\) is invertible on the additive residue group and on the formal
pro-\(p\) subgroup, hence all fifteen marks are divisible by \(3^k\).
[Reduction and formal group, Silverman VII.2](https://doi.org/10.1007/978-0-387-09494-6)

In the residue algebra, each component of \(\alpha_j,\beta_j\) has a cube
root already specified by the norm. If \(b^2=P^3\) for units, then
\((b/P)^3=b\). At \(D\equiv0\) apply this with \(b=t_j/2,\ P=P_j\) and
with \(b=U_j/2,\ P=R_j\). Smooth cube Hensel works in every field factor of
the local quadratic algebra, including the ramified case. This also handles a
good prime \(p\notin F\) with \(d\) a unit if one prescribes \(u_p=p\) and
lifts \(D=d u_p^6\). There the marks reduce to the identity: projectively the
normalized coordinates are \([4P_j u:4t_j:u^3]\) and
\([12H u:-36N_0:u^3]\). Their second coordinates are units at \(u=0\) and
their first and third coordinates vanish.

For unit scales at almost every good prime, use the same smooth fixed-sum
chart with \(\rho^3=A\) and the additional equation \(D=d u^6\). Near the
rational point at \(u=0\) this chart is smooth and \(u\) is a local parameter
transverse to the boundary. All fifteen projective maps extend there and
send the boundary point to the respective identities. Pull back \([3^k]\)
along all fifteen maps. Also pull back cube roots of each of the eighteen
norm elements, over the quadratic étale algebra with \(\sqrt d\), and take
restriction of scalars for these covers. Both operations are finite étale
on this open. The identity lifts and the explicit residue cube roots give a
smooth rational point of the resulting cover. Its single geometric component
through this point is Frobenius invariant and meets \(u\ne0\), since the
cover is étale and \(u\) is a local parameter. For fixed \(k\) the presentation
degrees are bounded independently of unit \(d\). Uniform Lang–Weil gives a
point of that component off \(u=0\) at every sufficiently large good prime,
and smooth Hensel lifts it. At any remaining good prime outside \(F\) use the
preceding \(u_p=p\) construction. This use of \(F\) makes the choice of \(d\)
independent of the descent depth.
[Étale multiplication on elliptic curves, Silverman III.4](https://doi.org/10.1007/978-0-387-09494-6) · [Bounded-degree Lang–Weil and spread-out](https://doi.org/10.2307/2372655)

At \(v\in F\) and infinity use the symmetric arc with diagonal values
\(1-2t^6\), off-diagonal \(t^6\), diagonal root \(g\) tending to \(1\) and
off-diagonal root \(t^2\). For \(t\) nonzero and sufficiently small the
cube root \(g\) exists and \(A=(gt^4)^3\). The exact discriminant is
\(D=t^{18}(-4+9t^6)\). Take \(w^6=1-\frac94t^6\) near \(1\), so
\(D=-4(t^3w)^6\). After normalizing to the twist \(-4\), the rectangle marks
with diagonal omission approach \(O\), and the other marks approach the
two-torsion point \((4,0)\). Indeed their products and traces are
\((g^2t^4,t^6(2-5t^6))\) and \((gt^6,t^{12})\), respectively.
For each dual mark \(H/t^4\to3,\ N_0/t^6\to6\), so it approaches \(O\).
Multiplication by odd \(3^k\) fixes two-torsion and its image is open at every
place in characteristic zero.

The arc norm elements divided by \(t^6,t^9\) for \(\alpha\) and by
\(t^{12},t^9\) for \(\beta\), in diagonal and off-diagonal order, approach
\(1,i,1,i\) in the quadratic algebra of \(i=\sqrt{-1}\). In this computation
\(\sqrt D=2i w^3t^9\). The cross traces are
\(2t^{12}(1-3t^6)\) and \(\pm t^{12}(1-3t^6)\). Both limits \(1,i\) are
nonzero cubes, so the elements themselves are cubes sufficiently near the
limit. Perturb the four free value coordinates with \(S=1\) to separate all
nine values. All local conditions persist by openness, including positivity
at infinity and integrality with unit diagonal roots at finite places.

Choose \(q\) by the Chinese remainder theorem and Dirichlet so that
\(d/(-4)\) is a unit sixth power at all primes in \(F\). This imposes open
congruence conditions on a unit. At \(p\in T\), fix the residue of the unit
part of \(d\) modulo \(p\), which suffices for its local sixth class. These
congruences on \(q\) are independent and coprime to the combined modulus.
The arc transports to \(d\) by changing \(u_v\) by a sixth-root ratio and
using the twist isomorphism. The real ratio \(d/(-4)\) is positive.

For the simultaneous divisions, write the relations on \(Z\in E_d^9\) and
\(Y\in (E'_d)^6\) as row and column sums of \(Z\) equal to the negatives of
the dual images of \(Y\), with the sums of \(Y\) on the two axes equal.
Choose the northwest four \(Z\) and any five \(Y\) as free coordinates.
The parity determines the last \(Y\), and the margins determine the other
five \(Z\). Equality of total margins gives the final column equation.
This identifies the group of related tuples with \(E_d^4\times(E'_d)^5\).
Divide the free coordinates locally and fill the remaining coordinates by
these group formulas. Multiplication by \(3^k\) commutes with the formulas.
[Packet relations and signs](WholeSquareHeronTransversalIsogeny.md#exact-parity-and-marked-rank)

The common sum can also be fixed at an arbitrarily large integral value
for the local and Selmer claims. Choose a large prime
\(\ell\equiv2\bmod3\) outside \(F\), restrict \(T\) to avoid \(\ell\),
put \(S=\ell^3\) and include \(\ell^3\) in the coefficient \(d\),
enforcing one additional congruence on \(q\). At every other place scale
the \(S=1\) roots by \(\ell\). At \(\ell\), set the four northwest values to
one, with the other five determined by \(S\). Their residues are the unit
rank-one table with rows \((1,1,-2),(1,1,-2),(-2,-2,4)\).
All entries lift to unit roots since cubing is bijective on
\(\mathbb F_\ell^\times\). The tangent formula with minor zero gives
\(D/\ell^3\equiv-16\bmod\ell\). Prescribe that unit residue in the extra
congruence so \(D/d\) is a sixth power. The marks again lie in the
nonsingular subgroup. The quadratic algebra is ramified, and the valuations
in it of \(\alpha_j,\beta_j\) are \(0,3\), by their norms \(P_j^3,S R_j^3\).
Both are cubes because cubing is invertible on the local units; the same
holds for \(A\). A small fixed-sum perturbation separates the nine values.
[Tangent formula](WholeSquareHeronBoundary.md#poles-and-cancellation-after-primitive-normalization) · [Complementary norm](WholeSquareHeronSexticMenu.md#complementary-five-root-norm)

## Global reciprocity and the remaining integral constraint

The axial reciprocity matrix imposes local equations on a *single* global
vector, so independent local solubility by itself would miss its coupling.
In the construction above the fifteen local Kummer images agree with the
localizations of the **same zero global vector**, at every finite level.
Both quadratic norm factors are local cubes on every rectangle. Their cubic
Hilbert symbols against any other slot vanish separately, including after
adjoining \(\mu_3\). Thus a constraint expressed only in the displayed
power classes, these pairings and the packet linear equations admits this
neutral system on twists containing arbitrarily many fresh primes. The
fixed-depth images also do not detect the rational nontorsion of the marks.
[Axial reciprocity matrix](WholeSquareSexticReciprocityMatrix.md) · [Limits of finite Kummer images](WholeSquareSelmerIncidence.md#the-unproved-global-step) · [Local Tate pairing](https://people.maths.ox.ac.uk/flynn/arts/art32.pdf)

The unitary descent gives exact weighted Hermitian lifts and forces the
rectangle product norms. A standard rational unitary lift would impose
entrywise equality of norm classes, an extra condition whose necessity for
full cube grids remains open. The construction here imposes the rectangle
and cross norms and their exact reciprocal identities. The all-unit primes
have trivial valuations in the first isogeny descent of the rectangles,
consistent with the existing restriction on its split-prime charges.
[Unitary descent and scope](WholeSquareUnitaryDescent.md) · [Split-prime charges and class groups](WholeSquareUnitaryMordellLedger.md#prime-support-and-the-role-of-the-quadratic-class-group)

For the \(S=1\) construction the local fractional ideal profiles of the norm
elements can even be chosen principal and cubical simultaneously. Outside
\(F\) they are units by the norm identities. At finite places in \(F\) the
arc gives the orders of the rational powers of \(t\) listed above, in both
quadratic components if split. Choose positive integers \(h_p\) sufficiently
large for the arc and put \(L=\prod_{p\in F}p^{h_p}\). The resulting fractional
ideals in \(K=\mathbb Q(\sqrt d)\) are \((L^6),(L^9)\) for \(\alpha\) and
\((L^{12}),(L^9)\) for \(\beta\), according to the omitted cell. The global
ideal class equalities and their cube-root ideal classes are therefore
neutral for these profiles.

An actual diagonal norm element with those \(\alpha\) ideals is impossible.
More generally in an imaginary quadratic \(K\ne\mathbb Q(i),\mathbb Q(\sqrt{-3})\),
if \((\alpha_j)=(\overline{\alpha_j})\), then
\(\alpha_j/\overline{\alpha_j}\) is a global unit, hence is \(1\) or \(-1\).
The first contradicts their nonzero difference \(\sqrt D\), and the second
their nonzero sum \(t_j\). For rational nonzero roots,
\(t_j\ne0\) by exponent-three Fermat on the three two-root products. Thus
every rectangle of an actual grid in this branch requires some split prime
dividing its product (for integral roots) at which the two ideal orders are
unequal. The auxiliary digit-one prime makes the example fields
nonexceptional. This identifies a global unit constraint beyond the ideal
class equalities. It concerns a prime in the moving root product, while all
the prescribed fresh conductor primes in \(T\) have unit roots. It provides
no upper bound on the number or size of those conductor primes.

The unit obstruction excludes diagonal lifts with the chosen symmetric
ideal profiles. Other profiles on the same twists remain open.
There is a separate scale obstruction: every finite \(u_p\) can be integral
while the positive real table has \(|D_\infty|\le4S^4\) and hence
\(|u_\infty|<1\) whenever \(|d|>4S^4\). These adeles exist with \(S\) fixed
even above this threshold. A single nonzero rational scale with those
integrality and real conditions would be an integer of absolute value
less than one. The local \(u_v\), norm elements and marked coordinates
can all vary in the construction. A full grid requires one primitive
integer table and one common scale, including the conjugate differences
and the identities on the coordinates themselves. The tame-support bound
for those diagonal grids remains open. An upper bound for the sextic
representative would still leave the exact factor \(u^6\) in \(D\).
[Recovery on rational marks](WholeSquareUnitaryMordellLedger.md#recovery-and-height-scope) · [Finite-menu implication](WholeSquareHeronSexticMenu.md#exact-menu-and-the-height-distinction)

## Verification scope

Lean checks the arc, its sums, discriminant, product, all rectangle formulas,
the packet and cross formulas, the leading norm factorizations, the
projective coordinates, the residue cube-root identity, the unit dual
abscissa criterion, the last margin equation, and the sign contradiction
for conjugate norms. The boundary valuations and Kummer independence,
uniform point counts, local lifting, class-field and Selmer interpretation,
and global ideal-unit argument are written proofs using the stated inputs.
[Lean](../lean/WholeSquareHeronJointSelmer.lean) · [Pinned axiom audit and exact source SHA-256](../evidence/WholeSquareHeronJointSelmer.kernel.log)
