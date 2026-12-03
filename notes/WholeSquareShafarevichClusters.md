# A local obstruction for six moving branch marks

Write \(P_i-Q_j=g_{ij}^3\). A weighted cover here means the cyclic
triple cover obtained by assigning a residue \(w\in\{0,1,2\}\) to
each mark. Weight zero omits the mark. A projective weighting has
total weight zero modulo three. If the total is nonzero, include
infinity with the complementary weight. A scalar twist is allowed.

Both principal covers are genus four. The quotient radicand has
weights \(1,1,1,2,2,2\), and the product radicand has all six weights
one. Their polarized Jacobian moduli have finite fibres on the
six-mark configuration space. Indeed a given smooth curve of genus
four has finitely many possible order-three deck groups, and the
quotient by any such group recovers its projective branch set. Mark
ordering adds a finite choice and Torelli recovers the curve from
its principally polarized Jacobian. This is a geometric moduli
statement about the full Jacobians.

## Tame reduction and the potentially good part

At a prime other than 3, use the stable tree of the active marked
line over a sufficiently large extension. An edge has charge equal
to the sum of the weights on one side, with the opposite charge on
the other side. The normalized cover has three geometric attaching
points over a zero-charge node and one over each nonzero-charge
node. At a trivalent vertex the incident charges sum to zero.
Three nonzero charges must all be 1 or all be 2, giving an elliptic
component of \(j=0\). Two nonzero charges give a rational component.
With zero nonzero charges there are three rational components.
These rules follow from tame Kummer inertia at the branches and
nodes and Riemann–Hurwitz on each normalized component. The
abelian part of the semistable Jacobian is the product of the
component Jacobians, and the toric rank is the first Betti number
of the dual graph. In particular with \(m\) active marks and \(r\)
elliptic components in a trivalent model it is \(m-2-r\).
[Analogous normalized braid and tails](WholeSquareScalarMixedTower.md#the-pole-of-the-nine-root-family) · [Néron Models, §9.2](https://doi.org/10.1007/978-3-642-51438-8)

At a split prime \(p\equiv1\bmod3\), if all elliptic components
have the same charge \(1\), or all have charge \(2\), **every
potentially good quotient is geometrically isogenous to a power of
the fixed Fermat elliptic curve**. This is stronger than the failure
of good reduction of the full Jacobian.

Embed a potentially good quotient up to isogeny by Poincaré
reducibility. The sum of its three deck translates is a deck-stable
potentially good abelian subvariety \(B\), since it is an image of
the product of the translates. Use a deck-invariant polarization
to split this inclusion up to isogeny. After finite extension the
reduction of \(B\) is then an equivariant isogeny factor of the
abelian part of the semistable Jacobian. The relation
\(1+\rho+\rho^2=0\) holds because the base has genus zero. The
two eigenspace dimensions of \(\operatorname{Lie} B\) are
constant across good reduction, as \(1/3\) and the two distinct
cube roots of unity give integral idempotents. To compare the
signature across the reduction isogeny, use the splitting
\(\mathbb Z_p[\zeta_3]\simeq\mathbb Z_p\times\mathbb Z_p\).
The two eigenspace dimensions are dimensions of the two direct
factors of the \(p\)-divisible group, and are invariant under
equivariant isogeny even at degrees divisible by \(p\).
This use of split primes avoids identifying inert reductions
of opposite CM types via their Lie spaces. On a triple of charge 1
the differential
\(dx/y^2\) has character \(\zeta_3\). Charge 2 reverses that character
by replacing the radical by its complementary one. Thus \(B\) has
pure signature. Over \(\mathbb C\), an abelian variety of pure
signature has an Eisenstein lattice of rank \(\dim B\). The
Eisenstein integers are a PID, and the generators are linearly
independent over \(\mathbb C\) because they span a full real lattice
together with their Eisenstein multiples. This identifies the
unpolarized variety with a product of the \(j=0\) elliptic curve.
The original quotient therefore lies in the same fixed geometric
isogeny class. This argument also handles quotients without
a specified deck action.

A fixed algebraic family of such quotients cannot carry positive
dimensional nonisotrivial moduli through that CM isogeny class.
For fixed degree and polarization data the possible polarizations
are discrete, and the isogeny class itself is countable over
\(\mathbb C\). A rectangle cross-ratio is nonconstant on each
open box of marks, as is already seen by moving one row mark while
fixing the other three. This fixed CM class therefore supplies no
control of the moving rectangle ratios on the local boxes. A scalar twist and a finite change of local field
cannot remove a positive geometric toric rank or change this
conclusion about the potentially good part.

## One exact local table for both principal covers

At any prime \(p\), take \(s=p^{3h}\), \(h\ge1\), and use
\[
 P=(0,1,s),\qquad Q=(s^2,1+s^2+s^3,1+s).
\]
The two local triple clusters are \(\{P_0,Q_0,P_2\}\) and
\(\{P_1,Q_1,Q_2\}\). Their inner cherries are
\(\{P_0,Q_0\}\) and \(\{P_1,Q_1\}\). The triple depths are \(3h\),
the cherry depths \(6h\), and the separation between the triples
has depth zero. Every difference has the form
\(\pm s^d(1+s u)\) with \(u\in\mathbb Z_p\).
For \(b=p^h\), the nonintegral-base Hensel lemma applied to
\(b^{-3}+u\) gives a cube root of \(1+b^3u\) after rescaling by \(b\).
It applies at 3 too. Hence every cell is an exact cube in
\(\mathbb Q_p\), and the nine roots are additive after cubing.
There is a unit cell. The \(s^3\) term separates the nine cubed
values, whose increasing order as integers is
\((01),(11),(21),(00),(10),(20),(02),(12),(22)\).

At a tame prime the common path has three internal edges. For the
quotient radicand the two cherries have zero charge and the middle
edge has nonzero charge. All four components are rational, so its
Jacobian is totally degenerate, with toric rank four. For the
product radicand the two cherry edges have nonzero charge and the
middle edge has zero charge. The two elliptic vertices have the
same deck character. The toric rank is two. At a split prime every
potentially good quotient belongs to the fixed CM isogeny class
by the preceding argument. [Exact local lifts and edge/vertex certificate](../lean/WholeSquareShafarevichClusters.lean)

## Moving depths, all weights and the scope of the obstruction

For actual additive cubes, a mixed cluster with both physical
colors has depth divisible by three. There is a cross-color pair
in distinct immediate children of that cluster, and its valuation
is the depth. The depth of a monochrome cluster is unrestricted by
this argument. For example take \(P_i=1+p^3 f_i\) and
\(Q_j=p^3 h_j\), with arbitrary integral local \(f_i,h_j\).
All nine differences are in the same local cube ball and the
internal depths of the two colors can be chosen independently.
A parent and child can thus have depths in different residue
classes modulo three. These length constraints do not determine
the charge at a node. A mixed pair is neutral for the quotient
cover and ramified for the all-one cover. A monochrome triple is
neutral for both. The torus in the preceding table occurs even
when all depths are multiples of three.

Any desired trivalent tree has a realization of the same kind.
Insert a root in an edge, label its successive binary splits by
bits, and pad the leaf words
to equal length, and evaluate the word \((e_0,\dots,e_\ell)\) as
\(\sum e_i s^i\). Distinct words with first different digit \(d\)
differ by \(\pm s^d(1+s u)\). Thus **every pair** of marks is a
local cube difference. Perturbing at the next digit preserves
the exact cubes and depths. This makes the conditions open and
allows different trees at distinct prescribed primes by the
Chinese remainder theorem. One can choose the resulting integer
marks in the positive, distinct real chamber by adding multiples
of the product of the local moduli. This still supplies local
cubes only at the specified places.

For the whole menu of six-point projective weightings four split
primes suffice, chosen outside any prescribed finite set. Use the common
path above at the first prime and the three stars of cherries
\[
       \{P_i,Q_{i+k}\},\qquad i\in\mathbb Z/3,\quad k=0,1,2,
\]
at the other three. For every total-zero weighting with at least
four active marks, one of these four trees has positive toric rank
and all its elliptic vertices of the same charge. This statement
is checked by a finite Lean certificate. In the full-support
balanced case the three cyclic matchings cover all possible
three-three sign splits by matching each plus to a minus in at
least one matching. For five active leaves the unique minority
can be paired with an active majority. For four active leaves
the induced quartet splits include at least two distinct ones,
one of which pairs opposite signs. The common path handles the
all-equal full-support cases.

A single tame tree cannot give this obstruction for every
projective weighting. A star of cherries admits the all-one
weighting with all three edges ramified. A path admits weights
\(1,1\) on the first cherry and \(2,2\) on the other, with
opposite singleton weights beside them. Again every edge is
ramified, giving compact type. Refining a nontrivalent tree and
using the corresponding assignment gives the same conclusion
on the original edges. For only the two principal covers,
the single local table above suffices. For arbitrary projective
weights the four-prime version handles adaptive choices of the
weights on the same integer marks.

For a finite menu that also uses infinity, a per-weight tree
suffices. Pair opposite active charges and group the remaining
charges into triples of one sign, possible since the total
charge is zero. Use these neutral groups as tails. Opposite
pairs contribute only rational components, and all triple
tails contribute elliptic components of the same character.
The toric rank is positive for at least four active marks. Use a
fresh split prime for each tree. Three active marks give the
constant \(j=0\) elliptic
curve and smaller active sets have genus zero. With an active
infinite mark, first code it as a seventh finite auxiliary
mark. Send it to infinity by \(x\mapsto1/(x-c)\).
All cross differences remain cubes, since the new difference
is the negative of the old one divided by the product of two
other cube differences. The affine rational marks after this
change give open local conditions, to which weak approximation
applies jointly. The same obstruction applies to non-CM
simple quotients of abelian exponent-three covers built from
these branch marks by decomposing the Jacobian into its cyclic
character factors up to isogeny.

At 3 the exact cube constructions remain valid. The tame
node and character calculation is used solely at primes other
than 3. Including 3 in a fixed exceptional set leaves all the
obstructions intact. Finite mod-3 representations cannot
replace the geometric toric test. For example an infinite
unipotent monodromy action can reduce to the identity mod 3.
Nor do pointwise fields of potential good reduction give
good reduction over one common global field. The split places
are available outside every finite set. If \(N>0\) is its prime
product, any prime divisor of \((3N)^2+3N+1\) is outside the set
and gives \(3N\) order three modulo that prime.

## Relation to the earlier bounds

The fixed-profile auxiliary cover holds five marks fixed.
Away from its profile-dependent bad places only one collision
can occur, of two equal weights and with compact type. The
six moving marks allow both a neutral triple split and neutral
opposite-weight cherries at arbitrary fresh primes. The scalar
mixed tower likewise obtains its support with a fixed scalar
parameter and leaves ramified axial directions. The local
configurations here use no fixed parameter and retain all
nine cubic equations over the specified completions.
[Fixed-profile construction](WholeSquareEffectiveDefectProfile.md#modular-and-effective-shafarevich-routes) · [Scalar mixed tower](WholeSquareScalarMixedTower.md)

The result rules out obtaining a nonisotrivial potentially
good Jacobian quotient with a fixed exceptional set from just
the stated local cube equations and these cover menus. It
does not assert that the locally admissible configurations
lift to nine rational cubes. A successful global version
would need to exclude such simultaneous reduction patterns
using an additional rational constraint, or use a different
moduli construction. The menu here concerns cubic characters and
exponent-three Kummer covers of the specified marked line.

## Verification

Lean gives the exact cube lifts at every prime, the stability
of contacts under perturbation, the monochrome control,
the arithmetic branch counts, fresh split primes and the four-tree
coverage.
The tame admissible-cover, semistable Jacobian, Lie signature,
Torelli and weak approximation arguments are written geometry
or standard external inputs.
[Lean](../lean/WholeSquareShafarevichClusters.lean) · [Pinned audit](../evidence/WholeSquareShafarevichClusters.kernel.log)
