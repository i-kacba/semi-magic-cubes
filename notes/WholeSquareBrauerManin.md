# Brauer–Manin tests on the projective root fourfold

Let \(V\subset\mathbb P^8\) be the four-cubic complete intersection
of additive cube grids. Let \(Y\to V\) be a smooth projective
resolution that is an isomorphism over the smooth locus. Write
\(U_0\) for the open of nonzero coordinates and \(U\subset U_0\) for
the further open of pairwise distinct coordinates. Both opens
are smooth. At infinity use the positive chamber, with distinct
coordinates. Every positive rational grid lies in \(U\) at every
place. [Singularity and local-solubility records](translated_pencil_review.md) · [Earlier finite-family result](WholeSquareJointReciprocity.md)

## Primitive local integrality

For a nonzero projective tuple over \(\mathbb Q_p\), divide through
by a coordinate of minimum finite valuation. All coordinates
are then in \(\mathbb Z_p\) and the chosen coordinate is one.
This is exactly primitive local integral representability.
The scaling preserves the homogeneous cube identities. On an
open restricted-product adele one can even use a common rational
scale on the pivot-one affine tuples, by taking a product of
prime powers to cancel the finitely supported minimum valuations.
The pivot-one ratios can have denominators at the finite primes
where the pivot of an integral representative is a nonunit.

The integral *open model* of \(U\) additionally inverts all
coordinates and all their differences. Integral points of this
model have distinct nonzero **reductions**. Such integrality is
only required at almost all primes for open adeles. Requiring
it at every prime would exclude all tuples already modulo two
and is not a necessary condition on rational grids.
[Local normalization](../lean/WholeSquareBrauerManin.lean#L12) · [Common rational scale](../lean/WholeSquareJointReciprocityPrimitive.lean) · [Simultaneous local roots](../lean/SimultaneousLocal.lean)

## The full unramified group

The diagonal all-ones grid is a smooth rational point \(P\) of
\(V\) and lifts to \(Y(\mathbb Q)\). In the pivot-one chart the
positive real cube arrays form a convex region in the affine
additive value space. For any positive additive real root grid
\(g\), use the cube values \((1-t)+t g_{ij}^3\), \(0\le t\le1\).
Taking positive cube roots gives a continuous path in \(U_0(\mathbb R)\)
from \(P\) to \(g\), with distinct roots for \(t>0\) if \(g\) has
distinct roots. Such real targets exist, for example by taking
cube values \(1+i+3j\). A Brauer evaluation into the discrete
local invariant group is constant along the path.

Thus the adele with \(g\) at infinity and \(P\) at all finite places
is orthogonal to **all** of \(\operatorname{Br}(Y)\) and to all of
\(\operatorname{Br}(U_0)\). It has primitive integral coordinates
at all finite places and any prescribed positive distinct real
target. This uses local constancy and reciprocity for the rational
point, with no finiteness assumption on either group.
[Real path and invariant](../lean/WholeSquareBrauerManin.lean#L36) · [Local invariants and reciprocity](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

The unramified group also fails to obstruct even if one requires
distinct nonzero coordinates over \(\mathbb Q_p\) at **every** finite
place and almost-everywhere integrality on the open. Here the
finiteness of \(\operatorname{Br}(Y)/\operatorname{Br}(\mathbb Q)\)
can be justified as follows.

1. The earlier cell-arrangement calculation gives
   \(\pi_1(U_0(\mathbb C))\cong\mathbb Z^8\), with generators the
   winding meridians of the eight root ratios to the pivot.
   Papadima–Suciu Proposition 6.9(4) applies to the triangle-free
   graph \(K_{3,3}\). Each meridian bounds a transverse disk at a
   generic single-zero cell, which is smooth on \(V\) and unchanged
   in \(Y\). Since loops in smooth \(Y(\mathbb C)\) can avoid the
   algebraic boundary, \(\pi_1(Y(\mathbb C))=1\).
   [Arrangement calculation](WholeSquareProjectiveUniform.md) · [Papadima–Suciu](https://arxiv.org/html/math/0002251)

2. The complete intersection gives \(H^1(V,\mathcal O)=H^2(V,\mathcal O)=0\)
   by its Koszul complex. The earlier local charts have only products
   of a cubic surface cone with a smooth factor, or the cone over the
   threefold \(V_{2,3}\), an intersection of two cubics. Blowing up a
   cone vertex gives the total space of \(\mathcal O(-1)\) on its base
   \(D\). The first two higher direct images are computed by
   \(\bigoplus_{n\ge0}H^q(D,\mathcal O(n))\) for \(q=1,2\).
   On the cubic surface these groups vanish by the complete
   intersection and duality with \(\omega=\mathcal O(-1)\). This cone
   therefore has rational singularities. For \(V_{2,3}\), both
   groups vanish by the complete intersection calculation. The
   total line bundle over \(V_{2,3}\) has only products of rational
   cubic-surface cones with a smooth factor. Resolving it adds
   no higher direct images, by smooth base change and Leray.
   These étale local computations give \(R^1\pi_*\mathcal O=
   R^2\pi_*\mathcal O=0\) for \(Y\to V\), and Leray then gives
   \(H^1(Y,\mathcal O)=H^2(Y,\mathcal O)=0\). This uses the
   first two cohomological degrees and does not require the
   vertices of the threefold cones to be rational singularities.
   [Local models and rationality of the surface cones](translated_pencil_review.md)

3. The exponential sequence and comparison give a finite geometric
   Brauer group, since it is torsion in a finitely generated
   integral \(H^3\) when \(H^2(\mathcal O)=0\). The exponential
   sequence embeds the geometric Picard group into integral \(H^2\).
   This gives a lattice because \(H^2\) is finitely generated and
   torsion free by \(H_1(Y(\mathbb C),\mathbb Z)=0\) and the universal
   coefficient theorem. Its Galois action factors through a finite quotient.
   The continuous first cohomology of the kernel of that action
   vanishes because a lattice has no finite nonzero subgroup.
   First cohomology of the finite quotient with the lattice is
   finite. Hochschild–Serre now gives the claimed finiteness.
   The torsion-free step is needed here, since finite torsion
   modules can have infinite first Galois cohomology.

Choose representatives for this finite quotient. They extend on
a proper model outside a finite set of primes, where every
evaluation is zero since \(\operatorname{Br}(\mathbb Z_p)=0\).
At the remaining primes take points of \(U(\mathbb Q_p)\)
sufficiently close to \(P\) to keep those evaluations. The
smoothness of \(P\) and the density of \(U\) permit this, or use
the explicit local power branch. At almost all other primes,
geometric integrality, Lang–Weil and smooth Hensel lifting give
points of \(U(\mathbb Z_p)\). Together with any positive distinct
real point as above, this gives a restricted-product \(U\)-adele
orthogonal to the entire unramified group.
[Earlier cohomology outline](fresh_global_hypotheses.md) · [Local power branch](../lean/WholeSquareBrauerManin.lean#L101)

## Finite families of ramified classes

For any finite subgroup \(B\subseteq\operatorname{Br}(U)\), the
diagonal adele of \(P\) is orthogonal to \(B\cap\operatorname{Br}(Y)\).
Harari's formal lemma gives \(U\)-adeles orthogonal to \(B\)
arbitrarily close to it at a prescribed finite set of places.
Include infinity and choose the neighbourhood there in the
positive coordinates. The output is distinct at all places
over their fields. Auxiliary places where integral *open-model*
conditions are not preserved are allowed, and projective
primitivity still holds there. Adding the finite representatives
of \(\operatorname{Br}(Y)/\operatorname{Br}(\mathbb Q)\) to \(B\)
gives simultaneous orthogonality to the unramified group as well.
The same statement applies on a smaller dense open where a
specified finite family of function-field classes is defined.
[Harari, Corollaire 2.6.1](https://www.imo.universite-paris-saclay.fr/~david.harari/articles/duke.pdf) · [Harpaz–Wittenberg, §3](https://arxiv.org/html/1409.0993) · [Scope in the earlier review](translated_pencil_review.md)

A finite family of ordinary global symbol sums over a number
field extension is covered as well when evaluated on base changes
of rational adeles. For \(K/\mathbb Q\) and a class on \(U_K\), the
sum of local invariants over the places above \(v\) is the local
invariant at \(v\) of its corestriction on \(U\). Evaluation
commutes with corestriction. Applying the finite-family result to
those corestrictions keeps the rational adelic points and their
positive real component. This covers finite lists of Eisenstein
symbols when they are used through ordinary global sums.
[Brauer corestriction and local invariants](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

Even the infinite subgroup of **coordinate symbols of any one
bounded order** is harmless. Fix \(N\ge1\) and take all symbols
\((\chi,x_{ij}/x_{00})\) with character orders dividing \(N\).
At each finite prime the local power branch gives all the
normalized coordinates as \(N\)-th powers, with pivot one
and distinct nonzero roots. The real positive branch also
has this property. For almost-everywhere open integrality use
the normalized root cover with \(z_{ij}^{3N}\) additive and
\(x_{ij}/x_{00}=z_{ij}^N\). The same distinct linear forms in
the additive cube-value space are independent modulo \(3N\)
by their valuations. Kummer theory makes the cover geometrically
integral. The preimage of \(U\) is a nonempty smooth open in
characteristic zero. After spreading out, Lang–Weil and Hensel
give integral points of this open at all sufficiently large
primes. All the indicated symbols evaluate to zero on the
resulting adelic point, because the second entries are
\(N\)-th powers.
[Pinned local powers](../lean/WholeSquareBrauerManin.lean#L101) · [Underlying Hensel theorem](../lean/WholeSquareJointReciprocityPadic.lean)

## A single infinite conductor tower is exact

On \(U\), let \(B_3\) be generated by the cyclic classes
\((\chi,x_{ij}/x_{00})\), where \(\chi\) ranges over all Dirichlet
characters of conductor dividing \(3^k\), for all \(k\). These
are Brauer classes on \(U\) because the coordinate ratios
are units. They can be enumerated as a sequence of finite
character groups. On positive-at-infinity restricted adeles,
orthogonality to \(B_3\) is **equivalent to existence of a positive
primitive grid**. In fact it forces a rational representative
already at the place three.

For a ratio \(a=(a_v)\) at such an adele, put
\(r=\prod_p p^{v_p(a_p)}>0\), a finite product since \(a\) is
an idele. Divide by the rational \(r\), which preserves every
cyclic invariant sum by reciprocity. The resulting components
are units at all finite primes and positive at infinity.
For a character of conductor dividing \(3^k\), every finite
place outside three now gives invariant zero, since the local
character is unramified and its argument is a unit. The real
invariant is also zero. At three, the cyclic invariant on units
is the character of reduction modulo \(3^k\) by local cyclotomic
reciprocity, up to the conventional inverse. The characters of
\((\mathbb Z/3^k)^\times\) separate its points. Thus \(a_3/r\)
is one modulo every \(3^k\), and hence is one in \(\mathbb Z_3\).
Applying this to all eight ratios recovers their positive rational
values from the three-adic point. Cubical additivity and pairwise
distinctness descend from \(\mathbb Q_3\) to \(\mathbb Q\).
Clearing denominators and dividing the common content gives the
primitive integer grid. Conversely a rational grid gives a
diagonal open adele orthogonal to every Brauer class. The general
very strong approximation result of Liu–Xu, Corollary 3.6,
applies to the closed split-torus embedding obtained by adjoining
inverse differences to the eight ratios. The character argument
above identifies a smaller sufficient subgroup and supplies the
real sign condition directly.
[Liu–Xu, Corollary 3.6](https://arxiv.org/html/1405.1988) · [Local and global reciprocity](https://www.jmilne.org/math/CourseNotes/CFT.pdf) · [Conditional rational reconstruction](../lean/WholeSquareBrauerManin.lean)

The recorded shape with axial offsets \((0,665,936)\) and
\((0,1330,1727)\) shows the difference between finite and infinite
orthogonality on a concrete slice. Its nondegenerate additive
values at three cells form a three-term progression even after
translation and nonzero scaling. A positive rational root tuple
would give three distinct positive rational cubes in progression,
which is excluded by the existing theorem. The one-prime tower
therefore has an empty intersection on this slice. Each finite
subfamily still has an admissible adele on it by the earlier
finite-family construction at the same all-ones boundary.
[Fixed-shape control](WholeSquareJointReciprocity.md#positive-rank-control-and-remaining-arithmetic) · [Cube-progression theorem](../lean/CubeProgressions.lean)

No finite family of Brauer classes can certify nonexistence for
these admissible open adeles. The nonemptiness of the entire tower's
orthogonal set is equivalent to existence of the grid. Even bounding the character
orders gives a nonempty set. Projective compactness does not
pass to the open restricted product, where a limit may have
coincident coordinates or fail the idele condition. This is
the remaining global issue for this mechanism. There is no
exclusion of further arithmetic conditions that couple the
valuations or a proof of nonexistence of a rational grid.

Lean checks primitive local normalization, the real path and
its conditional invariant statement, all local power branches,
and the passage from one complete set of prime-power congruences
to an actual grid. The geometry of the resolution, finite
Brauer quotient, formal lemma, Lang–Weil, and cyclotomic
reciprocity are the external arguments identified above.
