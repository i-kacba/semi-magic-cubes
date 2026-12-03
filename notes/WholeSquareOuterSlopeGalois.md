# Galois action on the residual outer-slope cover

Let \(K=\mathbb Q(s_0,s_2,t_0,t_2)\) and \(K_\zeta=K(\zeta_3)\).
Use the three projective corner equations \(F_0,F_h,F_v\) and remove
the five simple boundary points on \(B=A\) or \(C=A\). On \(A=1\)
put \(P=[1,B]_{s_0}\), \(R=[1,C]_{t_0}\), and append
\[
 E^3=m=P^3+R^3-1.
\]
The residual corner cover has degree 22 and arithmetic monodromy
\(S_{22}\) over both \(K\) and \(K_\zeta\). The full centre cover has
degree 66 and arithmetic monodromy \(C_3^{22}\rtimes S_{22}\) over
\(K_\zeta\), in its action on 22 blocks of three. The same groups
act geometrically over \(\overline{\mathbb Q}\).
[Corner equations and boundary points](WholeSquareOuterSlopeReview.md) · [Centre equation in Lean](../lean/WholeSquareOuterSlopeGalois.lean)

## The cover and its relation to all grids

Normalize the pivot cube to one and use independent additive gap
parameters \(H,J,V,W\). The additive cube values are
\[
\begin{pmatrix}
1&1+H&1+J\\
1+V&1+V+H&1+V+J\\
1+W&1+W+H&1+W+J
\end{pmatrix}.
\]
The eight nonconstant linear forms are distinct. Their divisorial
valuations on the four-dimensional additive parameter space give
the identity matrix. This gives independent cube classes over an
algebraically closed constant field by testing a hypothetical product
cube at each divisor. Kummer theory makes the seven boundary
radicals a field of degree \(3^7\) over the additive value field.
Adjoining the eighth radical for the centre has degree three over
that field. This proves geometric irreducibility of the normalized
eight- and nine-root parameter spaces: the monic equations make
their rings finite free over the value ring, so they inject into the
generic fields. The degrees \(3^7,3^8\) refer to the value projection.

The four slope functions are defined where the four exterior
ordinary spans are nonzero. On this set the slope presentation
and the boundary root presentation are inverse, by linear
interpolation. At generic slopes a zero span occurs only at the
five removed points. For instance \(D=C\) gives \(B^3=A^3\),
and then \([A,B]_{s_0}^3=A^3\) forces \(B=A\). For a nontrivial
phase \(B/A=\zeta\), the only possible interpolation coefficients
are \(0,1,-\zeta^2\). The same argument applies to the other axes.
The locus \(A=0\) with all spans nonzero has dimension at most
three: coordinatewise cubing is finite over the additive value
space, and the zero pivot cuts a hyperplane there. Its image
therefore cannot dominate the four-dimensional slope space.

The boundary intersection is finite for the open set of slope
tuples used in the Jacobian proof, which contains the positive real
example in the independent review. The four-dimensional
irreducible boundary root space maps dominantly to the slope
space since these fibres are finite. In characteristic zero the
generic corner fibre is reduced by separability. The projective
intersection has length 27 by Bézout. Removing the five simple
points leaves the degree-22 corner field \(F/K\), with transitive
Galois action, and a field \(L=F(E)\) of degree 66 after adjoining
the centre. This uses the Kummer and projective intersection
theorems as external inputs. [Boundary and positivity audit](WholeSquareOuterSlopeReview.md#L8)

For every positive strictly sorted grid, \(A>0\), and the whole
boundary lies in this chart, off the five excluded points. Its
three cubics and the actual centre equation give an exact
presentation of the four independent additive identities.
Conversely a rational point of the centre cover with positive,
ordered, pairwise distinct roots gives a primitive integral grid
after clearing the denominators and dividing out content.

This test also covers branch parameters. For fixed rational
ordered slopes, in the affine corner ring impose the three
cubics and invert \((B-1)(C-1)\). The finite reduced quotient is a
product of residue fields \(\prod_i F_i\). At a factor the centre
lift is exactly \(F_i[E]/(E^3-m_i)\). A rational point thus
requires a factor \(F_i=\mathbb Q\) and a rational cube \(m_i\),
followed by the stated inequalities and distinctness. Reduction
does not lose rational points even if the input ring has
nilpotents. No denominator condition at the prime three is
needed. At a branch parameter the discriminant may vanish.
[Lean equivalence](../lean/WholeSquareOuterSlopeGalois.lean#L17)

## Finite-field certificates

The certificate gives a monic polynomial \(p(T)\) of degree 27,
with \(\gcd(p,p')=1\), and polynomials \(B(T),C(T)\). Set
\(D(T)=T-B(T)-2C(T)\). The three corner cubics vanish modulo
\(p\) after these substitutions. Distinct roots of \(p\) give
distinct corner points since \(T=B+2C+D\). The phase and Jacobian
check at these slope tuples works over the algebraic closure of
each residue field: the slopes avoid \(0,1,-\zeta,-\zeta^2\),
and the two pairs have distinct cubes and distinct cubes of their
complements. The projective intersection consequently has length
27, so the 27 represented points exhaust it and are simple.

The degree-five boundary factor is the lcm of \(\gcd(p,B-1)\)
and \(\gcd(p,C-1)\). The remaining factors are verified by
polynomial multiplication and the finite-field irreducibility
test using successive \(T\mapsto T^p\) powers. The centre value
is coprime to the residual polynomial in each example, so the
centre lift is also étale there.

| Prime | Slopes \((s_0,s_2,t_0,t_2)\) | Residual cycle lengths | Fixed centre values | Norm of \(m\) |
| --- | --- | --- | --- | --- |
| 23 | \((12,14,21,16)\) | \(1,1,2,5,13\) | \(12,2\) | \(10\) |
| 61 | \((43,26,37,50)\) | \(1,1,20\) | \(27,18\) | \(10\) |
| 61 | \((5,55,53,15)\) | \(1,1,6,14\) | \(27,29\) | \(53\) |

The examples give conjugacy classes in the generic Galois
action by Frobenius specialization for finite étale covers.
Here one can work on the open of the integral slope space where
the projective intersection is finite étale, the five boundary
points separate, and the residual centre matches the normalized
chart with nonzero \(m\). The checked simple fibres lie in that
open by properness and the relative Jacobian criterion. Both
primes have characteristic different from two and three.
The finite-field examples certify a generic action. They make
no assertion that those residues come from positive rational
grids. [Certificate and verifier](../evidence/WholeSquareOuterSlopeGalois.py)

## The generic monodromy

The cycle type at 23 is odd and has a power acting as a single
13-cycle. In a transitive action on 22 points, a proper block
system has blocks of size 2 or 11 and at most 11 blocks. A
13-cycle would act trivially on the blocks and then inside each
one, a contradiction. The action is primitive. Jordan's prime
cycle theorem, with \(13\le22-3\), gives \(A_{22}\), and oddness
gives \(S_{22}\). Adjoining \(\zeta_3\) can at most cut the
corner group to index two. The prime 61 splits in
\(\mathbb Q(\zeta_3)\), and its 20-cycle is odd, so the corner
group is still \(S_{22}\) over \(K_\zeta\).

Over \(K_\zeta\) write \(m_i\) for the centre value in block \(i\).
The kernel on the corner splitting field acts by rotating the
three cube roots independently subject to their Kummer relations.
Identify it with a subspace \(U\subseteq\mathbb F_3^{22}\). It is
stable under permuting the coordinates by \(S_{22}\), since
\(\zeta_3\) is fixed. At 61, the fixed corner with centre value
27 has split cube roots, and the fixed corner with value 18
has an irreducible cubic. The twentieth power of that Frobenius
fixes every corner block and acts by different rotations at
these two fixed corners. Thus \(U\) contains a nonconstant
vector. Subtracting its transforms under transpositions gives
all differences \(e_i-e_j\), so \(U\) contains the entire
sum-zero subspace.

The norm \(\prod_i m_i\) is a unit at the 61 specialization,
with value 10, a noncube. It is therefore a noncube in
\(K_\zeta\). A putative cube root in that function field would
be integral and a unit in the normal local base ring at the
good specialization, and would specialize to a cube root of 10.
The norm is also a noncube in the corner splitting field: a cube
root there would give a cyclic cubic quotient of \(S_{22}\).
Thus the product of the 22 chosen centre radicals is moved by
the rotation kernel. This means some rotation vector in \(U\)
has nonzero sum. The two conditions prove \(U=\mathbb F_3^{22}\),
and the lifted group is the full wreath product in this action.
External inputs here are finite étale specialization, Jordan's
theorem, and elementary Kummer theory.
[Rotation-space argument in Lean](../lean/WholeSquareOuterSlopeGalois.lean)

The two slope tuples at 61 have opposite Frobenius parities and
opposite cube status of the centre norm, using the same prime over
61 in \(\mathbb Q(\zeta_3)\). Neither the discriminant class nor the
norm class is constant as a square
or cube class of the slope functions. Indeed, if a function in the
rational function field becomes an \(e\)-th power after extending the
constant field to its algebraic closure, its irreducible divisor
exponents are multiples of \(e\). It is therefore a constant times
an \(e\)-th power over the original constant field. At these good
specializations, the relevant discriminant in a local basis or the
norm is a unit. After removing an \(e\)-th power of a constant
uniformizer, the constant and the power factor are local units by
normality. The two values would have the same residue character.

The geometric corner group is a transitive normal subgroup of
\(S_{22}\). The nonconstant discriminant class excludes \(A_{22}\),
so the geometric projection is \(S_{22}\). Any remaining constant
quotient of the full group is then a quotient of the rotation
space. In that quotient conjugation by a permutation is trivial,
so all coordinate differences vanish. Its only possible nontrivial
quotient is the sum character of order three. That character cuts
out the cube root of the centre norm, whose class is nonconstant.
Thus the geometric group is also the full wreath product.

Over \(K\), the full splitting field contains \(\zeta_3\), by taking
the ratio of two nonzero cube roots in one block. The group is
\(C_3^{22}\rtimes(S_{22}\times C_2)\), where the last factor inverts
all rotations simultaneously. The subgroup over \(K_\zeta\) already
has full order, so the embedding in this group is an equality.

## Consequences for discriminants and resolvents

For an étale residual corner algebra of degree 22 and unit centre
value \(m\), the discriminant of the centre algebra satisfies, in
compatible bases,
\[
 \Delta_{66}=\Delta_{22}^3(-27)^{22}\operatorname{Norm}(m)^2.
\]
The relative trace matrix of \(E^3=m\) has determinant
\(-27m^2\). This proves the identity by the trace-discriminant
tower formula, also for products of residue fields. In
particular the square classes of the two discriminants are
identical. The finite-field examples contain a rational lifted
point while the residual discriminant is a nonsquare. At 61
even the norm of the centre value is a noncube.

Over \(K_\zeta\) the sheet stabilizer has corner projection
\(S_{21}\) and rotation part \(w_1=0\) in the chosen block.
It still contains transpositions of other blocks and single
rotations inside them, so both the sign and the sum character are
surjective on the stabilizer.
The largest subgroup preserving that block is obtained by
allowing its three rotations. Its index over the sheet
stabilizer is three. If a larger subgroup moves the block,
it contains two distinct coordinate hyperplanes in the rotation
space and therefore the whole rotation space. Its projection
contains \(S_{21}\) and moves the block, so is all of \(S_{22}\).
This proves that the corner field is the only proper nontrivial
intermediate field of the full point extension over \(K_\zeta\).

In particular a rational function of the slopes cannot acquire
a new square or cube root as an algebraic function of a lifted
point. The statement descends to \(K\) for pure cubics, since
extension by \(\zeta_3\) cannot trivialize a noncube. For squares,
a quadratic field inside \(L/K\) would already lie inside \(F\),
because \([L:F]=3\). The corner group \(S_{22}\) with point
stabilizer \(S_{21}\) has no such intermediate field.

The obstruction concerns a universal field-theoretic implication,
including one depending on fewer slope parameters. An arithmetic
condition on the actual positive rational grids could use further
input beyond the point stabilizer. The rational lifted slope tuples
form a thin set, from the degree-66 point cover together with the
proper closed complement of its finite étale locus. Thinness alone
gives no uniform bound on the four slope heights or on grid height.
Ramified slope values still require the exact residue-field and
cube test above.
[Discriminant identity in Lean](../lean/WholeSquareOuterSlopeGalois.lean)
