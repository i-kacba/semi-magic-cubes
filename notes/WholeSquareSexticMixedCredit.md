# One mixed minor for all six denominator overlaps

Let \(g\) be a sorted primitive positive integer root grid,
\(Z=g_{22}\), and \(K=\texttt{WholeSquareMixedMinor.minor}(g)\).
At each marked row and column choose a factor of the shared
sextic overlap. Admit all nonsplit powers, including at 3. Admit
a split power when the reduced roots are constant modulo its
prime along **both** complementary lines. The constants for
the two lines may differ. Let \(O\) be the product of the
six selected factors. Then
\[
                        O^4\mid3K,\qquad 4O^4<3Z^2.
\]
In particular the product of the six nonsplit overlaps is
strictly below \((3/4)^{1/4}\sqrt Z\).
[Mixed minor](../lean/WholeSquareMixedMinor.lean) · [Lean divisibility and bound](../lean/WholeSquareSexticMixedCredit.lean)

## The single factor at 3

Represent each row by its vector \(s_i\) of two adjacent root
steps. If row \(r\) is marked and \(i,k\) are the other two,
then \(K\) is the determinant of \(s_i-s_k,s_i-s_r\), up to a
sign independent of the entries. For the selected factor \(D\),
the marked vector is a multiple of \(D\). The parallel step
lemmas give \(D^3\mid3s_i,3s_k\) componentwise. They also give
\(D\mid s_i,s_k\). Indeed, if \(3\mid D\) then \(3D\mid D^3\),
and otherwise \(D\) is coprime to 3. Thus
\[
              D^3\mid3(s_i-s_k),\qquad D\mid s_i-s_r .
\]
This needs only one factor of 3 in the determinant. At a split
prime, ordinary agreement on both adjacent steps on each
complementary row lifts to the full cube depth and requires
no factor of 3.

For disjointness on one axis, write \(d,e\) for the two marked
contents. Each shared overlap divides the reduced denominator
of the ratio of the other content to its own. This follows
because the root in other-line units is an integer times that
ratio. The two ratios are reciprocal, so their reduced
denominators are coprime. On opposite axes the overlaps divide
the respective line contents, which are coprime by primitivity
and the nine cube equations. The opposite-axis determinant
is the same \(K\), by transposition. Multiplying the six
divisibilities therefore gives \(O^4\mid3K\), with one global
factor of 3.

The four adjacent mixed differences are positive and sum
to \(g_{02}+g_{20}-g_{00}-g_{22}<Z\). In terms of the adjacent
mixed differences \(m_{ij}\), this gives
\[
      0<K<m_{00}m_{11}\le(m_{00}+m_{11})^2/4<Z^2/4.
\]
For \(a=g_{00}\) and \(\Delta\) the product of the six cube
gaps, the mixed-minor magnitude formula also gives
\(81a^{16}O^4<5\Delta\).
[Step divisibility](../lean/WholeSquareSexticCrossOverlap.lean) · [Six-line coprimality and bound](../lean/WholeSquareSexticMixedCredit.lean)

## Private factors and relative agreement

The same determinant accounts for some private powers as well.
At an active prime, sort the depths of the full row contents as
\(0,f,e\), with the marked row of depth \(e>f\). The two unmarked
rows have those constant root depths by the equality of the
three reduced root denominators in each line. Write \(k=e-f\),
the depth of the overlap, and let \(\epsilon=1\) at 3 and
\(\epsilon=0\) elsewhere. The marked step vector has depth at
least \(e\). At a prime admitted into \(O\) the complementary
vectors have depths at least \(3e-\epsilon\) and
\(3e-2f-\epsilon\). These follow by dividing the common cube
gaps by the cube of the corresponding root depth, using the
unit cube-difference factorization, and restoring the root
depth. The rebased determinant consequently has depth at least
\[
                 4e-2f-\epsilon=4k+2f-\epsilon.
\]
Here \(f\) is the depth of the private scale on the marked
line. It is also the depth of the gcd of the six roots in
the two deepest lines.

There is a separate weaker credit when both complementary
lines have **the same relative phase at all three positions**
and at least one of the ordinary phase profiles is nonconstant.
After removing their depths \(0,f\), let their respective
unit roots be \(a_j,b_j\). The ratios \(b_j/a_j\) have equal
cubes modulo \(p^{3k}\). Relative agreement modulo \(p\)
implies the ratios agree modulo \(p^{3k}\), since \(p\ne3\)
and the two congruent units have a unit quadratic factor.
Thus the physical step vectors are proportional modulo
\(p^{3k+f}\), in particular modulo \(p^e\). The marked vector
is zero there and \(p^e\mid K\). The same credit holds if
just one complementary row is ordinary constant modulo
\(p\). Its step vector is then divisible by \(p^e\), as is
the marked vector.

Write \(W\) for the product of the six gcds of six-root strips,
and \(W_O\) for its full part supported on \(O\). Let \(B\)
be the product of active split overlap powers outside \(O\)
covered by either of the preceding one-power conditions. Choose
\(O\) to include the full eligible powers. At a prime of \(W\)
with no additional credit, the two rows or two columns defining
the strip have step vectors zero modulo that power. Their
difference factors out of \(K\). Combining the exponents gives
\[
                     O^4 B W W_O \mid 3K .
\]
Hence \(4O^4 B W W_O<3Z^2\) and
\(81a^{16}O^4 B W W_O<5\Delta\). The marked widths identify
the exact local profile and the actual depth of \(W\). The
global proof assigns every prime to its unique active line,
forms the selected parts through natural-number factorization,
and proves the full weighted divisibility.
[Strip gcds](../lean/WholeSquareCyclicContent.lean) · [Local prime powers](../lean/WholeSquareSexticWeightedLocal.lean) · [Actual widths](../lean/WholeSquareSexticWeightedProfile.lean) · [Weighted divisibility](../lean/WholeSquareSexticWeightedGrid.lean)

## Scope of the relative phase condition

Relative agreement alone cannot guarantee four overlap powers
in this fixed determinant. Fix a split \(p>3\), an integer
\(n>0\) and a primitive cube root of unity \(\zeta\bmod p\).
Use the local additive value table with row offsets
\(1,p^{3n},0\) and column offsets \(p^{6n}(j+1)^3\).
Take the root depths \(0,n,2n\). Prescribe normalized residues
\((1,\zeta,\zeta^2)\) in both complementary rows and \((1,2,3)\)
in the marked row. Each residue lifts to an exact local root.
The complementary phases agree at all three positions. Their
physical determinant has depth at least \(4n\), from proportionality
at overlap depth \(n\). The marked vector has depth \(2n\).
The unit complementary vector and the marked vector divided
by \(p^{2n}\) reduce to nonzero multiples of \((1,\zeta)\) and
\((1,1)\). Their determinant is a unit. The other term involving
the marked vector has depth at least \(3n\). Thus the valuation
of the fixed mixed minor is exactly \(2n\), below \(4n\).

If the two complementary residue vectors are instead
\((1,\zeta,\zeta^2)\) and \((1,\zeta^2,\zeta)\), their relative
phases are all distinct. Their step vectors reduce after
division by their depths to independent vectors. The complementary
determinant has depth \(n\), while both terms with the marked
row have depth at least \(2n\). In this case \(K\) has just
the strip depth \(n\). Both examples use exact roots of all
nine values over \(\mathbb Z_p\).
In the six-prime CRT construction, multiply both complementary
root vectors at each designated prime by \((1,\zeta,\zeta^2)\),
using the exact \(p\)-adic root of unity. This preserves the
cube values, the relative phases and the two transverse minor
valuations. Both ordinary profiles are now nonconstant, so
the fixed \(K\) has only the strip valuation at every
designated prime. The two same-axis reduced slopes have
residues \(-\zeta,-\zeta^2\), and the corresponding step products
in marked units have poles of different depths \(6n,3n\).
Both same-axis signed minors remain units. The same choice
of cube values therefore provides the obstruction for all
nine markings and the new common carrier at once.
[Local lifting and the global CRT control](WholeSquareSexticPrivateCredit.md#local-and-algebraic-controls)

## Relation to the nine-crossing bound

The previous rectangle estimate applied to all nine crossings
gives \(O<3Z\) for the ordinary factors. The mixed minor gives
the stronger square-root bound, with further saving when the
six-root strip product is large. Thus if \(G_\Pi\) is the
product of the six full overlaps, a large \(G_\Pi\) forces
a large complementary split part \(G_\Pi/O\). The two-axis
Runge compensation still applies to the private factors.
In its averaged inequality \(J\) consists of all-distinct
relative phase powers. Write \(J=J_B J_0\), with \(J_B\) the
part also in \(B\). The remaining part \(J_0\) has nonconstant
ordinary profiles in both complementary lines. Put
\[
                R=O^4(B/J_B)W W_O .
\]
The two bounds are \(4R J_B<3Z^2\) and
\(A_*^2 Z^{36}<3^{18} K_\Pi^2 S_\Pi J_B^2 J_0^2\).
Squaring the first bound eliminates \(J_B^2\) from the second
and gives
\[
        16(A_*R)^2 Z^{32}<3^{20}K_\Pi^2S_\Pi J_0^2 .
\]
In particular \(K_\Pi^2 S_\Pi J_0^2\le C (A_*R)^2 Z^{31}\)
would give \(16Z<3^{20}C\). The second local example explains
why this carrier alone gives no overlap power for \(J_0\).
The matched part of every real rectangle is verified on the
integer cell cores after removing the four complementary
contents. The product of the unmatched parts follows from
counting across the nine crossings. `full_average` obtains
the displayed inequality for arbitrary sorted primitive grids,
with the scores evaluated on the actual complementary lines.
The fixed Eisenstein twist removes \(J_0\) from this inequality
and gives a new degree condition on the score product.
[Grid theorem](../lean/WholeSquareSexticMatchParts.lean) · [Eisenstein norm and cutoff](WholeSquareSexticPhaseNorm.md)

The kernel transcript records Lean 4.33.1 in the original environment,
the checkout revisions, the source hash and the axiom audit.
[Kernel transcript](../evidence/WholeSquareSexticMixedCredit.kernel.log)
