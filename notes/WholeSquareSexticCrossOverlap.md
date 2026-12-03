# Common sextic denominators on crossing axes

Take a sorted primitive integer root grid. Choose a marked row of
content \(d\) and a marked column of content \(e\). In units of
\(d\), write \(w_0,w_1\) for the actual reduced root widths of the
two unmarked rows, and \(G_h=\gcd(w_0,w_1)\). Define \(G_v\) by
transposing and using units of \(e\).

On any of these rows the three abscissae are \(xy/z,xz/y,yz/x\).
If \(p\) divides its width, the three root numerators are units at
\(p\), so all three abscissa denominators have exactly that width
depth at \(p\). At a prime outside the width, the three root
valuations are nonnegative and at most one quotient can have a pole.
Consequently \(G_h\) is the gcd of all six abscissa denominators from
the two unmarked rows. The analogous statement holds for \(G_v\).
For a gcd that also includes the marked point of one fixed sextic,
the marked abscissa denominator already bounds the gcd. The large
overlap considered here is between the two additional points.
[Abscissa and denominator identities](../lean/WholeSquareSexticDenominators.lean)

## A joint cubic saving

Let \(D\) be the nonsplit part of \(G_h\), including the full
3-part, and \(E\) the nonsplit part of \(G_v\). Write
\((a,b;c,f)\) for the four physical roots in the rectangle obtained
by deleting the marked row and column, in increasing row and column
order. Put \(\delta=b+c-a-f\). Then
\[
                 (DE)^3\mid3\delta,\qquad (DE)^3<3Z,
\]
where \(Z\) is the largest physical root. The same divisibility
also gives
\[
        (DE)^3(b+c-a)<6(b-a)(c-a).
\]

In either unmarked row, clearing its own width makes each cube gap
divisible by \(D^3\), with both endpoint numerators units at every
prime of \(D\). For an inert prime the full cube-agreement depth
is a root-agreement depth. At 3 one loses at most one power by the
factorization of the cube difference. The integer scaling back to
the physical row preserves the divisibility. Both horizontal steps
in the complementary rectangle thus have triple their values
divisible by \(D^3\). Subtraction gives \(D^3\mid3\delta\). The
vertical version gives \(E^3\mid3\delta\). The marked line contents
are coprime by primitivity and the nine cube equations, and
\(D\mid d, E\mid e\), so their cubes divide the same \(3\delta\).
Only one factor of 3 is charged across both directions. The positive
mixed difference is strictly below \(Z\). The spread refinement uses
\(\delta(b+c-a)<2(b-a)(c-a)\).
[Crossed divisibility and height in Lean](../lean/WholeSquareSexticCrossOverlap.lean) ·
[Strict mixed difference and spread](../lean/SpreadHeight.lean)

The same proof admits a split prime into \(D\) whenever the cleared
endpoint numerators agree modulo that prime on **both** horizontal
steps of the complementary rectangle. At a split prime the
quadratic factor of a difference of two congruent unit cubes is a
unit, so agreement lifts to the full shared depth. The analogous
rule applies to \(E\). Thus if \(DE\) exhausts those eligible
contributions, then the remaining split factors must have product
greater than \(G_hG_v/(3Z)^{1/3}\). The theorem `crossed_mixed` uses
the exact step divisibilities as hypotheses to allow these split
contributions. A global bound for the remaining factors is open.
[Unit lift to a prime power](../lean/WholeSquareRungeJointPhases.lean)

There is a larger split-prime branch with a quadratic height
budget. Let \(p^k\) be in \(G_h\) and clear the two complementary
rows by their own widths. Call their cleared opposite products
\(A'=a'f'\), \(B'=b'c'\). Each is a unit at \(p\). Both horizontal
cube differences are divisible by \(p^{3k}\), so
\(p^{3k}\mid (B')^3-(A')^3\). For a split prime the two
alternatives are exact.

- If \(A'\equiv B'\pmod p\), the entire \(p^{3k}\) divides
  \(B'-A'\). This includes any coincident nontrivial phases on the
  two horizontal steps.
- Otherwise the entire \(p^{3k}\) divides
  \((A')^2+A'B'+(B')^2\).

Multiplying the two row scales back preserves the corresponding
divisibilities for \(A=af\), \(B=bc\). Use the transposed rule at
the primes of \(G_v\), which are disjoint from those of \(G_h\).
If \(N\) is the product of the nonsplit and matched split parts
from both overlaps, and \(U=G_hG_v/N\), then
\[
                  N^3\mid3(B-A),\qquad U^3\mid A^2+AB+B^2.
\]
For the nonsplit part, the first divisibility follows by taking
the difference of the two ordinary steps with coefficients \(c,a\)
or, after transposition, \(b,a\). For the real estimate,
\(B^3-A^3=(b^3-a^3)(c^3-a^3)>0\), so \(N^3<3Z^2\).
The quadratic second factor is of order at most \(Z^4\), so
its size alone gives no sublinear bound for \(U\). A uniform
\(U\le CZ^\eta\), \(\eta<1/3\), would give a sublinear bound for
the whole product \(G_hG_v\). The stronger cubic budget above
still applies to the primes with ordinary agreement on both steps.
[Checked cube and phase reductions](../lean/WholeSquareSexticCrossOverlap.lean)

For the two marked primitive line heights \(X,Y\), let
\(W=(R_hR_v)^2(I_hI_v)^3\), where \(R_h,R_v\) are the nonsplit
overlaps and \(I_h,I_v\) are the nonsplit parts of the marked
contents. The existing transverse estimate gives
\(WZ<81(XY)^4S_hS_v\), with \(S_h,S_v\) the split overlaps.
Since \(S_hS_v\le NU\), cubing and cancelling \(Z^2\) gives
\[
                           W^3Z<3\cdot81^3(XY)^{12}U^3.
\]
Thus \((XY)^4U\le CW\) implies \(Z<3\cdot81^3 C^3\).
If all split primes in the overlaps have matching product ratios,
then \(U=1\) and the criterion permits nontrivial phases and
unbounded prime support on both axes. The required uniform cap
on the ratio \((XY)^4U/W\) remains open.
[Transverse estimate](../lean/WholeSquareOneLineGridHeight.lean) ·
[Cutoff algebra](../lean/WholeSquareSexticCrossOverlap.lean)

When the marked lines are exterior, the complementary rectangle
contains the center. In particular its two directions use the same
center root, and all four sides must satisfy the exact ordered cube
relations. The argument applies to other marked positions as well.

## A conditional fixed-model gcd theorem

For fixed integral gaps \(0<H<K\), use a simple extreme sextic
from the shift-curve argument. In the first extreme its abscissa
is \(U=xy/z\) and its ordinate is \(V=2x^3+H-U^3\).
On the infinity chart \(t=1/U\), \(B=V/U^3\), the marked
infinity is \((t,B)=(0,1)\). At a prime of width depth \(a>0\),
\(v_p(t)=a\) and \(v_p(B-1)\ge3a\). Indeed
\(x^3/U^3=z^3/y^3\), and the difference of the two cubes in this
last ratio is integral. The signed reflection for the other
extreme gives the same assertion in its reflected chart.
[Simple extreme and reflection](WholeSquareShiftCurve.md)

Embed the sextic in its Jacobian \(J\) with this infinity as base.
For two distinct lifted rows, common width depth
contributes to the local height of the point \((0,0)\) in
\(J\times J\). At the good primes it is exactly the order of the ideal
generated by the two uniformizers near the marked infinities.
The local height comparison at the finitely many remaining primes
costs a bounded constant for each fixed model. Thus \(\log G_h\) is
at most this generalized gcd height plus a fixed-model constant.

Silverman's Proposition 9(a) assumes Vojta for the blowup of a
fixed abelian variety of dimension at least two at its identity.
Its bound applies to arbitrary rational points off finitely many
proper abelian translates. Here the abelian variety is \(J^2\),
of dimension four. Pulling an ample height back to the sextic bounds
it above by a model-dependent multiple of \(h(U)+1\). For a marked
last row with normalized endpoint \(X\), each root height is at
most \(\log w_i+\log X\), so \(h(U)\le3\log w_i+3\log X\).
For every \(\epsilon>0\) the conditional estimate therefore gives
\[
               \log G_h\le\epsilon\log(w_0 w_1)+C_{H,K,X,\epsilon}.
\]
Proposition 9(b) instead requires a single point with Zariski-dense
cyclic subgroup, which is not the incidence here.
[Silverman, Proposition 9(a) and (b)](https://arxiv.org/html/math/0407415)

For this fixed-model assertion the exceptional translates can also be
handled geometrically. Use rational translates and subgroups for the
Zariski closures of their rational points. An axis translate fixes one
point and bounds the overlap. Since \(J\) is simple over \(\mathbb Q\),
every mixed proper rational translate satisfies
\(\alpha P+\beta Q=T\) for two nonzero endomorphisms of \(J\).
Indeed a mixed subgroup has dimension two with both projections
isogenies. Its quotient is isogenous to \(J\), and composing the
quotient with a rational isogeny gives this relation. Each isogeny
maps the Abel image of the sextic birationally to its image. A
failure of generic injectivity would require a nonzero translation
in its finite kernel to preserve the genus-two curve. Such a
translation acts freely, which contradicts Riemann–Hurwitz in
genus two. If the two isogenous images intersect infinitely, their
equality identifies their normalizations by a rational automorphism
of the sextic. The identity would repeat the start, and the
hyperelliptic involution destroys the cubical lift. Otherwise the
intersection is finite. This uses the genuine distinct cubical
starts and the known automorphism computation.
[Automorphisms and the cubical lift](WholeSquareShiftCurve.md)

The constants and exceptional sets in this argument depend on the
gap model, even when both axes use simple extremes. Faltings
already gives fixed-line finiteness. The estimate gives neither
explicit constants on fixed varying-height families nor a uniform
power saving as \((H,K)\) varies. Fixed-\(S\) integral-point and
almost-unit gcd theorems impose an additional condition here:
neither the denominator support nor the root numerator support
lies in any established fixed \(S\). Function-field gcd bounds
control degrees of divisors, while the desired bound concerns
rational specializations and integer primes.
[Existing hypothesis audit](WholeSquareDenominatorCofactorContent.md)

## Full algebraic grids with no common-denominator saving

There is a full degree-at-most-81 control on both axes at once.
Fix distinct split primes \(p,q>3\) and take \(P=p^n,Q=q^n,Z=PQ\).
Make the bottom row \((P a_0,P a_1,Z)\) with \(q\nmid a_0a_1\),
and the right column \((Q b_0,Q b_1,Z)\) with \(p\nmid b_0b_1\).
Choose their four positive ratios to \(Z\) in an ordered real
open box where the nine additive cube values are strictly positive
and distinct. Such a box exists near one by avoiding the equal-value
hypersurfaces in the four cubed ratios. The other four roots are
the positive real cube roots of
\[
                    (Qb_i)^3+(Pa_j)^3-Z^3 .
\]
These include the center and satisfy every equation. They generate
a number field \(F\) of degree at most \(3^4\). At each place
above \(p\), every root outside the bottom row is a unit. At every
place above \(q\), every root outside the right column is a unit.
The marked content ideals are precisely \(P\mathcal O_F\) and
\(Q\mathcal O_F\). Thus the shared denominator ideals of the
three abscissae on both unmarked rows are exactly \(P\mathcal O_F\)
and, by transposition, exactly \(Q\mathcal O_F\) on both unmarked
columns. At primes outside the corresponding width, at most one
abscissa valuation per row is negative, so no additional common
factor enters.

The integer arms already generate the unit ideal together with
\(Z\), and all conjugates of all roots have absolute value at
most \(Z\). The projective logarithmic height is \(\log Z\).
The normalized logarithmic norm of the product of the two
overlap ideals is also \(\log Z\). As \(n\) increases, the
allowed four arm ratios are dense in the box. The normalized
grid variety is geometrically integral and finite over these
four affine arm coordinates, so the control is Zariski dense.
The irreducibility follows by adjoining the four cube roots:
the four radicands already have independent cube classes on
the generic chart. Hence an exceptional proper closed set on
the universal grid cannot give such a saving uniformly on
these bounded-degree points. This preserves the full ninth cube
in the algebraic field. The degree-one question and any bound
with a discriminant or a sufficiently large marked-height term
remain open. The rational two-row relaxation retains its earlier
scope.
[Generic Kummer independence](WholeSquareDenominatorCofactorContent.md) ·
[Earlier rational relaxation](WholeSquarePolarMiddle.md)

## Arbitrary overlap in the rational two-row relaxation

The earlier relaxation can force arbitrarily deep common
denominators on one axis while keeping all six polar coordinates
above any prescribed \(M\). After choosing the synchronized outer
pair and the middle projective key as in that proof, write the
middle row as \(sU\), where \(U\) is its positive primitive integer
representative. The allowable scales still form an open interval
with only finitely many forbidden values. Choose an inert prime
\(p>3\) prime to all six exterior roots. For any \(n\ge1\), impose
\(v_p(s)=n\) by a residue class modulo \(p^{n+1}\). At a different
inert prime \(q\) prime to \(U_0 H\), impose the earlier noncube
center condition \(v_q((sU_0)^3+H)=1\). The two residue conditions
are compatible by the Chinese remainder theorem. The rationals
in the resulting class are dense in the allowable real interval.

On clearing the nine roots and dividing out their common gcd,
normalization by the middle row content is precisely division
by \(s\) in the original rational chart. All six exterior roots
then have valuation \(-n\) at \(p\), so all six projected abscissae
have denominator depth \(n\) as well. This works for every cutoff
\(M\) and every depth \(n\), and the same prime and projective
data can be kept as \(n\) varies for a fixed \(M\). At \(q\) the
predicted additive center remains a noncube. The normalized middle
row and the other rows in this relaxation have different absolute
cube gaps, so the abscissae here use different gap coefficients.
The full-grid divisibility uses the missing gap equality
before applying any height estimate.
[Rational ordering, distinctness and the polar menu](WholeSquarePolarMiddle.md)

The eight printed Lean declarations were checked in the original environment
through the shared slot with Lean 4.33.1. The source hash matches
the transcript, and every declaration lists only `propext`,
`Classical.choice` and `Quot.sound`. The two control families and
the conditional height argument are written proofs.
[Pinned kernel transcript](../evidence/WholeSquareSexticCrossOverlap.kernel.log)
