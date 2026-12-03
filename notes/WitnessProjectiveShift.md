# Projective secants for a complete shifted line

R48 and R51 generated points on one cube-difference curve and
tested the remaining shifted value. R52 uses the fourth
plane cubic of the simultaneous shift curve. This projection
keeps the direction of all three root coordinates together.
A single common scale then restores both prescribed gaps.
[Previous one-gap scan](WitnessMovedArm.md)
· [The four elliptic quotients](WholeSquareGenusTenDemjanenko.md)

## Two shifts throughout the construction

Let `0<D<E` be the cube gaps of two fully cubical lines.
Write their common curve as

\[
Y^3-X^3=DT^3,\qquad Z^3-X^3=ET^3 .
\]

Forget `T` to obtain the diagonal plane cubic with form

\[
F(X,Y,Z)=(E-D)X^3-EY^3+DZ^3 .
\]

Use the two complete lines and the projection `[1:1:1]` of
the point at infinity. Normalize each rational triple by its
first nonzero coordinate. This identifies simultaneous
scaling and sign, including at a zero first coordinate.
Sort the root labels by their increasing cube values within
each complete line. A simultaneous permutation changes the
coordinate labels and coefficients together.

For known points `P,Q`, the cubic restricted to their line is
`F(sP+tQ)=3st(sA+tB)`, where `A=Σ aᵢpᵢ²qᵢ`,
`B=Σ aᵢpᵢqᵢ²` and `a=(E−D,−E,D)`. The residual
representative is `BP−AQ`. Reversing the inputs negates
it and has the same normalized result. The scan takes
every pair of distinct available points in each of two
rounds, records its normalized residual when nonzero,
and removes earlier points and duplicates. The kernel
replays both orders and verifies the exact coverage and
residual equation.
[Residual identity and enumeration](../lean/WitnessProjectiveShift.lean)

A positive physical lift has normalized direction
`(1,u,v)` with `1<u<v`. The two gap conditions for
`(x,xu,xv)` are equivalent on the plane cubic to
`x³=D/(u³−1)`. The result is positive in the tested region,
so an exact rational cube gives the single positive
scale and simultaneously restores both gaps. A lift of
a new direction supplies a third line. The scan checks
the nine roots and all six sums after the standard
permutation.
[Exact lifting criterion](../lean/WitnessProjectiveShift.lean)
· [Bridge from three starts](../lean/ThreeRationalTranslates.lean)

## Inputs and result

Use the two complete lines from each R51 control. The
catalogue part uses the three smallest R47 rank-certified
gap representatives `6095719,170548651,336080323`. Take
the first two marks in the R47 lexicographic order and
every pair of attached complete profiles that has the
same two sorted gaps and six distinct roots. There is
one such pair per catalogue representative. The R47
independence certificates apply on the corresponding
marked pair curves. In all five R52 cases the two
projected marks and `[1:1:1]` are noncollinear.
The five pairs of gaps are distinct up to rational cube
scaling.
[R51 controls](../lean/WitnessMovedArmControl.lean)
· [Catalogue rank certificates](../lean/WitnessMixedDoublesRank.lean)
· [Exact input list](../lean/WitnessProjectiveShiftCertified.lean)

Each case gives three first-round and six second-round
points. Of the 45 new points, six have a positive
direction. All six common scales fail the rational cube
test. For the catalogue lines `(32,135,183)` and
`(129,166,202)`, a positive second-round direction
satisfies the projected cubic yet forces the noncube
`666923885582390779688598401/1323333965340399377521`.
This certifies that a new positive point on the fourth
quotient can fail the simultaneous physical lift.
[Exact scan](../evidence/WitnessProjectiveShift.scan.jsonl)
· [Positive projected control](../lean/WitnessProjectiveShiftControl.lean)

## Reproduction

Run in the existing shared compute directory in the original environment
under the parent lease at Formal Conjectures pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessProjectiveShift.kernel.log)

