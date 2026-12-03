# Moving the open cell of the R50 control

The R50 control has an open cell at additive position
`(2,2)`. Its two complete rows include its new right arm,
and its two complete columns include its new bottom arm.
Keep either pair of complete lines. In each orientation,
choose `{0,2}` or `{1,2}` for the pair of known cells of
the new third line. This moves the open cell to position
1 or 0 of that line while retaining the six fixed roots.
[Source and six sums](../lean/WitnessDoubleArmControl.lean)

## Exact range

Sort the two selected positions by the roots on the first
fixed line. This is the `(lo,hi)` order on both fixed lines,
because their cube gaps agree. For the first line `A` put

\[
D=A_{hi}^3-A_{lo}^3,\qquad
E=A_{hole}^3-A_{lo}^3.
\]

The two fixed lines give marks `U,V` on `Y³−X³=D`. The
candidate replacement is `(X,Y)` in positions `lo,hi`, with
forced ninth value `X³+E`. Reversing the chosen pair gives
the same increasing order. Both orders of the two marks
are already present in the operations. Exchanging the axes
gives the other orientation. The old pair `{0,1}` leaves
the hole in place and lies outside this move.

R48 used one chord on the original R47 strips with a
catalogue mark or another fixed-line mark. R50 varied both
arms of each fixed rectangle by mixed doubles. Here each
active difference uses one of the moved R50 arms, and the
six retained roots fix the other shift. No new gap has a
positive rational cube ratio to any of the 641 distinct
old gaps compared, namely the R46 classes, the R48
placements and both axes of the R50 charts. The kernel
also checks the absence of rescaling against the two
original R50 control gaps and the absence of R46
catalogue points on the four new curves.
[Prior scopes](WitnessReverseHole.md)
· [R50 scope](WitnessDoubleArm.md)
· [Kernel gap checks](../lean/WitnessMovedArmCertified.lean)

In the first round, add each of the two marks to both
signs of each mark, including tangents where appropriate.
In the second, add each original mark to both signs of
each new first-round point. Keep both signs of every
finite result. Remove duplicates, the two originals and
all earlier outputs. Lean covers both orientations and
both hole placements, the membership of each finite
output, and the preservation of the active difference.
[Enumeration](../lean/WitnessMovedArm.lean)

## Result

Each of the four curves gives 8 first-round and 14
second-round points. There are 21 positive arm occurrences
and 20 positive distinct eight-root arrays with positive
forced values distinct from the known cubes. The global
rational cube test fails for all 20. The kernel exclusion
uses the necessary numerator residue test and exact
rational cube extraction. A passing cube would be checked
for positivity, distinctness and the six sums after the
standard permutation.
[Exact scan](../evidence/WitnessMovedArm.scan.jsonl)
· [Exclusion](../lean/WitnessMovedArmCertified.lean)


## Two controls for local cubeness

The R50 ninth value is a cube over the nine primes in its
residue sieve. For each nonzero rational candidate at one of
these primes, remove its exact power of the prime. The local
cube condition is that the valuation is a multiple of three
and the remaining unit is a cube modulo the prime. The
unit criterion follows from Hensel since none of these
primes is 3. This also handles poles and the R50 case at
37, where the original valuation is three.

Moving the hole while holding the six cubes fixed does not
preserve local cubeness automatically. In the retained
first-round replacement on the rows, the ninth value is
55 modulo 61. This is a unit noncube, whereas the old value
is 9 modulo 61. Conversely, exactly one moved-hole trial
in the finite scope keeps all nine local cube conditions.
It comes from the transposed chart with the two roots
placed in positions 2 and 1 in the second round. Its ninth
value has valuations −3 at 7 and 3 at 37. The respective
units are 6 and 29 modulo those primes. The exact rational
value still fails the cube test. These two examples distinguish
the local behaviour of two moves without varying the
test primes or weakening the treatment of poles. Lean
checks both memberships, eight-root positivity and
distinctness, the required unit reductions, the two
rational noncubes and all six sums after permutation.
[Both controls and unit reductions](../lean/WitnessMovedArmControl.lean)

## Reproduction

Run in the existing shared compute directory in the original environment,
under the parent lease at Formal Conjectures pin
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

See the [Lean replay instructions](../LEAN.md).

[Lean version, SHA-256 and `#print axioms`](../evidence/WitnessMovedArm.kernel.log)
