# Projective join of archived four-cycles

The input contains the 4,315 rows of `witness_fixed_sum.eight_cube.jsonl`,
Boyer's published example at sum `241801435`, the marked R21 example
at `549215659`, and the three retained R24 controls. The R24 roots
are first cleared to integers with their common root denominator.
The Lean manifest assigns indices 0 through 4314 to the archive
in file order, then 4315 through 4319 to the five additional inputs
in the stated order. The generator reads the archive and rational
controls into the manifest. The Lean checks operate on those
manifest entries and verify index coverage, eight positive distinct
roots, and the sums of the four complete lines.
[Integer archive](../evidence/witness_fixed_sum.eight_cube.jsonl)
[Boyer's source](http://www.multimagie.com/English/SquaresOfCubes.htm#3x3)
[R24 controls](../lean/WitnessVaryingTradesControls.lean)
[Input generator](../evidence/WitnessCommonSumJoin.py)
[Lean manifest validator](../lean/WitnessCommonSumJoinCertified.lean)

## Exact class separation and alignment

Write each input sum as `S=d k³` and divide its eight roots by `k`.
The integer factorizations used to suggest `d,k` have no role in
the proof of completeness. Lean checks the scale identity and
verifies that the representatives have distinct signatures at 16
primes congruent to 1 modulo 3.

At each selected prime `p` the representatives are units. If their
ratio is a rational cube, its reduced numerator and denominator
are both units modulo `p`. Raising the equality to
`(p−1)/3` cancels their cubed contributions by Fermat's theorem.
Thus equal cube classes must have equal signatures. The kernel
verifies a strictly increasing list of encoded signatures, so no
possible cross-group alignment is omitted.
[Separation proof](../lean/WitnessCommonSumJoin.lean)
[Archive coverage](../lean/WitnessCommonSumJoinCertified.lean)

The 4,320 inputs give 4,318 sum classes. Boyer's grid duplicates
archive index 0 and the marked R21 grid duplicates archive index 4
after a marked symmetry. In each class all aligned copies have
the same unordered set of four complete lines.
These line sets canonically encode the marked cycle up to swapping
the two lines in either orientation and transposing. The one aligned
cycle in each class peels to empty in the computational scan.
The Lean exclusion uses the fact that nine distinct roots in a
semi-magic square require six distinct lines, whereas the aligned
union in each class has four.
[Search results](../evidence/WitnessCommonSumJoin.search.jsonl)

## Alternative move at the same sum

For the first representative of every class, take the two complete
rows and the two complete columns in turn. Match one triple to the
other in every order. A match between `u_i` and `v_{s(i)}`
forces a value `S−u_i³−v_{s(i)}³`. Its cube root, if rational,
is integral in the original scale. The full search tests all
six bijections of three indices for each of the two line pairs,
for 51,816 placements. The computational scan found 22,254
placements with three positive forced values, and 8,636 original
matchings with two cubes and eight distinct cube roots.

The kernel checks that no placement has three positive rational
cubic values. Two positive cubic values with eight distinct roots
require the original matching, so this move yields no independent
eight-cube control. This scope covers the two opposite-line pairs
of each representative in the manifest.
[Rematching proof](../lean/WitnessCommonSumRematch.lean)
[Rematching results](../evidence/WitnessCommonSumJoin.rematch.jsonl)

The pinned check completed all eight data modules and the aggregate
module. The axiom audit reports only `propext`, `Classical.choice`
and `Quot.sound`. The archive coverage theorem proves that the
recorded indices are a permutation of `List.range 4320`.
[Lean axiom audit](../evidence/WitnessCommonSumJoinR25.kernel.log)

## Next experiment

Use the larger rational rosters of R24 and complete each unordered
pair of existing roots at its common sum. The forced third value
`S−u³−v³` tests whether a new line can enter a roster with two
existing contacts. Then compare six-line supports in the enriched
roster before extending it further.

## Reproduce

From `src` in the original environment, with the shared lease active and the
pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1).
The input archive has SHA-256
`de27057c745f7f8803d05f16d060473482fe1ad528378c3f27a1af0754301b29`.
The three rational controls are read from
`WitnessVaryingTrades.enriched.jsonl`, SHA-256
`d038b2c9308e5c1adbfeb2f60f8798f734f14faed2a11ea3c3abdfae3fc2321b`.

See the [Lean replay instructions](../LEAN.md).
