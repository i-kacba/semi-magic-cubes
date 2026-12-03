# Joining on upper root ratios

The inputs are the complete R32 representation lists for
`1 ≤ b ≤ 2048`, `b ≠ 618`, together with the list for `b=2241`.
Keep all 53 gaps with multiple representations. Each of the four
three-representation gaps supplies two complete rows of an
additive cube grid. Either row can serve as the common row.
The three chosen columns inherit their order from the lower
roots because a positive cube shift preserves order.
[Input roster and completeness](WitnessGapJoin.md)

For each triple and each pair of columns, match the ratio of
the two roots in the chosen primary row to the corresponding
ratio on one side of a secondary pair. Test lower-to-upper,
upper-to-lower, and upper-to-upper. The first and third
placements give a negative shift for the proposed third row.
For each of the 12 upper primary ratios, also query the entire
R31 rectangle graph to allow a shift of either sign. R32
already checked the lower primary ratios in that graph.
[R31 graph](WitnessTaxicabGraph.md)

The 36 roster queries gave zero lower-to-upper hits, zero
upper-to-lower hits and 12 upper-to-upper hits. Each of those
12 matches used the same two representations as the query.
The graph gave zero hits. For every match, the scan computed
the forced ninth value and checked the six sums. The third
row repeated the known lower row, including its forced cell.
The search yielded zero eight-cell controls and zero witnesses.
[Scan](../evidence/WitnessUpperGapJoin.scan.jsonl)

`matched_scope` proves the classification for every ordered
two-column choice in every triple of the exact R32 scope above.
`no_upper_archive` excludes every generated R31 edge at a tested
upper ratio. `self_upper_repeats` proves the row repetition,
including the forced cell, directly from the two fixed-gap
equations.
[Kernel declarations](../lean/WitnessUpperGapJoinCertified.lean)
[Pin, SHA-256 and axioms](../evidence/WitnessUpperGapJoin.kernel.log)

The next experiment can use the two complete rows at `b=2241`
as starting points on the fixed-column-gap curve
`Y³−X³=225³−188³`. Generate additional positive rational pairs
on that curve, then test `X³+2241³−188³` as the forced ninth
value. This introduces new pairs with denominators into the
same two full rows.

## Reproduce

From `src` in the original environment with the shared lease active and
Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1), using the saved R31 and R32 inputs.

See the [Lean replay instructions](../LEAN.md).
