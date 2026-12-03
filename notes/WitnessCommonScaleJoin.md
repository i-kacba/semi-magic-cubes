# Coupling positive branches under a common scale

R43 uses the two fixed gap systems of R40. Each axis takes its two
marks and every positive square branch in the exact R41 and R42 lists.
Branch extraction performs no cube-scale test. For a ratio `r`, write
the three cube values of a line as
`τu³, τ(u+1)³, τ(u+1+r)³`, with `u,τ>0`. The two differences must
be the prescribed first and outer gaps of that axis.
[Gap systems](WitnessCoupledStepRatios.md)
· [R41](WitnessParabolicResidual.md)
· [R42](WitnessThreePointParabolas.md)

## Labelled join and normalization

Let `R=(0,V,W)` and `C=(0,H,K)`. For every horizontal profile
and each row index `i`, use the label with inferred least value
`T=τₕuₕ³−Rᵢ` if `T>0`. For every vertical profile and each column
index `j`, use the label with `T=τᵥuᵥ³−Cⱼ` under the same test.
This covers all nine placements for each pair of profiles. Match
labels by their exact common `T`.

On a match, the unscaled shared value is `s=T+Rᵢ+Cⱼ`. If
`a` and `b` are the corresponding rational shape roots, then
`τₕa³=s=τᵥb³`. Thus `τₕ/τᵥ=(b/a)³`. The scan verifies
that exact cube quotient and divides all values by `s`. The
five cells on the intersecting lines are cubes of rational root
ratios, with shared cell 1. The four forced cells are each tested
for an exact rational cube. The scan verifies positivity, pairwise
distinctness and the six sums of the standard reshuffling.
[General completeness and normalization](../lean/WitnessCommonScaleJoin.lean)

The completeness theorem admits any positive rational multiplier
`scale` of the entire additive array `T+Rᵢ+Cⱼ`. It places no
root-height limit. For a selected row and column, the actual root
step ratios must be in the enumerated positive profile lists.
`profile_unique` and `start_of_scaled_line` prove that their
normalized starts are forced by those ratios even at an arbitrary
common scale. `every_scaled_grid_maps` then puts every such grid
in the labelled join. Dividing by the shared value preserves
rational cubicality for every cell of a full grid.

## Result

| System | Horizontal profiles | Vertical profiles | Positive row labels | Positive column labels | Labelled matches | Matches in a new cube class |
|---|---:|---:|---:|---:|---:|---:|
| 13 | 16 | 18 | 20 | 36 | 4 | 0 |
| 14 | 12 | 13 | 14 | 28 | 4 | 0 |

All eight matches are at the two R40 least values, `8365427` and
`57382926843411`. Each has row index 0 or 1 and column index 1 or 2
in the additive chart, with indices starting at zero. Each row or
column label comes from a mark. All their shared values are already
rational cubes. On such a match any common multiplier yielding a
cube at the intersection must itself be a rational cube, by
`previous_scale`. The larger theoretical scope gave zero additional
matches in this finite experiment.

Exactly three of the four forced cells of every match are cubes.
The failed cell has indices `(2,0)` and unscaled value `T+W`,
namely `3383040759155` or `222505982433720467`. The eight labels
are normalized versions of two previously saved eight-cell controls.
The search found zero full witnesses.
[System 13 labelled scan](../evidence/WitnessCommonScaleJoin.13.scan.jsonl)
· [System 14 labelled scan](../evidence/WitnessCommonScaleJoin.14.scan.jsonl)

## Certificate

The four axis modules verify the exact profile lists obtained from
the two marked ratios, the four R41 keys, and the 20 R42 keys.
`join_checked` identifies the complete labelled intersection.
`normalized_checks` verifies the relative cube classes, old
classes, positivity, distinctness and forced-cell cube tests.
`normalized_sums` verifies the six sums after reshuffling, and
`no_grid` states the exclusion at arbitrary positive common
scale for this exact menu.
[Two-system certificate](../lean/WitnessCommonScaleJoinCertified.lean)
· [Pin, SHA-256 and axioms](../evidence/WitnessCommonScaleJoin.kernel.log)

Run in the original environment from `src` under the shared slot at Formal
Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1).

See the [Lean replay instructions](../LEAN.md).
