# Coupled ordinary step ratios at fixed cube gaps

R40 fixes two systems of horizontal and vertical cube gaps and searches
over the common starting cube. The source is each R39 right-gap pair and
its two aligned catalogue triples. Multiply the roots by 7 for seed 13
or 1677 for seed 14. Order the two catalogue triples by their first root.
Their first and outer cube gaps are `H,K`. In the middle column, the two
scaled catalogue roots followed by the scaled R39 root give `V,W`.
The least corner cube in this calibration is `T₀`.
[R39 inputs](WitnessComplementaryGapKeys.md)

| Catalogue seed | H | K | V | W | T₀ |
|---|---:|---:|---:|---:|---:|
| 13 | 65722573 | 8185174669 | 258724557 | 3383032393728 | 8365427 |
| 14 | 961332631484589 | 7304232999693357 | 3986233979737464 | 222448599506877056 | 57382926843411 |

Let `C=(0,H,K)` and `R=(0,V,W)`. Every cell is
`T+Rᵢ+Cⱼ` for one unknown positive rational `T`. The finite condition is
that at least one of the three rows and at least one of the three columns
has an allowed ordinary step ratio `p/q=(Z−Y)/(Y−X)`. Each axis allows all
coprime `1≤p,q≤32` and the two marked ratios below. The nine roots may
have arbitrary numerator and denominator. For the new scope, take
`T≠T₀`. R39 fixed the six catalogue cells and bounded the denominators
of two additional roots. Here changing `T) changes that fixed corner
and moves all nine cube values. Each `T₀` appears once as a calibration.
[Finite key and coverage theorems](../lean/WitnessCoupledStepRatios.lean)

| Seed | Axis | Marked `(p,q)` | Keys | Strict window | Positive square branch | Cube scale |
|---|---|---|---:|---:|---:|---:|
| 13 | Rows | (192,7), (228,31) | 649 | 82 | 2 | 2 |
| 13 | Columns | (4329,7), (4773,91) | 649 | 12 | 2 | 2 |
| 14 | Rows | (32,7), (56,37) | 648 | 281 | 2 | 2 |
| 14 | Columns | (193903,15093), (217891,35217) | 649 | 115 | 2 | 2 |

## Exact intersection

For one line, put `v=p+q`, `t=(Y−X)/q>0` and `u=X/t`. Then
`(u+q)³−u³=H/t³` and `(u+v)³−u³=K/t³`, using that axis's gaps.
The strict window is `Hv<Kq` and `Kq³<Hv³`. Eliminating `t³`
gives the quadratic in `u` with coefficients
`A=3(Kq−Hv)`, `B=3(Kq²−Hv²)` and constant `−C=Kq³−Hv³`.
In this window `A,C>0`, so the positive root uses the positive
square root of `D=B²+4AC`. Test the integer square, then test
`H/((u+q)³−u³)` for a rational cube by testing its reduced numerator
and denominator. This yields the starting cube of the line.
[Existing slope criterion](../lean/RowSlopePositive.lean)

For each retained row start subtract each possible `Rᵢ`. For each
retained column start subtract each possible `Cⱼ`. Intersect the two
positive sets of `T` exactly. `maps_to_common` maps every positive
cube grid in the stated scope to this intersection, including every
placement of the row and column that supply the two bounded ratios.
`six_sums` verifies the conversion to a semi-magic square. The scan
checks the exact rational cube, positivity and distinctness conditions
on all nine values for every join.

The only positive square branches come from the marked ratios. Both
systems have a single common base, their calibration `T₀`. Each has
nine distinct positive values, with eight rational cubes. The value in
the first column of the last additive row fails the exact cube test in
both systems. There are zero new common bases and zero full witnesses.
[Seed 13 scan](../evidence/WitnessCoupledStepRatios.13.scan.jsonl)
· [Seed 14 scan](../evidence/WitnessCoupledStepRatios.14.scan.jsonl)

## Certificate

`keys_exact`, `lift_of_line` and `maps_to_common` supply completeness.
Both numerical modules verify the exact square outputs, the cube-scale
rosters, the join, and the eight cubical cells of the calibration.
`no_grid` states the exclusion directly in terms of all nine positive
rational roots, the gaps and the two allowed ratios.
[Seed 13](../lean/WitnessCoupledStepRatios13.lean) · [Seed 14](../lean/WitnessCoupledStepRatios14.lean)
· [Pin, SHA-256 and axioms](../evidence/WitnessCoupledStepRatios.kernel.log)

Reproduce in the original environment from `src` under the shared slot and the
Formal Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1).

See the [Lean replay instructions](../LEAN.md).

The next generator can use the two known points on each quartic
`y²=D(p/q,1)`. A parabola through one point with matching tangent
and through the second point gives a fourth intersection by Vieta
whenever the square of the parabola minus the quartic has degree four. Its rational ratio can
then be tested for a cube scale and joined across the two axes.
