# Tangent parabolas on the discriminant quartics

R41 takes the two marked ordinary step ratios on each of the four R40
axes. The gaps and the normalization of the two systems are as in R40.
For each fixed axis there are two orders of the marks and four sign
choices for their ordinates. Each operation uses one tangent and one
ordinary incidence. The scope is these 32 operations and the two
coupled searches obtained by adjoining their residual ratios to the
marks. The result uses one generation from the marks. All 16 residual
ratios are outside the R40 box and differ from the marks on their axis.
[Gaps and marked ratios](WitnessCoupledStepRatios.md)

## Exact residual

With the primitive steps normalized to `1,1+r`, the discriminant is

```text
D(r) = 12HK(1+r)r² − 3(H(1+r)²−K)².
```

For `P=(x,y)` and `Q=(z,w)` on `Y²=D(r)`, let `j=z−x`.
The unique centered interpolating polynomial is
`F(r)=y+m(r−x)+a(r−x)²`, with
`m=D′(x)/(2y)` and `a=(w−y−mj)/j²`.
The calculation assumes `j≠0` and `y≠0`. These conditions hold for
all 32 ordered signed inputs.

The leading coefficient of `F²−D) is `A=a²+3H²>0`. Its cubic
coefficient in the centered variable is
`B=2ma−12H(K−H)+12H²x`. Hence the fourth intersection has
`r₄=x−B/A−j`. Lean proves the exact factorization
`F(r)²−D(r)=(r−x)²(r−z)A(r−r₄)). In this scope the residual is
always finite. A degree drop or identical quartic component would
require `A=0`. Simultaneously negating both ordinates gives the same
residual abscissa and the opposite ordinate. Both sign choices are
included in each ordering.
[Uniqueness, exact intersection and operation coverage](../lean/WitnessParabolicResidual.lean)

## Scale and coupled result

Use the strict positive window and positive square-root branch from
R40. For a reduced residual ratio `p/q`, the normalized scale is
`(Y−X)³`, so it is `q³` times the scale of the primitive step `q`.
The exact cube test is invariant under that factor. Scale equality
with a mark is tested separately. With a fixed first gap, equal
positive normalized scales force the same normalized first root.

| System | Axis | Signed operations | Distinct residual ratios | Positive square branches | Same normalized scale | Cubical scale |
|---|---|---:|---:|---:|---:|---:|
| 13 | Rows | 8 | 4 | 1 | 0 | 0 |
| 13 | Columns | 8 | 4 | 1 | 0 | 0 |
| 14 | Rows | 8 | 4 | 2 | 0 | 0 |
| 14 | Columns | 8 | 4 | 3 | 0 | 0 |

The extended rosters retain only their marks. Intersect the two lists
of translations by subtracting every transverse offset, as in R40.
Equality of the inferred starting cube `T` makes the two axes
prescribe the same missing value `T+W` in the calibration placement.
The only common starting cubes are the old calibrations
`8365427` and `57382926843411`, one per system. Both were
tested at all nine cells. The missing value in the last additive
row and first column fails the exact cube test in each calibration.
The additive layout has the six equal sums after reshuffling.
There are zero new common starting cubes and zero full witnesses.
[System 13 scan](../evidence/WitnessParabolicResidual.13.scan.jsonl)
· [System 14 scan](../evidence/WitnessParabolicResidual.14.scan.jsonl)

In the horizontal axis of system 13, the markers have cubical scale
and the residual ratio `211069360346628/51324657712759` has a
positive square branch with noncubical scale. This falsifies the
implication that a finite residual positive branch preserves the
cube-scale property of its two marks. It is a discriminant-curve
control. The two eight-cell calibrations were already in the inputs.
[Exact counterexample](../lean/WitnessParabolicResidual13.lean)

## Completeness and reproduction

`operations_exact` and `new_intersection_covered` cover both
orders and signs and every unmarked affine intersection. Each
numerical module checks the input incidences, exact residual keys,
positive scales, absence of cubical lifts, and the final common cube.
For a full grid in this scope, `generated_ratio_allowed` turns its
residual ratio into a listed key. R40's `maps_to_common` maps its
least cube to the join, with all possible positions of the two
selected lines included. `no_grid` gives the finite exclusion
for either system with unrestricted rational root heights.
[System 13 certificate](../lean/WitnessParabolicResidual13.lean)
· [System 14 certificate](../lean/WitnessParabolicResidual14.lean)
· [Pin, SHA-256 and axioms](../evidence/WitnessParabolicResidual.kernel.log)

Run in the original environment from `src` under the shared slot at Formal
Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1).

See the [Lean replay instructions](../LEAN.md).
