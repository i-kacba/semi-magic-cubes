# Parabolas through three distinct discriminant points

R42 uses the four axes of R40. Each input list has the two R40 marks
followed by the four distinct R41 residual abscissae, with their
positive ordinates. Each unordered triple of the six abscissae includes
a residual point from R41. A triple has four sign patterns after fixing
the first ordinate positive. This covers one generation of 80 operations
per axis. The axes retain their R40 gaps and scales.
[Gap systems and marks](WitnessCoupledStepRatios.md)
· [R41 residuals](WitnessParabolicResidual.md)

## Exact residual and duplicate removal

For `P=(x,y)`, `Q=(z,w)), and `R=(v,s)`, put `j=z−x` and
`k=v−x`. The unique degree-at-most-two interpolant is

```text
m = (w−y)/j
n = (s−y)/k
a = (n−m)/(k−j)
b = m−aj
F(t) = y+b(t−x)+a(t−x)²
```

In the variable `t−x`, the leading and cubic coefficients of
`F²−D` are `A=a²+3H²` and `B=2ab−12H(K−H)+12H²x`. Thus the fourth
abscissa is `r=x−B/A−j−k`. Lean proves
`F(t)²−D(t)=(t−x)(t−z)(t−v)A(t−r)`. Since `H>0`, the
residual is finite in every case. Uniqueness removes the six orders of
the input triple. Simultaneous ordinate negation sends `F` to `−F`
and leaves `r` fixed, so the four selected signs cover all eight
assignments. Before the scale test, discard abscissae already in the
input list and merge exact repetitions across triples. Keep positive
ratios. Every retained ratio is outside the R40 box.
[Exact intersection, signs and enumeration](../lean/WitnessThreePointParabolas.lean)

## Exact scale test and two-axis result

| System | Axis | Operations | Known abscissa | Distinct fresh ratios | Positive square branches | Cubical scales |
|---|---|---:|---:|---:|---:|---:|
| 13 | Horizontal | 80 | 30 | 20 | 13 | 0 |
| 13 | Vertical | 80 | 30 | 20 | 15 | 0 |
| 14 | Horizontal | 80 | 30 | 20 | 8 | 0 |
| 14 | Vertical | 80 | 30 | 20 | 8 | 0 |

The scan uses the positive branch and checks the reduced numerator and
denominator of each scale for exact cubes. The kernel confirms the
negative tests using certified modular noncube residues of either
integer, with the exact cube test available as a fallback. The residual
ratios and their positive branch scales are stored in the scan output.
[System 13 scan](../evidence/WitnessThreePointParabolas.13.scan.jsonl)
· [System 14 scan](../evidence/WitnessThreePointParabolas.14.scan.jsonl)

Each axis roster retains its two cubical marks. A positive grid with an
allowed horizontal and vertical ratio must have a common starting cube
in the two rosters after allowing every position of the marked or
generated lines. The only matches are the R40 calibrations at
`8365427` and `57382926843411`. The values in their missing cells
are `3383040759155` and `222505982433720467`, respectively. Both fail
the exact cube test. There are zero new common starting cubes and zero
full witnesses. The two eight-cell calibrations were already recorded
in R40. [Coupling, forced cells and exclusions](../lean/WitnessThreePointParabolasCertified.lean)

## Certificate

`raw_exact` and `signs_covered` cover the canonical menu and every
sign assignment. `intersection_exact` excludes other affine
intersections for each parabola. `fresh_exact` expresses exact
membership after the filters. All four axis modules verify the six
input points, 80 operations, 30 hits on known abscissae, the exact new
key lists, scale tests, and final rosters. `residual_ratio_allowed`
turns a generated ratio into its reduced key, and R40's
`maps_to_common` maps every positive witness in the paired scope
into the certified intersection. The root heights are unrestricted
within this finite choice of ratios.
[Kernel, pin and SHA-256](../evidence/WitnessThreePointParabolas.kernel.log)

Run in the original environment from `src` under the shared slot at Formal
Conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
(Lean 4.33.1).

See the [Lean replay instructions](../LEAN.md).
