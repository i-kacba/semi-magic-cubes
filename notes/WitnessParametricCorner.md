# Corner closure on families recognized in the round-13 forms

The 4,315 saved primitive forms in [the round-13 input](../evidence/witness_fixed_sum.eight_cube.jsonl) give a
concrete mixed-secant family. There is still no nine-cube witness.

## Recognizing the families

Write the original square as `[C, u³, v³; w³, f³, g³; z³, h³, k³]`. The additive grid with
the missing corner at the lower right has root rows `[w,u,k], [v,z,f], [h,g,·]`. In Euler's
coordinates this sets `(a,b,c,d) = (w,z,u,v)`. If `μ = (a+b)/(c+d)`, `x = a−b` and `y = c−d`,
then the Euler parameters and the common root scale are

```text
δ = x + μy
λ = 2(1−μ³)/δ
p = (μ²x+y)/δ
q = λ(c+d)/6.
```

`inverse` proves that `δ` is usable on each positive crossing with four distinct roots, that
`p²+3q² = μ`, and that Euler's four roots are `(λa, λb, λc, λd)`.
[Lean](../lean/WitnessParametricCorner.lean)

[The exact rational classifier](../evidence/WitnessParametricCorner.py) checks, on each of the two
elliptic curves, every (mM_0+nM_1) with coefficients from −2 through 2. Of the 4,315 forms,
647 match on neither axis, 1,053 on the column only, 1,276 on the row only, and 1,339 on both.
The pair `(M₀+M₁, −M₀′+M₁′)` matches 729 forms, including 40 on the line `p=1`. The pair
`(M₀−M₁, −M₀′+M₁′)` matches 502 forms, including 410 on `μ=4/3`, the previously searched
genus-four family. These counts describe the saved records and the stated coefficient box.

## The mixed-secant pencil

Restrict the 729-form family to `p=1+L s, q=s`. After dividing out the common scale `s`,
the starting rectangle is the twisted cubic of §15 in [the search record](witness_search.md).
`mixed_family` and `mixed_corner` prove the additive identities and give the missing cube
as `F(L,s)/(6s)³` with `F = cornerPoly`. For a positive, distinct specialization, finding
a rational cube at the missing cell suffices by `official_of_rat_grid`.
[Lean](../lean/WitnessParametricCorner.lean) · [conversion to the official target](../lean/WitnessSearch.lean)

[The PARI calculation](../evidence/WitnessParametricCornerPencil.py) gives `degₛ F=15`, leading coefficient
`−(L²+3)⁹`, constant term `18³`, and
`discₛ F = const · (L²+3)⁷⁸ · D(L)` where `D` has degree 102 and the constant is nonzero.
`discriminantFactor_nonzero` certifies that the reported factor `D` has no rational root by checking
all projective residue classes over `F₅`. The residues for `[0:1]` through `[4:1]` and `[1:0]`
are `3, 2, 2, 1, 4, 2`. The discriminant identity itself is a PARI result. With that identity,
every rational `L` gives 15 simple finite branch points, with the denominator at zero and the
order at infinity divisible by three. Riemann–Hurwitz gives genus 13 on the entire pencil,
including the previously omitted slopes `L=±3`. This calculation concerns the constant-`L`
fibers. Other curves through Euler's parameter plane remain open.
[Modular certificate](../lean/WitnessParametricCornerDiscriminant.lean)

## Complete exclusion at small reduced numerators

On the line `p=1`, divide the eight roots by three. The positive column sign gives the missing
value `cornerZero(s) = uX(s)³ + ((2s²+1)/s)³ − a0(s)³`. Taking `s=1/n` and multiplying by
`(2n⁴)³` gives the integer `reciprocalNum(n)`. Its cube root has polynomial approximation
`Q(n) = 2n⁵ + 4n³ − 7n²/12 + 3n − 29/12`. For all integers `n≥17`, the scaled value
`12³ · reciprocalNum(n)` lies strictly between `(12Q(n)−1)³` and `(12Q(n))³`.
These are consecutive integer cubes. Lean proves the two inequalities by expansion in
`n−17` and `n−2`, and exhausts `2≤n≤16` with the existing modular criterion.
At `n=1` a cell repeats. The `s=1/n` sequence accounts for 25 of the 40 saved forms
on `p=1` in the mixed-secant family. [Lean](../lean/WitnessParametricCorner.lean)

The same method works at reduced `s=k/n` with `k=2,3,4`. The scaled integer is
`(2kn⁴)³ · cornerZero(k/n)` and the comparison uses `12k⁵Q(n/k)`. The respective
thresholds for the consecutive-cube inequalities are `n=256,1793,8825`. Below each threshold,
the Lean decision procedure covers every reduced denominator `n≥2k`.
The positivity condition `c0(s)>0` requires `s<1/2`, so this proves that the positive
mixed-secant branch over `p=1` has no cube corner for any reduced numerator at most four,
at any denominator. The 40 saved forms on that branch have numerators `1,2,3,4` with
multiplicities `25,10,2,3`. [Lean](../lean/WitnessParametricCornerSmallNumerators.lean)

## Reproduce

From the shared `src` in the original environment, run every command through the existing `bin/slot`.

See the [Lean replay instructions](../LEAN.md).
