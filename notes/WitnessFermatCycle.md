# Four-cycle at the R16 Fermat edge

No witness closed at the two R16 triples of cube sum one.

## Exact closure and the bounded orbit

Place the marked roots in the first row `(a,b,c)` and first column `(a,d,g)`,
with `a=1/2` and leaf pairs `(2/3,5/6)` and
`(4381019/9979560,9226981/9979560)`. With middle root `e`, a fourth
intersection requires both `e³+f³=1−d³` and `e³+h³=1−b³`. The last cube is
then `i³=e³+d³−c³`. Lean checks necessity and sufficiency given the two
marked triples. [Closure theorem](../lean/WitnessFermatCycle.lean)

For each of the four choices of `b,d`, the candidate sections are generated
by the two marked points `(a, other leaf)` and `(1,−z)` on
`x³+y³=1−z³`, with `z=b` or `d`. The second is the additional signed section
available at cube sum one. The kernel checks all pairs of coefficients from
−5 through 5 in each section, using the explicit Weierstrass addition
formulas. The only possible positive common first coordinate is `e=a`.
That repeats a root. This scope concerns the stated coefficient box.
[Orbit certificate](../lean/WitnessFermatCycle.lean)

## An unbounded class of denominators

Let `L=9979560`. Clearing the marked roots at `L` gives the crossing
`6653040³+8316300³=4381019³+9226981³`. The existing factorization checker
certifies all integer completions of this crossing at that scale, with no
bound on the other roots or common sum. Each of the four possible
completions repeats a root. [Integral certificate](../lean/WitnessFermatCycleIntegral.lean)

For common denominator `kL` and common sum `(kL)³`, the opposite pair has
`f³−h³=k³Δ` with `Δ=210396786242092834141`. If `k³` divides `f−h`, put
`f−h=k³s`. Then `s` divides `Δ`, and positivity gives
`(k²s)³<Δ`. This leaves a finite test of the 256 divisors of `Δ` and
`1≤k≤⌊√(5947663/s)⌋`. The Python count is 5080 tests. Lean certifies
that the only possible pairs are the two at `k=1`, namely
`(6653040,4381019)` and `(9226981,8316300)`. Each first coordinate
already occurs on the marked boundary. [Complete check](../lean/WitnessFermatCycleInert.lean)

For each prime `p≡2 mod 3` dividing the extra multiplier `k`, a primitive
completion has `p∤h`. The Eisenstein norm `f²+fh+h²` is then a unit
modulo `p`, so if all prime factors of `k` are inert, `k³` divides `f−h`.
Lean also proves the primitivity condition when `kL` is the least common
denominator. Hence every anchored witness would require an extra factor
of `3` or a prime `p≡1 mod 3` in its least denominator multiplier.
[Least denominator](../lean/WitnessFermatCycleScale.lean)

## Next experiment

Handle `k=p^j` for split `p` by testing all six signed differences among
`e,−f,−h,i`. Their cubes coincide modulo `k³`. The formal four-in-a-cube-fiber
lemma gives a pair equal modulo `p`. For units and `p≠3`, that pair's
quadratic cofactor is a unit, so its difference is divisible by `k³`.
The six fixed gaps come from the four remaining line sums and the two
opposite differences. For a signed pair `X>Y` with difference `k³s`,
completing the square gives `12Δ/s−3(k³s)²=(6Y+3k³s)²`.
This supplies a finite test for each gap even when `Y<0`.
[Four-in-a-fiber lemma](../lean/WitnessFermatCycleScale.lean)

## Reproduce

From `src` in the original environment, through the shared slot.

See the [Lean replay instructions](../LEAN.md).
