# Split prime powers at the R16 Fermat edge

The fixed first row of roots is `k·(4989780, 6653040, 8316300)` and the
fixed first column is `k·(4989780, 4381019, 9226981)`. The common cube sum
is `(9979560k)³`. Write the unmarked roots in row order as `e,f,h,i`.

## Local implication

Let `k=p^j` for prime `p≠3` and `j>0`. In a completion, the signed roots
`e,i,−h,−f` have equal cubes modulo `k³`. When `k·9979560` is the least
common denominator of the normalized grid, at least one of the four roots is a
unit modulo `p`. The common cube residue then makes all four units. Some
pair has equal roots modulo `p`, since a cube fiber in a field contains at most
three elements. For that pair, `X²+XY+Y² ≡ 3X² (mod p)`, so `k³ ∣ X−Y`.
The selected pair may depend on `p`.

## Complete exclusion

For each oriented signed pair, its cube difference equals `k³D` with a
fixed positive integer `D`. If `k³ ∣ X−Y`, set `X−Y=k³s`. Factoring the
cube difference and completing the square gives

```text
s ∣ D
(k²s)³ ≤ 4D
12(D/s) − 3(k³s)² = (6Y + 3k³s)²
```

The kernel checks the factorizations, divisor coverage, the bound on `k` for
each divisor, and both signs of the discriminant square root. It excludes
all six signed pairs for `k≥7` with `k≡1 (mod 6)` under the divisibility
condition. The local implication supplies that condition when the least
denominator is `9979560·p^j`, for every prime `p≡1 (mod 3)` and every
`j>0`. [Final theorem](../lean/WitnessFermatPrimePower.lean)
[Coverage proof](../lean/WitnessFermatPrimePowerArithmetic.lean)
[Finite certificates](../lean/WitnessFermatPrimePowerData.lean)

Lean 4.33.1 at Formal Conjectures revision `9097e2f9` checked the proof.
The final theorem uses `propext`, `Classical.choice` and `Quot.sound`.
[Axiom audit](../evidence/WitnessFermatPrimePowerR18.kernel.log)

The Python run tested 28,498 divisor–multiplier pairs (1,408, 9,588, 1,654,
623, 14,189 and 1,036 in lexicographic signed-pair order). It found zero
pairs with the required signs, so there was no full candidate or eight-cube
control from this test. [Generator](../evidence/WitnessFermatPrimePower.py)

## Next experiment

Test `k=3^j` for `j>0`. The existing `Q_three` lemma gives exactly one
factor of 3 in the quadratic cofactor for an equal unit pair. Use
`X−Y=(k³/3)s` and test the resulting finite range `(k²s)³ ≤ 108D`.
For several split primes, the local argument may select different
pairs, so combining those divisibilities remains open.

## Reproduce

Run from the shared `src` directory in the original environment.

See the [Lean replay instructions](../LEAN.md).
