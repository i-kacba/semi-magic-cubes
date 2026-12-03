# A factor of three at the R16 Fermat edge

The fixed first row of roots is `k·(4989780, 6653040, 8316300)` and the
fixed first column is `k·(4989780, 4381019, 9226981)`. The normalized square
has cube sum 1 and least common denominator `9979560k).

## Local implication

Write `k=3t`, with `t>0`. The four signed interior roots `e,i,−h,−f`
have equal cubes and are units modulo every prime dividing `k`. All six
pairs have equal residues modulo 3 and modulo each prime congruent to
2 modulo 3. If there is one prime congruent to 1 modulo 3, at least one
pair has equal residues there too, since a cube fiber contains at most
three elements.

For any such common pair `X,Y`, `Q_three` gives
`X²+XY+Y²=3q` with `3∤q`. This `q` is coprime to every other prime of
`k` as well. Cancelling 3 and then using coprimality with `q` gives
`k³/3 ∣ X−Y`. The same implication holds for any number of split primes
if a common pair is supplied. [Local proofs](../lean/WitnessFermatThree.lean)

## Complete exclusion

For each oriented signed pair, let `D=(X³−Y³)/k³` be the positive fixed gap
from R18. Writing `X−Y=9t³s` gives `D=sq` and `q≡1 (mod 3)`. The
discriminant and sign tests use

```text
4(D/s) − 27(t³s)² = (X+Y)²
27(t²s)³ ≤ 4D
```

The kernel checks every positive divisor `s` of each gap with
`D/s≡1 (mod 3)`, and every `1≤t≤⌊√(cap/s)⌋`, where
`cap=⌊∛(4D/27)⌋`. The signs require `|X+Y|>X−Y` for like signs
and `|X+Y|<X−Y` for opposite signs.
The six certificates exclude the required signs in their entire ranges.
This rules out all `k=3^j` with `j>0`, and all `k` divisible by 3
with any inert support and at most one distinct split prime.
[Coverage proof](../lean/WitnessFermatThreeArithmetic.lean)
[Six certificates](../lean/WitnessFermatThreeData.lean)
[Exclusion theorems](../lean/WitnessFermatThree.lean)

Lean 4.33.1 at Formal Conjectures revision `9097e2f9` checked both
exclusions with `propext`, `Classical.choice`, and `Quot.sound`.
[Axiom audit](../evidence/WitnessFermatThreeR19.kernel.log)

The Python run tested 18,635 divisor–multiplier pairs (4,976, 1,645,
5,881, 338, 2,109, and 3,686 in lexicographic signed-pair order).
It found no signed pair, eight-cube control, or full candidate.
[Search](../evidence/WitnessFermatThree.py) [Results](../evidence/WitnessFermatThree.search.jsonl)

## Next experiment

Apply the R18 discriminant to multipliers coprime to 3 with inert
support and one split prime. A pair can be chosen at that split prime,
and the inert primes preserve the choice. This suggests testing the full
nonmultiples-of-3 range allowed by the same bound, including the small
scales where a repeated root or a failed remaining cube must be checked.

## Reproduce

Run from the shared `src` directory in the original environment.

See the [Lean replay instructions](../LEAN.md).
