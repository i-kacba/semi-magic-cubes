# One cube gap with non-split denominators

Lean file: [OneGapDenominator.lean](../lean/OneGapDenominator.lean). It imports `RationalGapDenominator`,
uses standard axioms only, and has no `sorry` or `native_decide`
([log](../evidence/one_gap_denominator_lean.log), a clean sequential build of CubeRectangle →
RationalGapDenominator → OneGapDenominator, Lean 4.33.1).

**Hypotheses.** `x y : ℚ` with `0 < x < y`, `y³ − x³ = H` for `H : ℕ`, and every prime of `x.den`
`≢ 1 (mod 3)`.

**Complete lists of `x`.**

| `H` | Theorem | `x` | `t` (`H ≤ t³`) |
|---|---|---|---|
| 1147627 | `h1147627` | `47/10, 72, 165, 618` | 105 |
| 4118877 | `h4118877` | `51, 72, 115, 675` | 161 |
| 235655784 | `h235655784` | `72, 115` | 618 |
| 231536907 | `h231536907` | `165, 178` | 615 |
| 240597 | `h240597` | `51, 162` | 63 |

**Reusable criterion.** `mem_search (ht : H ≤ t ^ 3) … : (x.num.toNat, x.den) ∈ search H t`.
For a new `H`, evaluate `search H t` with `decide +kernel` and read off the list, as
`search_1147627` does.

**How the search works.**

1. `y.den = x.den = d`, because adding an integer keeps the denominator (`Rat.add_natCast_den`).
2. Put `u = d x`, `v = d y` and `w = v − u > 0`. Then `w·(3u² + 3uw + w²) = H d³`.
3. `inert_dvd` is `Scaled.inert_congr` for one pair, built from `root_congr`,
   `root_congr_three`, `Q_three` and `Q_not_dvd`. It gives `d³/c ∣ w`.
4. `w³ < H d³ ≤ (t d)³`, so `w < t d`. Together with `d³ ≤ 3w` this gives `d² < 3t`.
5. `search` runs `d ≤ √(3t)` and `w = (d³/c)·k < t d` with `w ∣ H d³`. With `N = H d³ / w` it
   recovers `u = (s − 3w)/6`, where `s = Nat.sqrt(3(4N − w²))`. It keeps `(u, d)` when `s² = 3(4N − w²)`,
   `3w < s`, `6 ∣ s − 3w` and `gcd(u, d) = 1`.

**Scope.** The search does not filter `d` by its primes, so its output is a superset. A pair
whose `d` has a prime `≡ 1 (mod 3)` could appear for other `H`; for the five gaps above there is
none. The kernel evaluates core `Nat.sqrt`, despite its well-founded recursion, in well under a
second. Each search takes 126–1242 steps. The concrete theorems state only the lower endpoint
`x`; the upper endpoint is `y = (u + w)/d`.
