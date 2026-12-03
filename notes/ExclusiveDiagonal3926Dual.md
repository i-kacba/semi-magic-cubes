# Dual descent for `(1,151,26)`: factorization, local conditions and surviving classes

This round works on the cover `H : a³ − b³ = 31408 w³` of `E : y² = x³ + 15704²`, where
`31408 = 2⁴·13·151`. Primitive points of `H` with `w ≠ 0` come from
`ExclusiveDiagonal3926DescentCover.lift_H`. The round proves the Eisenstein factorization of
`X = a − ηb`, the local conditions at 2 and 151, and that exactly three dual classes survive, each
of them attained. It also proves `Weak3` from three remaining statements, one per class.

Everything is kernel-checked with Lean 4.33.1, standard axioms only, no `sorry` and no
`native_decide`. Finite checks use `decide` / `decide +kernel`. Builds, hashes and
`#print axioms` are in [ExclusiveDiagonal3926Dual.log](../evidence/ExclusiveDiagonal3926Dual.log).

## Proved

Notation: `η = ζ₃`, `λ = η − 1`, `π₁₃ = −3 + η`, `π̄₁₃ = −4 − η`, `π₁₅₁ = −9 + 5η` and
`π̄₁₅₁ = −14 − 5η`. Pairs `(x₁, x₂)` mean `x₁ + x₂η` (`ev`, `zmul`). Write `A = a − b` and
`X = a − ηb` (`LX a b`).

| Theorem | Statement |
|---|---|
| `thirteen_eq`, `p151_eq` | `13 = π₁₃π̄₁₃` and `151 = π₁₅₁π̄₁₅₁` |
| `support31408` | no prime outside `2, 3, 13, 151` divides two of `A`, `X`, `X̄` |
| `cube_part31408` | `X = 2^{n₁} λ^{n₂} π₁₃^{n₃} π̄₁₃^{n₄} π₁₅₁^{n₅} π̄₁₅₁^{n₆} d³ u`, `u` a unit, `2 ∤ d` |
| `pair_form31408` | `LX a b = form6 s k n₁ … n₆ d` with `s = ±1`, i.e. `u = s η^k`, and `d` not both even |
| `local2` | `(k + 2n₂ + 2n₃ + n₄ + 2n₅ + n₆) % 3 = 2` |
| `local151` | `(k + 2n₂ + n₃ + 2n₄ + n₅ + 2n₆) % 3 = 2` |
| `class3` | `X·δ³ = A·c·γ³`, `δ ≠ 0`, `c ∈ {c₀, c₁, c₂}` |
| `reps` | `(−70, −106, 3)` has class `c₁`, `(106, 70, 3)` has class `c₂`, `(1028122, 46622, 32585)` has class `c₀`; the first two map to `P₂` and `−P₂` under `φ̂` |
| `dual_class` | `class3` in `𝓞(ℚ(ζ₃))` for every primitive point of `H` with `w ≠ 0` |
| `descent_interface` | every `P ∈ E(ℚ)` is `n•P₁ + t•T + Q`, with `Q = O` or `Q = φ̂(a : b : w)` of class `c₀`, `c₁` or `c₂` |
| `weak3_of` | `ClassTo c₀ O`, `ClassTo c₁ P₂` and `ClassTo c₂ (−P₂)` give `Weak3` |

The classes are:
- `c₀ = η²·3926²`, coordinates `(2,0,0)`;
- `c₁ = 4η²·π̄₁₃π₁₅₁`, coordinates `(2,1,2)`;
- `c₂ = 4η²·π₁₃π̄₁₅₁`, coordinates `(2,2,1)`.

The coordinates `(κ', e₁₃, e₁₅₁)` refer to the basis `η, π₁₃/π̄₁₃, π₁₅₁/π̄₁₅₁`, with
`κ' = k + 2n₂`, `e₁₃ = n₄ − n₃` and `e₁₅₁ = n₆ − n₅`. The two local conditions read
`κ' + e₁₃ + e₁₅₁ ≡ 2` and `κ' + 2e₁₃ + 2e₁₅₁ ≡ 2`. They force `κ' ≡ 2` and `e₁₃ + e₁₅₁ ≡ 0`.
This is the README pair of rows `(1,1,1)` and `(2,1,1)`, here with the affine constants made
explicit.

How the local conditions go:
- **At 2** (inert, `𝔽₄ = ℤ[η]/2`). Either `a, b` are odd and `n₁ = 0`, or `a = 2a'`, `b = 2b'`
  with `a', b'` odd and `n₁ = 1` (`half_odd`). In both cases the 2-free part of `X` has residue
  `η²`. Then `flog`, the `η`-exponent on `𝔽₄*`, is additive (`flog_mul`).
- **At 151** (`η ↦ 32` and `η ↦ 118` in `𝔽₁₅₁`). Use the cubic character `cc x = log(x⁵⁰)` and
  the cases `a ≡ b`, `a ≡ 32b`, `a ≡ 118b` (`cube_roots151`; `151 ∤ b` by `b_ne_zero151`). In the
  last two cases the 151-adic comparison `val151` of `(a − b)·N(X) = 31408 w³` is also needed.

## Interface for the remaining steps

`ExclusiveDiagonal3926DualWeak` states the remaining hypotheses exactly. In
`𝓞 (CyclotomicField 3 ℚ)`, `eta3` is `(IsCyclotomicExtension.zeta_spec 3 ℚ _).toInteger`.

```lean
def ClassTo (c : 𝓞 (CyclotomicField 3 ℚ)) (S : E.Point) : Prop :=
  ∀ (x y : ℚ) (h : E.Nonsingular x y) (a b w : ℤ), Primitive a b w → w ≠ 0 →
    a ^ 3 - b ^ 3 = 31408 * w ^ 3 → x = (a * b : ℚ) / w ^ 2 →
    y = ((a : ℚ) ^ 3 + b ^ 3) / (2 * w ^ 3) →
    ∀ γ δ, δ ≠ 0 → ((a : 𝓞 _) - b * eta3) * δ ^ 3 = ((a - b : ℤ) : 𝓞 _) * c * γ ^ 3 →
      ∃ R : E.Point, Affine.Point.some x y h = S + (3 : ℕ) • R

theorem weak3_of (h0 : ClassTo (c0 eta3) 0) (h1 : ClassTo (c1 eta3) P2)
    (h2 : ClassTo (c2 eta3) (-P2)) : Weak3   -- E(ℚ) = ℤP₁ + ℤP₂ + ℕT + 3E(ℚ)
```

The remaining hypotheses are the three `ClassTo` statements. The height worker owns them.
- **`ClassTo (c0 eta3) 0`** is trivial-class exactness. The 784 analogue is
  `ExclusiveDiagonalExactness.exact_class0`, whose trivial class is `η²·7²` with `56 = 8·7`.
  Here it is `η²·3926²` with `31408 = 8·3926`.
- **`ClassTo (c1 eta3) P2`** and **`ClassTo (c2 eta3) (-P2)`** are the translations by `∓P₂`.
  `reps` shows that the lifts `(−70, −106, 3)` and `(106, 70, 3)` of `P₂` and `−P₂` have classes
  `c₁` and `c₂`, with witnesses `δ = −2 + 2η` and `γ = 1` (resp. `γ = 1 + η`).

`Weak3` plus a height descent for `E` gives the sibling's `FiniteIndex3926`. That is outside this
round.

Model compatibility: `E`, `P1`, `P2`, `T` here are `(ExclusiveDiagonalMW.curve (246615616 : ℚ)).toAffine`
and `.some` at `(−520, 10296)`, `(7420/9, −767008/27)`, `(0, 15704)`. Those are the same terms as
`ExclusiveDiagonal3926Sieve.E3`, `P1`, `P2`, `T3`, up to the nonsingularity proof. The bridge
lemma is not checked here.

This round adds no tripling, exactness, translation, height, residue-sieve or row-bridge work.
