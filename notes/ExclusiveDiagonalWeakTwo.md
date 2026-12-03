# `Weak2` for `E : y² = x³ + 784`: the 2-descent

`Weak2` (`E(ℚ) = ℤG + 2E(ℚ)`, `G = (−7, 21)`) follows from the checked height descent in [ExclusiveDiagonalSix.lean](../lean/ExclusiveDiagonalSix.lean). The earlier theorem
`ExclusiveDiagonalWeakTwoRow.row_not_781_of_weak2` proves that `Weak2` and `ReductionHom` at 11, 17,
23 and 71 rule out the class for every scale-133 row (`Weak3` is proved). Builds, hashes and
axioms are in [ExclusiveDiagonalWeakTwo.log](../evidence/ExclusiveDiagonalWeakTwo.log). The build uses
Lean 4.33.1 and standard axioms only.

## The field

`E` has no rational 2-torsion, so the descent runs over `L = ℚ(θ)` with `θ³ = −784`. Note that
`L = ℚ(∛28)`, because `−θ = ∛784 = (∛28)²`. The descent map `P ↦ x(P) − θ ∈ L*/L*²` has kernel
`2E(ℚ)`. PARI data, exploratory and rerun in the log
([exclusive_diagonal_weak_two.gp](../evidence/exclusive_diagonal_weak_two.gp)):

| invariant | value |
|---|---|
| discriminant | `−2²·3·7²` |
| integral basis | `1, (θ² + 14θ + 28)/84, (−θ² + 7θ + 14)/42` |
| class group | `ℤ/3` |
| units | `±εᶻ`, `ε = −(θ² + 14θ + 28)/84` |
| bad primes | `2 = 𝔭₂³`, `7 = 𝔭₇³`, `3 = 𝔭₃²𝔭₃′` |
| `x − θ` a square | for `T`, `2G`, `4G`; not for `G` or `3G` |
| PARI `ellrank` | `[1, 1]` |

The class number is odd, so ideal classes do not obstruct the descent modulo squares.

## Proved (`ExclusiveDiagonalWeakTwo.halve`, no hypothesis)

**Exactness.** Suppose `x(P) − θ = (u₀ + u₁θ + u₂θ²)²` in `L`. This means the three rational
equations `u₀² − 1568u₁u₂ = x`, `2u₀u₁ − 784u₂² = −1` and `u₁² + 2u₀u₂ = 0`. Then `P ∈ 2E(ℚ)`
in Mathlib's group.

- The half point is Cassels' formula, `R = ((9u₀² − x)/2, −(3u₀(9u₀² − 3x)/2 − N(z)))`,
  with `2R = ±P`.
- The two needed identities, `R ∈ E` and `x(2R) = x(P)`, hold modulo the square equations after
  multiplying by `2u₀`. The cofactors come from an explicit elimination: the eliminant of
  `u₁` is `(784u₂² − 1)² + 8u₀³u₂`.
- `u₀ = 0` means `P = ±T`, and `T = 2•(−T)`.
- `R` is never 2-torsion, by `no_cube`.

## The descent map and translation by `G` (`ExclusiveDiagonalWeakTwoTranslation.lean`, no hypothesis)

`L` is `AdjoinRoot (X³ + 784)`, a field because `−784` is not a rational cube. Put `dval O = 1`
and `dval (x, y) = x − θ ≠ 0`. Builds are in
[ExclusiveDiagonalWeakTwoTranslation.log](../evidence/ExclusiveDiagonalWeakTwoTranslation.log).

- `dval_hom`: for all `P, Q`, `dval P · dval Q · dval (P + Q)` is a square in `L`, i.e. the map
  is a homomorphism into `L*/L*²`. The three collinear points satisfy
  `∏ (xᵢ − θ) = (λθ + ν)²` (`line_sq`). All of Mathlib's cases are handled: the identity,
  `add_of_Y_eq` (`P + Q = O`, including `x = −7` for `±G`) and the tangent case of `add_some`
  (doubling).
- `exact_two`: if `dval P` is a square, then `P ∈ 2E(ℚ)`. It uses coordinates in
  `1, θ, θ²` (`coords`, `indep`) and `halve`.
- `weak2_of_image`: if for every `P` either `dval P` or `dval P · dval G` is a square, then
  `Weak2`. Translation by `G` comes from `dval_hom` on `P` and `−G`.
- `not_781_of_image`: the image bound and `ReductionHom` at 11, 17, 23, 71 exclude `(7,1,8)`.

`weak2_iff_image` proves the converse by separating the even and odd coefficients of G. `square_iff_double` identifies the kernel, and `row_not_781` composes the image criterion with all four verified reductions. [Exact criterion](../lean/ExclusiveDiagonalImageCriterion.lean) · [Kernel output](../evidence/exclusive_diagonal_image_criterion_lean.log)

## Exact image and independent field computation

`ExclusiveDiagonalSix.image_bound` and `image_classes` prove that exactly the classes of 1 and −7−θ occur. The latter class is distinguished at 5. The separate ideal calculation proves even valuations away from 2, 3 and 7. Computing the class exponent, explicit S-units and local cut in this approach remains open. [Prime-ideal results](ExclusiveDiagonalTwoIdeal.md) · [Kernel output](../evidence/exclusive_diagonal_six_kernel.log)
