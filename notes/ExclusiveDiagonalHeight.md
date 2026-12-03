# `FiniteIndex` by height descent, and the class `(7,1,8)`

Lean files, pinned to Lean 4.33.1 and formal-conjectures `9097e2f`:

| File | Check log | Time | Cgroup peak (4 GiB cap) |
|---|---|---|---|
| [ExclusiveDiagonalHeightDescent.lean](../lean/ExclusiveDiagonalHeightDescent.lean) | [log](../evidence/exclusive_diagonal_height_descent_lean.log) | 4 s | 0.7 GB |
| [ExclusiveDiagonalHeightArith.lean](../lean/ExclusiveDiagonalHeightArith.lean) | [log](../evidence/exclusive_diagonal_height_arith_lean.log) | 6 s | 0.8 GB |
| [ExclusiveDiagonalHeight.lean](../lean/ExclusiveDiagonalHeight.lean) | [log](../evidence/exclusive_diagonal_height_lean.log) | 11 s | 1.9 GB |
| [ExclusiveDiagonalHeightRow.lean](../lean/ExclusiveDiagonalHeightRow.lean) | [log](../evidence/exclusive_diagonal_height_row_lean.log) | 9 s | 1.6 GB |

None of the files uses `sorry` or `native_decide`, and the axioms are at most `propext`, `Classical.choice` and `Quot.sound`. All 50 dependency oleans were built from this folder and are newer than their sources.

## Results

- **`ExclusiveDiagonalHeightRow.finiteIndex : FiniteIndex`.** Every rational point of `E : y² = x³ + 784` has a positive multiple in `ℤG + ℕT`, with no hypothesis.
- **`ExclusiveDiagonalHeightRow.row_not_781`.** No scale-133 row has exclusive decomposition `(7,1,8)`, with no hypothesis. It is `row_not_781_of_finiteIndex` (`ExclusiveDiagonalReductionRow`) applied to `finiteIndex`.

## The argument

**Group theory** (`finiteIndex_of_descent`).

- **Inputs:** `Weak3` (`E(ℚ) = ℤG + ℕT + 3E(ℚ)`), and a height `h : E(ℚ) → ℕ` with finite sublevel sets and `h(R) ≤ max(h(Q + 3R), B₀)` for the nine representatives `Q = nG + tT`, `n, t < 3`.
- **Descent:** iterating `P = Q + 3R` gives a sequence of bounded height.
- **Pigeonhole:** the sequence repeats, `R_i = R_{i+b}`.
- **Telescoping:** `(3^b − 1)·P ∈ ⟨G, T⟩`.
- The argument needs neither finite generation, nor the structure theorem, nor `G` of infinite order.

**The naive height** `hx(P) = max(|num x|, den x)`, with `hx(0) = 1` (`ExclusiveDiagonalHeight`).

- **`hx_finite`.** A point is determined by `x` and the sign of `y`, so bounded height means finitely many points.
- **`trans_bound`.** For each fixed `Q`, `hx(S + Q) ≤ C_Q·hx(S)⁶`. The proof uses the chord formula, `H(y)² ≤ 1568·H(x)³`, and `H(a ± b) ≤ 2H(a)H(b)`, `H(ab) ≤ H(a)H(b)`, `H(a/b) ≤ H(a)H(b)`.
- **`triple_some`.** The tripling formula, taken from Mathlib's group law with `y²` substituted early:

  `x(3R) = (x⁹ − 96·784x⁶ + 48·784²x³ + 64·784³)/(9x²(x³ + 3136)²)` for `x ≠ 0`.

  There is no rational 2-torsion, and `x³ + 3136 ≠ 0`, since `v₇(784) = v₇(3136) = 2`.
- **`triple_bound`** (with `triple_height`). `hx(R)⁹ ≤ C₁·hx(3R)` whenever `3R ≠ 0`.
  - It uses two cofactor identities `U·F + W·G = R₀·b¹⁷` and `U'·F + W'·G = 243·a¹⁷`. Here `R₀ = 36851616925177872384`, and the coefficients have at most 12 digits; they were found by exact linear algebra and are checked by `ring`.
  - The common factor of `F(a,b)` and `G(a,b)` divides `243·R₀`, and `|form| ≤ Σ|cᵢ|·max(|a|,b)⁸`.
- **`torsion3`.** If `3R = 0`, then `hx(R) = 1`.
- **`heightDescent`.** From `hx(R)⁹ ≤ C₁·C_Q·hx(P)⁶`: either `hx(R) ≤ hx(P)`, or `hx(R)³ ≤ B₀`. The constants are huge but explicit, and only their finiteness is used.

## Inputs from other files

| Input | Source | Version used |
|---|---|---|
| `weak3` | `ExclusiveDiagonalTranslation` (other worker) | sha256 in the row log |
| `row_not_781` with `FiniteIndex` and `ReductionHom` at 5, 11, 13, 17, 23, 71 | `ExclusiveDiagonalTorsionRow` | sha256 in the row log |
| `red5` … `red71` | `ExclusiveDiagonalReduction` (this series) | sha256 in the row log |

## Scope

- The official existence problem is not decided.
- This closes only the class `(7,1,8)` of a third scale-133 row.
