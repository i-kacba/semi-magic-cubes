# Weak 3-generation gives finite index on `y² = x³ + 16·3926²`

Lean files, pinned to Lean 4.33.1 and formal-conjectures `9097e2f`:

| File | sha256 | Check log | Time | Cgroup peak (4 GiB cap) |
|---|---|---|---|---|
| [ExclusiveDiagonal3926HeightArith.lean](../lean/ExclusiveDiagonal3926HeightArith.lean) | `80cceb73…` | [log](../evidence/exclusive_diagonal_3926_height_arith_lean.log) | 19 s | 3667 MB |
| [ExclusiveDiagonal3926Height.lean](../lean/ExclusiveDiagonal3926Height.lean) | `efef9f60…` | [log](../evidence/exclusive_diagonal_3926_height_lean.log) | 8 s | 834 MB |
| [ExclusiveDiagonal3926HeightRow.lean](../lean/ExclusiveDiagonal3926HeightRow.lean) | `e3ffed87…` | [log](../evidence/exclusive_diagonal_3926_height_row_lean.log) | 7 s | 752 MB |

- No file uses `sorry` or `native_decide`.
- The axioms are at most `propext`, `Classical.choice` and `Quot.sound`.
- The logs have no errors or warnings.
- Each log header gives the full sha256 of the file and of its direct imports.
- The dependency oleans (1, 6 and 40) were built from this folder and are newer than their sources.

The arithmetic file's memory peak comes from `ring` on the cofactor identities, whose coefficients reach about 10⁴⁷.

## Results

`E₃ : y² = x³ + 246615616` with `P₁, P₂, T` from `ExclusiveDiagonal3926Sieve`.

- **`ExclusiveDiagonal3926Height.finiteIndex_of_weak3 : Weak3_3926 → FiniteIndex3926`**, where

  ```lean
  def Weak3_3926 : Prop :=
    ∀ P : E3.Point, ∃ i j : ℤ, ∃ t : ℕ, ∃ R : E3.Point, P = i • P1 + j • P2 + t • T3 + (3 : ℕ) • R
  ```

- **`ExclusiveDiagonal3926HeightRow.row_not_1_151_26_of_weak3`.**
  - Hypothesis: `Weak3_3926`.
  - Conclusion: no scale-133 row has exclusive decomposition `(1, 151, 26)`.
  - `Weak3_3926` is the only global hypothesis left for this class.
- **`finiteIndex_of_height`.** The descent argument in any abelian group `A`. Suppose:
  - `A = reps + 3A`, with `reps` inside a subgroup `S`;
  - `h : A → ℕ` has finite sublevel sets;
  - `h(R) ≤ max(h(Q + 3R), B₀)` for every `Q ∈ reps`.

  Then every element has a positive multiple in `S`. The 784 version `ExclusiveDiagonalHeightDescent.finiteIndex_of_descent` is the same argument, stated only for that curve.

## The argument

**Group theory** (`finiteIndex_of_height`, `weak3_reps3`, `finiteIndex_of_weak3_height`).
- `Weak3_3926` is reduced to the 27 representatives `iP₁ + jP₂ + tT` with `i, j, t < 3`.
- Iterating `P = Q + 3R` stays in a bounded-height set, so the sequence repeats.
- Telescoping puts `(3^b − 1)P` in `ℤP₁ + ℤP₂ + ℤT`. The `T` coefficient is then reduced mod 3.

**Heights** (`ExclusiveDiagonal3926Height`). The height is `hx₃(P) = H(x(P))`, with `hx₃(0) = 1`, and `H` is the naive height of `ExclusiveDiagonalHeightArith`.
- `hx3_finite`: a point is determined by `x` and the sign of `y`.
- `trans_bound3`: `hx₃(S + Q) ≤ C_Q · hx₃(S)⁶` for each fixed `Q`, using `H(y)² ≤ 493231232 · H(x)³`.
- `triple_some3`: `x(3R) = (x⁹ − 96D x⁶ + 48D² x³ + 64D³) / (9x²(x³ + 4D)²)` for `x ≠ 0`. The denominators do not vanish: `x³ + D ≠ 0` and `x³ + 4D ≠ 0` (`ExclusiveDiagonal3926Sieve.no_cube`, 13-adic).
- `triple_bound3`: `hx₃(R)⁹ ≤ C₃ · hx₃(3R)` whenever `3R ≠ 0`.
- `torsion3_height`: if `3R = 0`, then `hx₃(R) = 1`.
- `heightDescent3`: if `hx₃(R) > hx₃(P)`, then `hx₃(R)³ ≤ B₀ = C₃ · Σ C_{−Q} + 1`, the sum running over the 27 representatives `Q`.

**Tripling arithmetic** (`ExclusiveDiagonal3926HeightArith`).
- `triple_height_of` is the tripling lower bound for any forms `F, G` with cofactor identities `U F + W G = R_b b¹⁷` and `U' F + W' G = R_a a¹⁷`. It reuses `H` and `form_bound` from `ExclusiveDiagonalHeightArith`.
- The identities are weighted-homogeneous: `a` has weight 1, `b` weight 0 and `D` weight 3. So the 784 cofactors scale by powers of `D`:
  - `R_b = 124416 D⁵`, `R_a = 243`;
  - `U = 135a⁶b² + 1044D a³b⁵ + 1944D² b⁸`;
  - `W = −15a⁷b + 1444D a⁴b⁴ − 1112D² ab⁷`;
  - `U' = 243a⁸ + 1836D a⁵b³ + 3600D² a²b⁶`;
  - `W' = 2388D a⁶b² − 1216D² a³b⁵ − 1600D³ b⁸`.
- Substituting `D = 784` reproduces the existing constants `36851616925177872384` and `773987981555` exactly. For `D = 246615616`, `ring` checks the identities (`ident_b3`, `ident_a3`).

## Weak3 is now proved

`Weak3_3926` is proved with no hypothesis in `ExclusiveDiagonal3926TranslationWeak.weak3`. It
combines the dual worker's `descent_interface` with the exactness and `±P₂` translations of
[ExclusiveDiagonal3926Exact.md](ExclusiveDiagonal3926Exact.md). With `finiteIndex_of_weak3` this
gives `FiniteIndex3926` and the unconditional `row_not_1_151_26`.

## Inputs from other files

| Input | Source | sha256 |
|---|---|---|
| `H`, `H_add`, `H_sub`, `H_div`, `H_sq`, `H_pow`, `H_natCast`, `form`, `form_bound` | `ExclusiveDiagonalHeightArith` | `72ca149d…` |
| `E3`, `P1`, `P2`, `T3`, `FiniteIndex3926`, `no_cube`, `three_T3`, `split_zsmul` | `ExclusiveDiagonal3926Sieve` | `82abe8e4…` |
| `row_not_1_151_26` | `ExclusiveDiagonal3926Row` | `d4ee4450…` |

## Scope

- `Weak3_3926` is now proved (above), so the exclusion of `(1,151,26)` is unconditional.
- The official existence problem is not decided.
