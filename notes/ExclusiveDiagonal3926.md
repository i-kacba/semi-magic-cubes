# The class `(1,151,26)`: a rank-two Mordell–Weil sieve on `y² = x³ + 16·3926²`

Lean files, pinned to Lean 4.33.1 and formal-conjectures `9097e2f`:

| File | sha256 | Check log | Time | Cgroup peak (4 GiB cap) |
|---|---|---|---|---|
| [ExclusiveDiagonal3926Sieve.lean](../lean/ExclusiveDiagonal3926Sieve.lean) | `82abe8e4…` | [log](../evidence/exclusive_diagonal_3926_sieve_lean.log) | 8 s | 848 MB |
| [ExclusiveDiagonal3926Row.lean](../lean/ExclusiveDiagonal3926Row.lean) | `d4ee4450…` | [log](../evidence/exclusive_diagonal_3926_row_lean.log) | 10 s | 842 MB |

- Neither file uses `sorry` or `native_decide`.
- The axioms are at most `propext`, `Classical.choice` and `Quot.sound`. The kernel-computed tables `cert2`, `cert3` and `sieve` use `propext` only.
- Both logs have no errors or warnings.
- The full sha256 of each file and of its direct imports is in the log header.
- The dependency oleans (3 for the sieve file, 36 for the row file) were built from this folder and are newer than their sources.

## Results

`E₃ : y² = x³ + 246615616`, where `246615616 = 16·3926²` and `3926 = 1·151·26`. It has the points `P₁ = (-520, 10296)`, `P₂ = (7420/9, -767008/27)` and `T = (0, 15704)`.

- **`ExclusiveDiagonal3926Row.row_not_1_151_26`.**
  - Hypothesis: `FiniteIndex3926`.
  - Conclusion: no scale-133 row (`r.H = 152551`, `r.K = 8727992`) has exclusive decomposition `(r.differences.twist 0, twist 1, twist 2) = (1, 151, 26)`.
- **`row_not_1_151_26_of_gen`.** The same conclusion from `Gen3926` (`E₃(ℚ) = ℤP₁ + ℤP₂ + ℕT`).
- **`not_1_151_26`.** The same exclusion in explicit variables: `b - a = h·A³`, `c - b = h·151B³`, `c - a = h·26C³`, with coprime exclusive parts.
- **`ExclusiveDiagonal3926Sieve.sieve_point`.** Under `FiniteIndex3926`, no rational point of `E₃` reduces into `allowed 5 U5` and `allowed 11 U11` at the same time.

## The one remaining hypothesis

```lean
def FiniteIndex3926 : Prop :=
  ∀ Q : E3.Point, ∃ m : ℕ, 0 < m ∧ ∃ i j : ℤ, ∃ t : ℕ, m • Q = i • P1 + j • P2 + t • T3
```

- This is rank `E₃(ℚ) ≤ 2`, with `P₁, P₂` spanning a subgroup of finite index modulo torsion. Everything else is proved, including torsion, saturation at 2 and 3, and good reduction.
- Neither file proves or assumes the 3-descent rank bound; that is the other worker's task.
- **Now proved.** `FiniteIndex3926` holds unconditionally (`ExclusiveDiagonal3926TranslationWeak.finiteIndex3926`), by height descent from `Weak3_3926` ([ExclusiveDiagonal3926Height.md](ExclusiveDiagonal3926Height.md)) and the dual descent ([ExclusiveDiagonal3926Exact.md](ExclusiveDiagonal3926Exact.md)). So `row_not_1_151_26` needs no hypothesis.

## The argument

**Torsion** (`tors2`, `tors3`).
- `x³ = -246615616` and `x³ = -4·246615616` have no rational root: 13 divides both numbers exactly twice.
- So there is no rational 2-torsion. The 3-torsion abscissas are the roots of `x(x³ + 4D)`, so the rational 3-torsion is `{0, T, -T}`.

**Reduction** (`g5` … `g23`, `res5` … `res23`).
- The generic `ExclusiveDiagonalReduction.redHom` gives homomorphisms `E₃(ℚ) → E₃(𝔽_ℓ)` for ℓ = 5, 7, 11, 17, 23.
- The residues of `P₁, P₂, T` are checked from `r·d ≡ n` (`val_frac`):

| ℓ | `P₁` | `P₂` | `T` | `#E₃(𝔽_ℓ)` |
|---|---|---|---|---|
| 5 | (0, 1) | (0, 1) | (0, 4) | 6 |
| 7 | (5, 6) | (0, 4) | (0, 3) | 9 |
| 11 | (8, 0) | (8, 0) | (0, 7) | 12 |
| 17 | (7, 11) | (16, 10) | (0, 13) | 18 |
| 23 | (9, 15) | (22, 22) | (0, 18) | 24 |

**Saturation** (`cert2`, `cert3`, `sat2`, `sat3`, `gen12`).
- At 2: for `(i, j) ≢ (0, 0) mod 2`, the class `iP₁ + jP₂ + tT` is not twice a point mod 17 or mod 23.
- At 3: for `(i, j, t) ≢ 0 mod 3`, the class is not three times a point mod 7 or mod 11. This also covers `T ∉ 3E₃(ℚ)`.
- With the torsion lemmas, the least `m` in `FiniteIndex3926` is prime to 12.

**Sieve** (`killed`, `periods5`, `periods11`, `sieve`).
- `E₃(𝔽₅)` and `E₃(𝔽₁₁)` are killed by 12, so `red(Q) = red(m'·(mQ))` with `mm' ≡ 1 mod 12`.
- `P₁, P₂` have orders dividing 6 at both primes, and `T` has order 3.
- None of the 108 classes `(i mod 6, j mod 6, t mod 3)` lies in both allowed sets.
- `allowed ℓ U` is the set of points `(-604sr, 1208s³ - 15704)` with `s³ + 151r³ ≡ 26` and `[26 : s³] ∈ U`, plus `0` when `0 ∈ U`. Here `|allowed 5| = 3` and `|allowed 11| = 6`.

**Row bridge** (`R_eq`, `R_mem`).
- `A³ + 151B³ = 26C³` gives `R = (-604AB/C², 1208A³/C³ - 15704)` on `E₃`. The proof is `Y² - X³ - D = 1459264·s³·(s³ + 151r³ - 26)`.
- At a good ℓ ∤ 2·13·151, `red(R) ∈ allowed ℓ U` whenever the row ratio `[c-a : b-a] = [26C³ : A³]` lies in `U`.
- If ℓ ∣ C, then `x(R)` is not ℓ-integral (ℓ ∤ 604AB), so `R ↦ 0`, and the ratio is `0`.
- The row ratio sets are the scale-133 sets already certified: `ExclusiveDiagonalMW.rowU5` (`U5 = [2,3,4]`) and `ExclusiveDiagonalTorsion.rowU.1` (`U11 = [2,3,5,8,9,10]`), through `ExclusiveDiagonalMW.row_u`. Neither contains `0`.

**Cross-check.** `rank_two_sieve.py 3926` (sha256 `f4dba109…`, log `rank-two-3926.log`) reports 0 survivors after the primes 11 and 5. The Lean sieve uses the same two primes and also has 0 survivors. Its saturation certificates use 17 and 23 for the prime 2, and 7 and 11 for the prime 3. They also cover the classes `(0, 0, t)`, which the script's projective relation list omits.

## Inputs from other files

| Input | Source | sha256 |
|---|---|---|
| `addN`, `mulN`, `coords_add`, `projN`, `proj_eq`, `row_u`, `rowU5` | `ExclusiveDiagonalMW` | `2fc11a59…` |
| `U11`, `rowU` | `ExclusiveDiagonalTorsion` | `b4762266…` |
| `Good`, `redHom`, `redP_some_int`, `redP_some_inf` | `ExclusiveDiagonalReduction` | `311b0ec4…` |
| `Row.differences`, `step_eq_twist` | `RowDifferenceLabelHeight` | `0740a9b9…` |

## Scope

- This excludes one twist class, `(1,151,26)` of a third scale-133 row. `FiniteIndex3926` is now proved, so the exclusion is unconditional.
- The official existence problem is not decided.
