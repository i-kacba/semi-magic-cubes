# Row prime pattern control

The four residue patterns of `ThirdRowExclusivePatterns.third_row_patterns` are not
locally inconsistent between rows and columns just because a grid has nine entries.
[RowPrimePatternControl.lean](../lean/RowPrimePatternControl.lean) (imports only Mathlib, Lean 4.33.1,
standard axioms; build in [RowPrimePatternControl.log](../evidence/RowPrimePatternControl.log)) proves:

`four_prime_control (d : Fin 3 → Fin 3 → ℤ) : Control 7 w 2 ![0,0,1] 0 d ∧ Control 13 w 3 ![0,1,1] 1 d ∧ Control 19 w 7 ![0,1,0] 2 d ∧ Control 31 w 5 ![0,1,2] 3 d`
with `w = 7·13·19·31`.

`Control p W ζ α k d` says that there are `y i j ∈ ℤ_[p]` with `y i j ^ 3 = 1 + W³ d i j`
and `toZMod (y i j) = ζ^(α i + α j)`. Residues in each row and each column are equal
exactly when the corresponding `α` values are equal, so every row and every column has
`EqPattern` `k`. `EqPattern` uses the index order of `Row.Pattern`: only `u₀=u₁`,
only `u₁=u₂`, only `u₀=u₂`, or all distinct. The roots come from Mathlib's
`hensels_lemma` at the chosen residue (`root_near`).

Residue grids (rows = columns by symmetry):

| p | ζ | α | grid mod p | pattern |
|---|---|---|---|---|
| 7 | 2 | (0,0,1) | 1 1 2 / 1 1 2 / 2 2 4 | 0: only u₀=u₁ |
| 13 | 3 | (0,1,1) | 1 3 3 / 3 9 9 / 3 9 9 | 1: only u₁=u₂ |
| 19 | 7 | (0,1,0) | 1 7 1 / 7 11 7 / 1 7 1 | 2: only u₀=u₂ |
| 31 | 5 | (0,1,2) | 1 5 25 / 5 25 1 / 25 1 5 | 3: all distinct |

`translate_cubes` shows that `(y i j / W)^3 = W⁻³ + d i j` in `ℚ_[p]`. Building on it,
`translate_sums` shows that semi-magic shifts (all row and column sums of `d` equal to `s`)
give equal row and column sums `3W⁻³ + s` for those cubes.

Scope: local control at the four primes only. This gives no rational witness and makes
no claim that known rows specialize to these patterns.
