# Proposition 4: kernel-checked

This note covers Proposition 4 of [twisted_cubic_reduction.md](twisted_cubic_reduction.md) for the grid of pattern 131. It replaces the `mpmath` interval certificate [twisted_cubic_sections_certificate.py](../evidence/twisted_cubic_sections_certificate.py) with a Lean proof.

**Proposition 4 is proved.** Lean 4.33.1 checks it with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). It uses no `sorry` and no `native_decide`. All finite checks run as `decide +kernel`. Python generated the data and the certificates, and the kernel checks all of them, so the proof trusts no Python output. [Kernel output and hashes](../evidence/twisted_cubic_prop4_lean.log)

It does not prove the twisted-cubic exclusion. The open inputs are listed under "Not covered".

## Statements

All theorems are in the namespace `OMA.SemiMagicCubes.TwistedCubicProp4`.

The setup:

- `xv = √((1+√13)/2) > 0` and `rv = √3`.
- `x0, y0, x1, y1 : ℝ[X]` are monic real cubics, with coefficients written exactly over `ℚ(x, √3)`.
- `k1 = (5 + x²)/27 = (11+√13)/54` and `cr = k1^{1/3}`.
- `rowX f x y` is `x`, or `-y` when the row is flipped. `deltaF f0 f1 = (rowX f0 x0 y0)³ - k1 (rowX f1 x1 y1)³` is the script's nonic for flips `(f0, f1)`.

| Claim | Lean |
| --- | --- |
| The rows are the note's rows for pattern 131. Coefficientwise, `x_m = Re F_m + √3 Im F_m` and `y_m = Re F_m - √3 Im F_m`, where `F₀ = (t - w̄₁)(t - w₂)(t - v)` and `F₁ = (t - w₀)(t - w₂)(t - v̄)`. Here `w₀ = i`, `w₁ = x + (5+√13)/6 i`, `w₂ = 2x + i` and `v = x + (1+√13)/6 i`. | `rows_from_W` |
| `D₀ = k₁D₁` exactly: `x0³ - y0³ = k1 (x1³ - y1³)` | `rows_ident` |
| The four flips give `ΔA`, `ΔB`, `-ΔB` and `-ΔA`, where `ΔA = x0³ - k1 x1³` and `ΔB = x0³ + k1 y1³` | `deltaF_eq` |
| **Proposition 4.** For every flip, with rows `(a, b) = rowX f0 (x0, y0)` and `(a', b') = rowX f1 (x1, y1)`: if `deg X, deg Y ≤ 3` and `X³ - Y³ = deltaF f0 f1`, then `(X, Y)` is one of `(a, c a')`, `(b, c b')`, `(-c a', -a)` and `(-c b', -b)`, where `c = cr`. These are the two columns and their images `(-Y, -X)`. | `prop4`, with the cases `prop4A`, `prop4B`, `prop4A_neg` and `prop4B_neg` |
| The third-column step of Corollary 5. The grid has rows `g (a, b)` and `g c (a', b')`, with a global real scalar `g ≠ 0`. Suppose `deg X, deg Y ≤ 3` and `X³ - Y³ = g³ (a³ - k₁a'³)`. Suppose also that `g a` and `g b` are positive at `t`, and so is `Y`. Then `(X, Y)` equals one of the two columns. | `third_column` |

"Binary cubics" in the note correspond to real polynomials of degree at most 3 in an affine chart. Dehomogenizing forms of a fixed degree is a bijection, so the two formulations are equivalent. This equivalence is not stated in Lean.

## How the proof works

1. **Roots** (`isolateA`, `isolateB`). Each nonic has nine exact rational centres. The kernel checks that `‖Δ(c)‖ ≤ |lc| R⁹` with `R = 10⁻⁶`, using rational interval arithmetic over enclosures of `x` and `√3`. Since `Δ = lc ∏(X - r)`, each disk contains a root. The disks are pairwise more than `2R` apart, so each holds exactly one root and `Δ = lc ∏ (X - zᵢ)` over `ℂ`. One centre lies on the real axis and the other eight form exact conjugate pairs in the open half-planes. Hence `z₀` is real and `z_{k+5} = conj z_{k+1}`. No analysis is used.
2. **Splitting** (`split`). Over `ℂ`, a real solution factors as `(X - Y)(X - ζY)(X - ζ̄Y) = Δ`. Counting roots shows that `X - Y` has `z₀` and one conjugate pair as roots, and that `X - ζY` has one root from each other pair. A finite check over all subsets of `Fin 9` (`comb`) gives this. Of the 32 resulting splittings, at least one is the splitting of the solution.
3. **Rank condition** (`survivor`). From `X - Y = -ζ(X - ζY) - ζ̄(X - ζ̄Y)`, the coefficient vector of `F₀` is a real combination of `Re F₁` and `Im F₁`. So every `3 × 3` minor vanishes. The kernel certifies a nonzero minor for 28 splittings (`splitA`, `splitB`), which leaves the four survivors.
4. **Uniqueness** (`unique`). For a survivor, `Re F₁` and `Im F₁` are certified independent. The `b'/b` ratio of two solutions is then the real number `a'/a`. The leading coefficient `a b b̄` is fixed, so `(a'/a)³ = 1` and the solutions agree.
5. **Counting** (`classify`). The four known solutions are pairwise distinct (`x0 ≠ y0` by an interval check, and leading coefficients `1, ±c`). They map injectively into the four survivors, so every solution is one of them.

The Lean certificate is weaker than the Python script in its numbers only. It uses radius `10⁻⁶` instead of below `10⁻⁷²`, and disks from `|Δ(c)| ≤ |lc| R⁹` instead of `9|Δ/Δ'|`. Every check is exact rational arithmetic in the kernel.

## Modules

| File | Contents |
| --- | --- |
| [TwistedCubicIntervals.lean](../lean/TwistedCubicIntervals.lean) | Rational real and complex interval arithmetic with soundness lemmas. Also `root_near` and `roots_isolated`. |
| [TwistedCubicProp4.lean](../lean/TwistedCubicProp4.lean) | Exact data: rows, `k₁` and rational centres. Kernel checks `disksA/B`, `posA/B`, `splitA/B` and `k1_bounds`. |
| [TwistedCubicProp4Roots.lean](../lean/TwistedCubicProp4Roots.lean) | The real rows and nonics, `isolateA/B`, `reject` and `indep` |
| [TwistedCubicProp4Solutions.lean](../lean/TwistedCubicProp4Solutions.lean) | `split`, `survivor`, `unique`, `classify`, `rows_ident` and `prop4A/B` (with `_neg`) |
| [TwistedCubicProp4Grid.lean](../lean/TwistedCubicProp4Grid.lean) | `rows_from_W`, `prop4` and `third_column` |

The kernel checks reproduce the script's outcome for `ΔA` and `ΔB`: 28 of 32 splittings are rejected, and four survivors remain. The other two flips are `-ΔB` and `-ΔA` (`deltaF_eq`), so they need no separate check. The exact coefficients come from my own `ℚ(x, √3)` reconstruction of the script's construction, because `sympy` is not installed here. `rows_from_W` now proves that these coefficients are exactly the note's pattern-131 rows. The `D₀ = k₁D₁` certificate (`rows_ident`) and the `rows_from_W` coefficient identities are `linear_combination` proofs modulo `x⁴ = x² + 3` and `(√3)² = 3`.

## Not covered

- **Proposition 3.** Every real squarefree 3-by-2 grid is a real reparametrization of the pattern-131 grid with `x > 0`, with rows negated or permuted, up to a global real scalar. This needs the Singular decomposition. Proposition 4 is proved only for that grid.
- **The remainder of Corollary 5.** It needs Lemma 2, transposition, and the use of distinctness and positivity of the actual grid at `P`. `third_column` is the Proposition 4 step only.
- **The other open inputs** of [twisted_cubic_geometry.md](twisted_cubic_geometry.md): the parametrization, intersection theory on the Fermat surface, Lemma 2 and the base-point computations.

The original existence problem remains open.
