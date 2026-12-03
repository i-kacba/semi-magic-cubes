# First 19-adic unit digit at `v₁₉(W) = 1` (scale 133)

Lean files, pinned to Lean 4.33.1 and formal-conjectures `9097e2f`:

| File | Check log | Time | Cgroup peak (3 GiB cap) |
|---|---|---|---|
| [SlopeQuarticUnitDigit.lean](../lean/SlopeQuarticUnitDigit.lean) | [log](../evidence/slope_quartic_unit_digit_lean.log) | 15 s | 2.1 GB |
| [SlopeQuarticUnitDigitLocal.lean](../lean/SlopeQuarticUnitDigitLocal.lean) | [log](../evidence/slope_quartic_unit_digit_local_lean.log) | 8 s | 1.1 GB |

Neither file uses `sorry` or `native_decide`. Every theorem's axioms are at most `propext`, `Classical.choice` and `Quot.sound`.

## Setting

The row is `HasRow 152551 8727992 (m/n) 1`, with `u = 65624`, `v = 1147`, `H = 133v` and `K = 133u`. The scale-133 polynomials are:

- `D = mn(n−m)`
- `E = um − vn`
- `N = m² − mn + n²`
- `W = D·E·N`, which is `rowSextic`

The integral representative of the cube class `C = 2H = 19·16058` is `R = v·D·E·(A + Y)`, with `Y² = radicand` and `(A + Y)(A − Y) = 4E²N`. This note treats exactly the layer `v₁₉(W) = 1`. The parent's `row_valuation`, `row_jump` and `lines_iff` cover the valuation and the deeper disks, and are not repeated here.

## The sieve over ℚ (`SlopeQuarticUnitDigit`)

- **`local_digit`.** If `19 ∥ W`, then `v₁₉(R) = 1` and `R/19 mod 19` lies in the cubic residue class of `16058 ≡ 3`.
- **`sign_rule`.** The forced sign of the ordinate in each chart:

  | Chart | Forced sign |
  |---|---|
  | `D ≡ 0` | both `A ± Y` are units |
  | `E ≡ 0` | `A + Y` is a unit |
  | `N ≡ 0` | `19 ∣ A + Y` and `A − Y` is a unit |

- **`unit_digit`.** Every rational row with `¬ 361 ∣ W` lies on one of 36 lifts modulo 361. The kernel tables `affine_table`, `infinity_table`, `affine_counts` and `infinity_counts` give 6 of 18 noncentral lifts in each of the six charts:

  | Chart mod 19 | Line | Surviving `i` (`m ≡ i·n mod 361`) |
  |---|---|---|
  | `m ≡ 0` | `D` | 19, 133, 152, 209, 228, 342 |
  | `m ≡ n` | `D` | 77, 115, 172, 191, 248, 286 |
  | `m ≡ 6n` | `E` | 82, 120, 234, 253, 310, 329 |
  | `m ≡ 8n` | `N` | 65, 84, 141, 160, 274, 312 |
  | `m ≡ 12n` | `N` | 145, 183, 240, 259, 316, 354 |
  | `n ≡ 0` | `D` | `n ≡ 19j·m`, `j` ∈ 2, 3, 5, 14, 16, 17 |

- **Controls.**
  - `known_rows`: `31/182` and `1/8` lie on the surviving lifts 141 and 316.
  - `excludes_one_over_twelve`: the slope `1/12` lies on the noncentral lift 331, which fails.

## Sharpness and the full shallow locus over ℚ₁₉ (`SlopeQuarticUnitDigitLocal`)

"Locally soluble" means `∃ x d ∈ ℚ₁₉` with `d ≠ 0`, `(x + (m/n)d)³ = x³ + 152551` and `(x + d)³ = x³ + 8727992`. These are the `HasRow` equations without positivity. Directions are primitive `(m, n) ∈ ℤ₁₉²`. Every slope in `ℚ₁₉` has such a representative, and `n ≠ 0` holds automatically once `W ≠ 0`.

### Theorems

- **`roots_identity`** (any commutative ring). Suppose `Y² = radicand`. Put:
  - `a = Y − 3(um² − vn²)`
  - `b = Y + 3um² − 6vmn + 3vn²`
  - `c = Y − 3um² + 6umn − 3vn²`

  Then `b³ − a³ = 108R` and `c³ − a³ = 108u·DE(A + Y)`. The slope is `(b − a)n = (c − a)m`, and `c − a = 6nE`.

  Consequently `R = w³C` with `w` a unit gives integral row roots `(a, b, c)/(6w)` (`rows_of_solution`).
- **`disk_solution`.** On a surviving residue the radicand is a unit square modulo 19. The admissible ordinate modulo 361 lifts by Hensel for `X² − rad`; the lift agrees modulo 361 because `Y + Y'` is a unit. `R = 19R'` with `R' ≡ 16058·w₀³ (mod 19)`, so Hensel for `X³ − R'/16058` gives the unit `w`.
- **Sharpness.** Every 19-adic slope on one of the 36 disks has explicit integral row roots in `ℤ₁₉` and is locally soluble:
  - `affine_rows` and `affine_sharp`: `n` a unit and `m ≡ i·n (mod 361)`;
  - `infinity_rows` and `infinity_sharp`: `m` a unit and `n ≡ 19j·m (mod 361)`.
- **`necessity`.** Integral `Y` and any `w ≠ 0` in `ℤ₁₉` with `R = w³C` at `19 ∥ W` force `v(w) = 0`, and the residue passes the test. The proof uses `PadicInt.valuation` and `factors_disjoint` through `PadicInt.toZMod`.
- **`data_of_row`** (any field of characteristic 0) and **`row_data`.** A `ℚ₁₉` row gives `Y = 6wx + 3(um² − vn²)` and `w = nE/d` with `Y² = radicand` and `R = w³C`. Both are integral: `‖Y‖² = ‖rad‖ ≤ 1`, and `3v(w) + 1 = v(R) ≥ 0`.
- **The shallow locus** (`affine_row_iff`, `infinity_row_iff`, and their integral forms `affine_iff`, `infinity_iff`). For a primitive direction with `19 ∥ W`, the slope is locally soluble at 19 iff its residue is one of the 36 survivors. The two theorems cover all of `P¹(ℚ₁₉)`: either `n` is a unit, or `19 ∣ n` and `m` is a unit.

### Further obstructions

There are none at 19 in this layer: the shallow locus is exactly the union of the 36 disks.

`other_primes_bad`: 7, 31 and 37 are bad primes for this shape (`u ≡ v (mod 7)`, `31 ∣ v`, `37 ∣ v`). So 19 is the only good prime at which the class of `C` is ramified, and the `goodShape` valuation and unit-digit tests have no analogue at the other primes dividing `C`.

Remaining local conditions lie elsewhere and are not treated here:

- residue restrictions at good primes `p ∤ C`, from the unit class at `v_p(W) ≡ 0`;
- the bad primes 2, 3, 7, 31, 37;
- the real place: positivity, `1 < kq` and `kq³ < 1`.
