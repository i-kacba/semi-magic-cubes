# Image bound for the 2-descent on `E : y² = x³ + 784`: status

The initial conditional row wrapper is `ExclusiveDiagonalWeakTwoSupportRow.row_not_781_of_image`. The later height descent proves the unconditional exclusion, `ExclusiveDiagonalHeightRow.row_not_781`. `ExclusiveDiagonalSix.image_classes` gives the exact two-class image. [Kernel output](../evidence/exclusive_diagonal_six_kernel.log)

## Earlier proof plan and current status

The valuation support and the nonsquare at G below now have kernel proofs, respectively `ExclusiveDiagonalTwoIdeal.dval_exponent_even` and `ExclusiveDiagonalTwoIdealNonsquare.dval_G_not_sq`. The explicit S-unit computation is open. The following records the original proposed arguments. [Checked support and local tests](ExclusiveDiagonalTwoIdeal.md)

1. **Valuation support.** For every prime ideal `𝔭` of `𝓞_L` not above 2, 3 or 7,
   `v_𝔭(x − θ)` is even.
   - Write `x = a/d²` and `y = b/d³` with `gcd(a, d) = 1`, so `x − θ = (a − d²θ)/d²`. Also
     `(a − d²θ)(a² + ad²θ + d⁴θ²) = a³ + 784d⁶ = b²`.
   - A common prime of the two factors divides `3a²d⁴`-type resultants, so it lies over 3, 7
     or 2.
   - This needs `NumberField L`, `𝓞_L` as a Dedekind domain and multiplicities of prime ideals.
     The Mathlib API exists, but none of it is set up for `AdjoinRoot (X³ + 784)`.
   - `Scale133GenusTwoGlobal*` works over `ℤ`/`ℚ` with `padicValRat`. It does not transfer
     directly to ideals of `𝓞_L`.
2. **Norm restriction.** `N(x − θ) = x³ + 784 = y²` gives only the `ℚ*/ℚ*²` constraint on the
   class. The local conditions at 2, 3, 7 and ∞ then have to cut 64 a-priori classes to 2.
3. **`dval G` is not a square** (the secondary check). This is derived by hand and **not
   kernel-checked**.
   - `−7 − θ = (a₀ + a₁θ + a₂θ²)²` gives the `halve` equations with `x = −7`.
   - Eliminating `a₀` and `a₁` (dividing by `a₂ ≠ 0` and by `1 − 7056a₂²`) leaves
     `729u⁴ − 972u³ + 270u² + 1 = 0` for `u = 784a₂²`.
   - That has no rational root: at `p = 3` the term valuations are `6 + 4k`, `5 + 3k`,
     `3 + 2k` and `0`, and the minimum is attained exactly once for every `k`.
   - The divisor `1 − 7056a₂² = 0` needs a separate check.
