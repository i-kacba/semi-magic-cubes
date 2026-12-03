# Prime-ideal valuations of the 2-descent map on `E : y² = x³ + 784`

For the diagonal twist `(7,1,8)` at scale 133, `ExclusiveDiagonalImageCriterion.row_not_781` has one
global hypothesis left, `ImageBound`: for every `P ∈ E(ℚ)`, `dval P` or `dval P · dval G` is a
square in `L = AdjoinRoot (X³ + 784) = ℚ(θ)`. This round proves the ideal-theoretic, norm and
real-place inputs of that bound, and that `dval G` is not a square. `ImageBound` follows from height descent in [ExclusiveDiagonalSix.lean](../lean/ExclusiveDiagonalSix.lean).

Everything below is kernel-checked with Lean 4.33.1, standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`), no `sorry` and no `native_decide`. Builds, source and olean
hashes and the `#print axioms` output are in [ExclusiveDiagonalTwoIdeal.log](../evidence/ExclusiveDiagonalTwoIdeal.log).

## Proved, no hypothesis

Setup in [ExclusiveDiagonalTwoIdeal.lean](../lean/ExclusiveDiagonalTwoIdeal.lean): `numberField_L`,
`finrank_L` (`[L : ℚ] = 3`), `R = 𝓞 L`, `V = HeightOneSpectrum R`. The fractional-ideal API
(`principal`, `exponent`, `half`, `principal_valuation`) is restated for this field from
`Scale133GenusTwoGlobalIdealHalves`.

| Theorem | Statement, for every `P : E.Point` |
|---|---|
| `dval_valuation_sq` | every valuation `v : Valuation L Γ` with `v 2 = v 3 = v 7 = 1`: `∃ t, v (dval P) = t ^ 2` |
| `dval_even` | every `v : V` with `(42 : 𝓞 L) ∉ v.asIdeal`: `Even (WithZero.log (v.valuation L (dval P)))` |
| `dval_even_of_not_above` | the same, for `v` lying over none of `2ℤ`, `3ℤ`, `7ℤ` (`liesOver_iff_mem`) |
| `dval_exponent_even` | the exponent of such a `v` in the principal fractional ideal `(dval P)` is even |
| `dval_ideal_split` | `∃ B`, `(dval P) / B²` has exponent `e_v % 2` at every `v`, and `0` when `42 ∉ v` |
| `norm_sub_theta`, `dval_norm_sq` | `N(x − θ) = x³ + 784`; `N(dval P)` is a rational square |
| `dval_real_pos` | `σ (dval P) > 0` for the real embedding `σ : θ ↦ −784^{1/3}` |
| `real_sign` | if `c ≠ 0` and `c · dval P` is a square in `L`, then `σ c > 0` |
| `dval_G_not_sq` | `−7 − θ` is not a square in `L` |
| `G_not_double` | `G ∉ 2E(ℚ)` |

How they go:

- **Valuations.** With `d = x − θ`, `y² = d · (d² + 3θd + 3θ²)` (`curve_factor`). Where 2, 3, 7
  are units, `θ³ = −784` makes `θ` a unit (`theta_unit`), so `3θ²` is one. If `v d ≠ 1`, the
  second factor has value `1` or `v d²`, and `v d` is a square either way. The prime-ideal
  versions specialize this to `HeightOneSpectrum.valuation` and `FractionalIdeal.count`.
- **Norm.** In the power basis, multiplication by `x − θ` is `x − M_θ`, and `charpoly M_θ =
  X³ + 784`. The power basis uses `AdjoinRoot`'s `ℚ`-algebra, so `convert` with
  `Subsingleton.elim` matches it with the field's instance.
- **Real place** ([ExclusiveDiagonalTwoIdealReal.lean](../lean/ExclusiveDiagonalTwoIdealReal.lean)).
  `(x − r)(x² + xr + r²) = y² ≥ 0` with `x² + xr + r² > 0` and `r < 0`, and `x ≠ r` by
  `no_cube`.
- **`dval G` is not a square**
  ([ExclusiveDiagonalTwoIdealNonsquare.lean](../lean/ExclusiveDiagonalTwoIdealNonsquare.lean)). Hensel at
  `1` gives `z ∈ ℤ₅` with `z³ = −784` (`cubeRoot5`), and `θ ↦ z` embeds `L` in `ℚ₅`. A square root
  of `−7 − θ` would map into `ℤ₅` (integral over `ℤ₅`), and reducing modulo 5 gives `a² = −7 − b`
  with `b³ = −784` in `𝔽₅`. There `b = 1` (`residue_root`) and `2` is not a square
  (`two_not_square`). `G_not_double` then follows from `dval_hom R R`.

## Conditional on the class group

`dval_sUnit_mul_sq k hcl P`: if every invertible fractional ideal `I` has `I ^ (2k+1)` principal
(`hcl`), then `dval P = u · s²` with `v.valuation L u = 1` at every `v ∌ 42`. Take
`(dval P) = 𝔞𝔟²` from `dval_ideal_split`, `𝔟^(2k+1) = (β)` and `u = dval P^(2k+1) / β²`. The ideal
of `u` is `𝔞^(2k+1)`.

## Remaining steps of the independent ideal-theoretic computation

These are pending exact lemmas. The PARI values are exploratory data from
[ExclusiveDiagonalWeakTwo.md](ExclusiveDiagonalWeakTwo.md) and are not kernel-checked.

1. **Class group.** `hcl` for some `k`. PARI gives `Cl(L) ≅ ℤ/3`, so `k = 1`. This needs `𝓞 L`
   (PARI's integral basis is not the power basis) and a Minkowski-bound class computation.
2. **`S`-unit classes.** Explicit generators of `O_S^×/O_S^{×2}`, `S` the primes above 2, 3, 7:
   `−1`, a unit generating `O_L^×` modulo `±O_L^{×2}` (PARI: `ε = −(θ² + 14θ + 28)/84`), and
   elements for the `S`-ideal classes. PARI counts 64 classes.
3. **Local images at 2, 3 and 7.** Together with `dval_norm_sq` and `real_sign`, they must cut
   these classes to `{1, −7 − θ}`. `dval_G_not_sq` shows that these two classes are distinct.

The intended assembly is not formalized: items 1 to 3 with `dval_sUnit_mul_sq` give
`ImageBound`, and then the kernel-checked `row_not_781` excludes `(7,1,8)` at scale 133.

This round adds no `ReductionHom`, dyadic genus-two or witness-search work.
