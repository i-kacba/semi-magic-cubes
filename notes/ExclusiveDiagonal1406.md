# The class `(37,1,38)` is excluded: Mordell–Weil sieve and 3-descent on `y² = x³ + 16·1406²`

Lean 4.33.1 and formal-conjectures `9097e2f`. Everything was checked in the original environment in the shared
heavy slot, and every built source is byte-identical to this folder. The axioms are at most
`propext`, `Classical.choice` and `Quot.sound`; there is no `sorry` and no `native_decide`.

- Build logs:
  - [exclusive_diagonal_1406_lean.log](../evidence/exclusive_diagonal_1406_lean.log): sieve, bridge, heights,
    exactness, translation, row. One instance-synthesis error in the first run was fixed.
  - [exclusive_diagonal_1406_descent_lean.log](../evidence/exclusive_diagonal_1406_descent_lean.log): rational
    side and the dual-only corollary. One `decide` was replaced by a closed rewrite.
  - [exclusive_diagonal_1406_final_lean.log](../evidence/exclusive_diagonal_1406_final_lean.log): the
    unconditional assembly. All 91 local modules of its import closure are byte-identical to
    this folder.

## Results

**`ExclusiveDiagonal1406Final.row_not_37_1_38`.** No scale-133 row (`H = 152551`, `K = 8727992`)
has exclusive decomposition `(37,1,38)`. There is no hypothesis.

**`ExclusiveDiagonal1406Final.row_four`.** With `ExclusiveDiagonal3926TranslationFive.row_five`,
every such row has one of four exclusive decompositions: `(1,7,8)`, `(31,151,182)`, `(4921,1,8)`,
`(1147,64477,65624)`.

Also unconditional: `ExclusiveDiagonal1406Final.weak3` (`E₆(ℚ) = ℤP₁ + ℤP₂ + ℕT + 3E₆(ℚ)`) and
`finiteIndex1406` (rank at most two). Here `E₆ : y² = x³ + 31629376` (`= 16·1406²`), with
- `P₁ = (−148, 5328)` and `P₂ = (−588596/2025, 242335792/91125)`, from the diagonal points
  `(1,1,1)` and `(41,97,45)` of `37A³ + B³ = 38C³`;
- `T = (0, 5624)`.

The chain of intermediate statements:

| Theorem | Hypothesis |
|---|---|
| `ExclusiveDiagonal1406Row.row_not_37_1_38` | `FiniteIndex1406` |
| `row_not_37_1_38_of_weak3` | `Weak3_1406` |
| `row_not_37_1_38_of_descent` | `RationalSide1406`, `DualClasses1406` |
| `ExclusiveDiagonal1406RowDual.row_not_37_1_38_of_dual` | `DualClasses1406` |

The two descent statements are proved:
- `RationalSide1406` is `ExclusiveDiagonal1406DescentLocal.rationalSide` (this line of work);
- `DualClasses1406` is `ExclusiveDiagonal1406DualClass.dual_classes` (the dual worker).

## Pieces

| File | Content |
|---|---|
| [ExclusiveDiagonal1406Curve.lean](../lean/ExclusiveDiagonal1406Curve.lean) | curve, points, `tors2`, `tors3` (19-adic: `D = 19²·87616`, `4D = 19²·350464`), reduction residues, class calculus, `allowed6` |
| [ExclusiveDiagonal1406Sieve.lean](../lean/ExclusiveDiagonal1406Sieve.lean) | sieve at 5, 157, 193, 11; saturation at 2 (prime 157) and 3 (primes 67, 5); `gen6`, `sieve_point` |
| [ExclusiveDiagonal1406Bridge.lean](../lean/ExclusiveDiagonal1406Bridge.lean) | the row point `(−148AB/C², 10952A³/C³ − 5624)` and `R_mem` |
| [ExclusiveDiagonal1406HeightArith.lean](../lean/ExclusiveDiagonal1406HeightArith.lean), [ExclusiveDiagonal1406Height.lean](../lean/ExclusiveDiagonal1406Height.lean) | height descent: `finiteIndex_of_weak3` |
| [ExclusiveDiagonal1406Exact.lean](../lean/ExclusiveDiagonal1406Exact.lean) | the trivial dual class `η²·1406²` gives `P ∈ 3E₆(ℚ)` |
| [ExclusiveDiagonal1406Translation.lean](../lean/ExclusiveDiagonal1406Translation.lean) | classes `4(−7229 + 7357η)`, `4(7357 − 7229η)` give `P ∓ S ∈ 3E₆(ℚ)`, with `S = P₁ − P₂` |
| [ExclusiveDiagonal1406TranslationWeak.lean](../lean/ExclusiveDiagonal1406TranslationWeak.lean) | `weak3_of_descent` |
| [ExclusiveDiagonal1406Row.lean](../lean/ExclusiveDiagonal1406Row.lean) | the three row theorems |
| [ExclusiveDiagonal1406Descent.lean](../lean/ExclusiveDiagonal1406Descent.lean) | rational Kummer maps `κ₂, κ₁₉, κ₃₇`: `kap_add`, `kap_eq_zero`, `kummer_exact`, `kap_T = (2,2,2)`, `kap_P1 = (0,0,1)` |
| [ExclusiveDiagonal1406DescentLocal.lean](../lean/ExclusiveDiagonal1406DescentLocal.lean) | `local19` (`res(y − c)⁶ = 7^{v₁₉(y−c) mod 3}`), `kap2_eq_kap19`, `rational_side`, `lift_H`, `rationalSide` |
| [ExclusiveDiagonal1406RowDual.lean](../lean/ExclusiveDiagonal1406RowDual.lean) | `weak3_of_dual`, `row_not_37_1_38_of_dual` |
| `ExclusiveDiagonal1406Dual*` (dual worker) | `dual_classes : DualClasses1406` |
| [ExclusiveDiagonal1406Final.lean](../lean/ExclusiveDiagonal1406Final.lean) | `weak3`, `finiteIndex1406`, `row_not_37_1_38`, `row_four` |

**The sieve.** The README sieve uses 13 primes, coefficients modulo 1260, and group orders
divisible by 5 and 7. That needs 5- and 7-saturation, hence the absence of rational 5- and
7-torsion, which has no elementary proof here. A search over good primes with `{2,3}`-smooth
`#E₆(𝔽_p)` found four primes:
- `#E₆(𝔽_p)` is 6, 144, 192, 12 at `p = 5, 157, 193, 11`;
- together they leave no class `(i mod 24, j mod 24, t mod 3)`: 1728 classes, checked by
  `decide +kernel`.

So only saturation at 2 and 3 is needed, where `tors2`/`tors3` hold elementarily.

The row ratios at 5 and 11 are the certified `ExclusiveDiagonalMW.rowU5` and
`ExclusiveDiagonalTorsion.rowU`. Those at 157 and 193 are `rowU157` and `rowU193`.

**Exactness and translation.** These are the 1406 analogs of `ExclusiveDiagonal3926Exact` and
`ExclusiveDiagonal3926Translation`:
- the cover is `t³ − v³ = 11248w³`;
- `S = P₁ − P₂` lifts to `S′ = (−7229 : −7357 : 122)` and has dual class `f(S′) = (−7229 + 7357η)/128`;
- the class constant is `K = (7229 + 14586η)/25461832692575449`;
- `K·f(S′)/(η²·1406²) = (1/343064)³`.

The cofactors were computed by sympy in the original environment and are re-checked by `linear_combination`.

## The rational side

`ExclusiveDiagonal1406Descent*` is `ExclusiveDiagonal3926Descent*` with 13 replaced by 19 and
151 by 37:
- `res(c) = 11`, `res(c²) = 7` and `37 ≡ −1` in `𝔽₁₉`;
- `2⁶ = 7` has order 3 in `𝔽₁₉`, so `κ₂ = κ₁₉`;
- with `κ(P₁) = (0,0,1)` and `κ(T) = (2,2,2)`, take `n = κ₃₇ − κ₂` and `t = 2κ₂`.

## Scope

- This excludes one of the six scale-133 twist classes left by `ExclusiveDiagonalSix.row_six`.
  With `(1,151,26)` (`ExclusiveDiagonal3926TranslationWeak`), four remain.
- The official existence problem is not decided.
