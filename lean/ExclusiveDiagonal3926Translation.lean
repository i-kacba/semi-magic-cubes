import ExclusiveDiagonal3926Exact

/-! # Translation by `±P₂` in the dual descent on `y² = x³ + 16·3926²`

The cover is `H : t³ − v³ = 31408w³` of `E₃ : y² = x³ + 15704²`, with
`φ̂(t : v : w) = (tv/w², (t³ + v³)/(2w³))` and flex origin `O′ = (1 : 1 : 0)`. The point `P₂` lifts to
`S′ = (−70 : −106 : 3)`, because `y(P₂) ± 15704 = −(70/3)³, −(106/3)³`. Its dual class is
`f(S′) = (−70 + 106η)/36`, where `f = (t − ηv)/(t − v)`. Up to cubes this is
`c₁ = 12(−35 + 53η)`. The class of `−P₂` is `c₂ = 12(53 − 35η) = η·c̄₁`.

This file proves, with no hypothesis:

* `transl_P2`: class `c₁` gives `P − P₂ ∈ 3E₃(ℚ)`.
* `transl_mP2`: class `c₂` gives `P + P₂ ∈ 3E₃(ℚ)`, by conjugating to `−P`.

The case `x(P) = x(P₂)` (`P = ±P₂`) is excluded; `x_P2` handles it directly.

How `transl_P2` goes:
* `P′ − S′ = R(t, v, w)` is quadratic: the negated third point of the line through `P′` and
  `−S′ = (106 : 70 : 3)`, divided by 2 (`tR`, `vR`, `wR`).
* `H_R` is `F(R) = q·F`.
* `E_R` matches `x(φ̂(R))` with Mathlib's `x(P + (−P₂))`.
* `f(R)/f(P′) = (35 + 88η)/277442568 · (ℓ_B/ℓ_A)³` (`K_R`), with
  `ℓ_A = −3t + 3ηv + (106η − 70)w` through `S′` and `T′ = (η : 1 : 0)`, and `ℓ_B` through
  `−(S′ + T′)` and `O′`.
* Since `(35 + 88η)·c₁ = 277442568·η²·3926² / 3926³`, the class `c₁` becomes `η²·3926²`, and
  `ExclusiveDiagonal3926Exact.exact_class0` applies to `P − P₂`.

The cofactors were found by exact polynomial division (sympy); Lean re-checks each one with
`linear_combination`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal3926Translation

open WeierstrassCurve ExclusiveDiagonal3926Sieve RectangleQuotientRankDual NumberField
open ExclusiveDiagonalMW (curve_a₁ curve_a₂ curve_a₃)
open ExclusiveDiagonalReduction (negY_c)

/-! ## The point `P′ − S′` of the cover -/

def tR (t v w : ℤ) : ℤ := 3710 * t ^ 2 - 5618 * t * v + 141336 * v * w - 3297840 * w ^ 2
def vR (t v w : ℤ) : ℤ := 2450 * t * v + 141336 * t * w - 3710 * v ^ 2 - 4993872 * w ^ 2
def wR (t v w : ℤ) : ℤ := -159 * t ^ 2 + 5618 * t * w + 105 * v ^ 2 - 2450 * v * w

theorem H_R {t v w : ℤ} (hH : t ^ 3 - v ^ 3 = 31408 * w ^ 3) :
    tR t v w ^ 3 - vR t v w ^ 3 = 31408 * wR t v w ^ 3 := by
  simp only [tR, vR, wR]
  linear_combination (177314889032*t^3 - 231980141400*t^2*v - 13382508271392*t^2*w + 101166135000*t*v^2 + 11672177025600*t*v*w + 336673226957184*t*w^2 - 14706125000*v^3 - 2545108020000*v^2*w - 146822606985600*v*w^2 - 2823308840941056*w^3) * hH

/-- `x(P + (−P₂))·36w²(9tv − 7420w²)² = (27(t³ + v³) − 1534016w³)² − 4(9tv − 7420w²)²(9tv + 7420w²)`,
and this equals `36w²(9tv − 7420w²)²·t_R v_R / w_R²`. -/
theorem E_R {t v w : ℚ} (hH : t ^ 3 - v ^ 3 = 31408 * w ^ 3) :
    ((27 * (t ^ 3 + v ^ 3) - 1534016 * w ^ 3) ^ 2 -
        4 * (9 * t * v - 7420 * w ^ 2) ^ 2 * (9 * t * v + 7420 * w ^ 2)) *
        (-159 * t ^ 2 + 5618 * t * w + 105 * v ^ 2 - 2450 * v * w) ^ 2 =
      36 * w ^ 2 * (9 * t * v - 7420 * w ^ 2) ^ 2 *
        ((3710 * t ^ 2 - 5618 * t * v + 141336 * v * w - 3297840 * w ^ 2) *
          (2450 * t * v + 141336 * t * w - 3710 * v ^ 2 - 4993872 * w ^ 2)) := by
  linear_combination (18429849*t^7 - 1302375996*t^6*w - 24341310*t^5*v^2 + 567963900*t^5*v*w + 23008642596*t^5*w^2 - 18429849*t^4*v^3 + 860059620*t^4*v^2*w - 20068057800*t^4*v*w^2 - 1515354061392*t^4*w^3 + 8037225*t^3*v^4 + 927305496*t^3*v^3*w + 65153368980*t^3*v^2*w^2 + 107085020338368*t^3*w^4 + 24341310*t^2*v^5 - 567963900*t^2*v^4*w - 49513624596*t^2*v^3*w^2 - 3822559322400*t^2*v^2*w^3 + 3408119971200*t^2*v*w^4 - 1891835359311168*t^2*w^5 - 860059620*t*v^5*w + 20068057800*t*v^4*w^2 + 102890142794880*t*v^2*w^4 + 630297559382400*t*v*w^5 - 29413886104512000*t*w^6 - 8037225*v^7 + 375070500*v^6*w - 4375822500*v^5*w^2 + 1165709588400*v^4*w^3 - 54399780792000*v^3*w^4 + 634664109240000*v^2*w^5 - 44541027529689600*v*w^6 + 1039290642359424000*w^7) * hH

/-- The class identity `277442568·f(R)·ℓ_A³ = (35 + 88η)·f(P′)·ℓ_B³`, cleared of denominators. -/
theorem K_R {R : Type*} [CommRing R] {z t v w : R} (hz : z ^ 2 + z + 1 = 0)
    (hH : t ^ 3 - v ^ 3 = 31408 * w ^ 3) :
    277442568 * (((3710 * t ^ 2 - 5618 * t * v + 141336 * v * w - 3297840 * w ^ 2) -
        z * (2450 * t * v + 141336 * t * w - 3710 * v ^ 2 - 4993872 * w ^ 2)) * (t - v) *
        (-3 * t + 3 * z * v + (106 * z - 70) * w) ^ 3) =
      (35 + 88 * z) * ((t - z * v) * ((3710 * t ^ 2 - 5618 * t * v + 141336 * v * w - 3297840 * w ^ 2) -
        (2450 * t * v + 141336 * t * w - 3710 * v ^ 2 - 4993872 * w ^ 2)) *
        ((-210 * z - 528) * t + (210 * z + 528) * v + 23556 * z * w) ^ 3) := by
  linear_combination (3023531280000*t^3*z^4 + 24008605362000*t^3*z^3 + 66411556041600*t^3*z^2 + 70863251880960*t^3*z - 8677767969360*t^3 - 3023531280000*t^2*v*z^5 - 39654361026000*t^2*v*z^4 - 190647999637200*t^2*v*z^3 - 414520678535040*t^2*v*z^2 - 284080014809568*t^2*v*z - 29031144481152*t^2*v - 1132645786272000*t^2*w*z^4 - 6435680642445600*t^2*w*z^3 - 10996952358712320*t^2*w*z^2 - 1253160672734880*t^2*w*z - 2673552483594720*t^2*w + 15645755664000*t*v^2*z^5 + 156056054187600*t*v^2*z^4 + 596323730630880*t*v^2*z^3 + 927175208750208*t*v^2*z^2 + 588899844529920*t*v^2*z + 159067735956432*t*v^2 + 1132645786272000*t*v*w*z^5 + 11143976734144800*t*v*w*z^4 + 37703998459895040*t*v*w*z^3 + 39711060057835296*t*v*w*z^2 + 18916088047627680*t*v*w*z + 6745161227223744*t*v*w + 154273486547980800*t*w^2*z^4 + 553653598765700160*t*w^2*z^3 + 250731785365064640*t*w^2*z^2 + 304029808175882880*t*w^2*z - 11950868342387520*t*w^2 - 31819610592000*v^3*z^5 - 281462383288800*v^3*z^4 - 844722298712880*v^3*z^3 - 1030207572535680*v^3*z^2 - 722008854070560*v^3*z - 209829657295440*v^3 - 4708296091699200*v^2*w*z^5 - 33858346712037120*v^2*w*z^4 - 75996489944662560*v^2*w*z^3 - 72051088344015456*v^2*w*z^2 - 40728542561048160*v^2*w*z - 6256067566735584*v^2*w - 154273486547980800*v*w^2*z^5 - 1036408373506658880*v*w^2*z^4 - 1788777589180720320*v*w^2*z^3 - 1441249113246838272*v*w^2*z^2 - 667164099003787008*v*w^2*z - 10899208813409280*v*w^2 - 8985445593122718720*w^3*z^4 - 10937011124489748480*w^3*z^3 - 9833339786852050560*w^3*z^2 - 847894193729331840*w^3*z + 1103671337637697920*w^3) * hH + (28796079312000*t^2*v^4*z^3 + 181508793429600*t^2*v^4*z^2 + 213889751835552*t^2*v^4*z + 69875575406208*t^2*v^4 + 7151300610854400*t^2*v^3*w*z^3 + 33962940254134944*t^2*v^3*w*z^2 + 29015646279942816*t^2*v^3*w*z + 239059280547360*t^2*v^3*w + 482754774740958720*t^2*v^2*w^2*z^3 + 1538045803815655680*t^2*v^2*w^2*z^2 + 512967548853264960*t^2*v^2*w^2*z + 31587912448223040*t^2*v^2*w^2 + 8985445593122718720*t^2*v*w^3*z^3 + 20782687055947524864*t^2*v*w^3*z^2 - 1613542986698018688*t^2*v*w^3*z - 3482684909930543616*t^2*v*w^3 + 132467634852669043200*t^2*w^4*z^2 - 165591519737133934080*t^2*w^4*z - 43621147552960373760*t^2*w^4 + 74940327221760*t*v^5*z^2 + 279175790872368*t*v^5*z + 139954081889232*t*v^5 - 3575650305427200*t*v^4*w*z^3 - 7170033754095264*t*v^4*w*z^2 + 4728675773334240*t*v^4*w*z + 6017008286188224*t*v^4*w - 482754774740958720*t*v^3*w^2*z^3 - 913794047597965248*t*v^3*w^2*z^2 + 134559506044686528*t*v^3*w^2*z - 20688703634813760*t*v^3*w^2 - 18414768967243444224*t*v^2*w^3*z^3 - 9859177935432124416*t*v^2*w^3*z^2 + 12929147490344477184*t*v^2*w^3*z + 6190651500966781056*t*v^2*w^3 - 179170495998533664768*t*v*w^4*z^3 + 284655307055560316928*t*v*w^4*z^2 + 626668904906044236288*t*v*w^4*z + 158052305355599895552*t*v*w^4 + 4544750776308110484480*t*w^5*z^2 + 7709566011110214451200*t*w^5*z - 61521181828287068160*t*w^5 - 28796079312000*v^6*z^3 - 256449120651360*v^6*z^2 - 493065542707920*v^6*z - 209829657295440*v^6 - 3575650305427200*v^5*w*z^3 - 26792906500039680*v^5*w*z^2 - 33744322053277056*v^5*w*z - 6256067566735584*v^5*w - 624251756217690432*v^4*w^2*z^2 - 647527054897951488*v^4*w^2*z - 10899208813409280*v^4*w^2 + 8081018334091422720*v^3*w^3*z^3 - 14215561059849327360*v^3*w^3*z^2 - 19414312417699355520*v^3*w^3*z - 5486658538697481600*v^3*w^3 + 66866471205676167168*v^2*w^4*z^3 - 1053805988236244825088*v^2*w^4*z^2 - 1116912744219547012608*v^2*w^4*z - 183040640518770358272*v^2*w^4 - 2894583015820893855744*v*w^5*z^3 - 30531197204096043866112*v*w^5*z^2 - 18397212594123761409024*v*w^5*z - 656154041480978826240*v*w^5 - 282214875188798349557760*w^6*z^2 - 61294770209175670702080*w^6*z + 34664109372524816271360*w^6) * hz

/-! ## The points `±P₂` -/

theorem hP2m : E3.Nonsingular (7420 / 9) (767008 / 27) := E3_nonsing (by norm_num)

/-- `−P₂ = (7420/9, 767008/27)`. -/
def P2m : E3.Point := .some (7420 / 9) (767008 / 27) hP2m

theorem P2m_eq : P2m = -P2 := by
  rw [P2, Affine.Point.neg_some, P2m]
  simp only [negY_c]
  norm_num

/-- `x = 7420/9` forces `P = ±P₂`. -/
theorem x_P2 {y : ℚ} (h : E3.Nonsingular (7420 / 9) y) :
    Affine.Point.some (7420 / 9) y h = P2 ∨ Affine.Point.some (7420 / 9) y h = P2m := by
  have e := eqn3 h
  have hy : (y + 767008 / 27) * (y - 767008 / 27) = 0 := by linear_combination e
  rcases mul_eq_zero.mp hy with h1 | h1
  · left; have : y = -767008 / 27 := by linarith
    subst this; rfl
  · right; have : y = 767008 / 27 := by linarith
    subst this; rfl

/-! ## Translation of the class `c₁ = 12(−35 + 53η)` -/

section Eisenstein

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

include hζ in
/-- **Class `c₁ = 12(−35 + 53η)`: `P − P₂ ∈ 3E₃(ℚ)`.** -/
theorem transl_P2 {x y : ℚ} (h : E3.Nonsingular x y) {t v w : ℤ}
    (hH : t ^ 3 - v ^ 3 = 31408 * w ^ 3) (hw : w ≠ 0) (htv : t ≠ v)
    (hx : x = (t * v : ℚ) / w ^ 2) (hy : y = ((t : ℚ) ^ 3 + v ^ 3) / (2 * w ^ 3))
    (hxS : x ≠ 7420 / 9) {γ δ : 𝓞 K} (hδ : δ ≠ 0)
    (he : ((t : 𝓞 K) - v * η) * δ ^ 3 = ((t - v : ℤ) : 𝓞 K) * (12 * (-35 + 53 * η)) * γ ^ 3) :
    ∃ Q : E3.Point, Affine.Point.some x y h + P2m = (3 : ℕ) • Q := by
  have hrel := RectangleQuotientRankFactorization.eta_rel hζ
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hq : (t : ℚ) ^ 3 - (v : ℚ) ^ 3 = 31408 * (w : ℚ) ^ 3 := by exact_mod_cast hH
  have hDq : 9 * (t : ℚ) * v - 7420 * w ^ 2 ≠ 0 := by
    intro h0; apply hxS; rw [hx]; field_simp; linear_combination h0
  have hDz : 9 * t * v - 7420 * w ^ 2 ≠ 0 := by
    intro h0; apply hDq; exact_mod_cast h0
  -- the cover point `R` of `P − P₂`
  set TR := tR t v w with hTR
  set VR := vR t v w with hVR
  set WR := wR t v w with hWR
  have hHR : TR ^ 3 - VR ^ 3 = 31408 * WR ^ 3 := H_R hH
  have eR := E_R hq
  have cTR : ((TR : ℤ) : ℚ) = 3710 * (t : ℚ) ^ 2 - 5618 * t * v + 141336 * v * w - 3297840 * w ^ 2 := by
    rw [hTR, tR]; push_cast; ring
  have cVR : ((VR : ℤ) : ℚ) = 2450 * (t : ℚ) * v + 141336 * t * w - 3710 * v ^ 2 - 4993872 * w ^ 2 := by
    rw [hVR, vR]; push_cast; ring
  have cWR : ((WR : ℤ) : ℚ) = -159 * (t : ℚ) ^ 2 + 5618 * t * w + 105 * v ^ 2 - 2450 * v * w := by
    rw [hWR, wR]; push_cast; ring
  rw [← cTR, ← cVR, ← cWR] at eR
  -- `w_R ≠ 0`
  have hWR0 : WR ≠ 0 := by
    intro h0
    have hq0 : ((WR : ℤ) : ℚ) = 0 := by exact_mod_cast h0
    rw [hq0] at eR
    have hTV0q : (TR : ℚ) * VR = 0 := by
      have : 36 * (w : ℚ) ^ 2 * (9 * (t : ℚ) * v - 7420 * w ^ 2) ^ 2 * ((TR : ℚ) * VR) = 0 := by
        rw [← eR]; ring
      exact (mul_eq_zero.mp this).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw')) (pow_ne_zero 2 hDq))
    have hTV0 : TR * VR = 0 := by exact_mod_cast hTV0q
    have hTV : TR = VR := by
      have : TR ^ 3 = VR ^ 3 := by rw [h0] at hHR; linear_combination hHR
      exact (Odd.pow_inj (by decide : Odd 3)).mp this
    have hT0 : TR = 0 := by
      rw [← hTV] at hTV0; exact mul_self_eq_zero.mp hTV0
    have hV0 : VR = 0 := by rw [← hTV, hT0]
    rw [hTR, tR] at hT0; rw [hVR, vR] at hV0; rw [hWR, wR] at h0
    -- `2R = (−(Lv − 70Q), −(Lt − 106Q), Lw − 3Q)` with `L` linear and `Q` quadratic
    have et : (11236 * t - 4900 * v - 282672 * w) * t -
        106 * (106 * t ^ 2 - 70 * v ^ 2 - 94224 * w ^ 2) = 0 := by linear_combination -2 * hV0
    have ev' : (11236 * t - 4900 * v - 282672 * w) * v -
        70 * (106 * t ^ 2 - 70 * v ^ 2 - 94224 * w ^ 2) = 0 := by linear_combination -2 * hT0
    have ew : (11236 * t - 4900 * v - 282672 * w) * w -
        3 * (106 * t ^ 2 - 70 * v ^ 2 - 94224 * w ^ 2) = 0 := by linear_combination 2 * h0
    have hLD : (11236 * t - 4900 * v - 282672 * w) ^ 2 * (9 * t * v - 7420 * w ^ 2) = 0 := by
      linear_combination 9 * ((11236 * t - 4900 * v - 282672 * w) * v) * et +
        9 * 106 * (106 * t ^ 2 - 70 * v ^ 2 - 94224 * w ^ 2) * ev' -
        7420 * ((11236 * t - 4900 * v - 282672 * w) * w +
          3 * (106 * t ^ 2 - 70 * v ^ 2 - 94224 * w ^ 2)) * ew
    have hL0 : 11236 * t - 4900 * v - 282672 * w = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp hLD).resolve_right hDz)
    have hQ0 : 106 * t ^ 2 - 70 * v ^ 2 - 94224 * w ^ 2 = 0 := by
      have : 3 * (106 * t ^ 2 - 70 * v ^ 2 - 94224 * w ^ 2) = 0 := by
        linear_combination w * hL0 - ew
      linarith
    have hsq : 6595680 * (3 * v - 70 * w) ^ 2 = 0 := by
      linear_combination (11236 * t + 4900 * v + 282672 * w) * hL0 - 1191016 * hQ0
    have h3v : 3 * v - 70 * w = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp hsq).resolve_left (by norm_num))
    have h3t : 11236 * (3 * t - 106 * w) = 0 := by linear_combination 3 * hL0 + 4900 * h3v
    have h3t' : 3 * t - 106 * w = 0 := (mul_eq_zero.mp h3t).resolve_left (by norm_num)
    exact hDz (by linear_combination (3 * v) * h3t' + 106 * w * h3v)
  have htvR : TR ≠ VR := by
    intro h0
    apply hWR0
    have : 31408 * WR ^ 3 = 0 := by rw [← hHR, h0]; ring
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      ((mul_eq_zero.mp this).resolve_left (by norm_num))
  have hWRq : (WR : ℚ) ≠ 0 := by exact_mod_cast hWR0
  -- `x(P − P₂) = t_R v_R / w_R²`
  have hlam : (((y - 767008 / 27) / (x - 7420 / 9)) ^ 2 - x - 7420 / 9) *
      (36 * (w : ℚ) ^ 2 * (9 * (t : ℚ) * v - 7420 * w ^ 2) ^ 2) =
      (27 * ((t : ℚ) ^ 3 + v ^ 3) - 1534016 * w ^ 3) ^ 2 -
        4 * (9 * (t : ℚ) * v - 7420 * w ^ 2) ^ 2 * (9 * (t : ℚ) * v + 7420 * w ^ 2) := by
    have hxw : x * (w : ℚ) ^ 2 = t * v := by rw [hx]; field_simp
    have hl : ((y - 767008 / 27) / (x - 7420 / 9)) * (6 * w * (9 * (t : ℚ) * v - 7420 * w ^ 2)) =
        27 * ((t : ℚ) ^ 3 + v ^ 3) - 1534016 * w ^ 3 := by
      have hl0 : ((y - 767008 / 27) / (x - 7420 / 9)) * (x - 7420 / 9) = y - 767008 / 27 :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr hxS)
      have hyw : 2 * (w : ℚ) ^ 3 * y = (t : ℚ) ^ 3 + v ^ 3 := by rw [hy]; field_simp
      linear_combination (-54 * (w : ℚ) * ((y - 767008 / 27) / (x - 7420 / 9))) * hxw +
        54 * (w : ℚ) ^ 3 * hl0 + 27 * hyw
    linear_combination (((y - 767008 / 27) / (x - 7420 / 9)) * (6 * w * (9 * (t : ℚ) * v - 7420 * w ^ 2)) +
      (27 * ((t : ℚ) ^ 3 + v ^ 3) - 1534016 * w ^ 3)) * hl -
      36 * (9 * (t : ℚ) * v - 7420 * w ^ 2) ^ 2 * hxw
  have hx3 : E3.addX x (7420 / 9) (E3.slope x (7420 / 9) y (767008 / 27)) =
      ((TR : ℚ) * (VR : ℚ)) / (WR : ℚ) ^ 2 := by
    rw [Affine.slope_of_X_ne hxS]
    simp only [Affine.addX, curve_a₁, curve_a₂, mul_zero, add_zero, sub_zero]
    rw [eq_div_iff (pow_ne_zero 2 hWRq)]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (36 : ℚ) ≠ 0)
      (pow_ne_zero 2 hw')) (pow_ne_zero 2 hDq))
    linear_combination (WR : ℚ) ^ 2 * hlam + eR
  -- the class of `R` is `η²·3926²`
  have hHK : (t : 𝓞 K) ^ 3 - (v : 𝓞 K) ^ 3 = 31408 * (w : 𝓞 K) ^ 3 := by exact_mod_cast hH
  have kid := K_R (R := 𝓞 K) hrel hHK
  have cT : ((TR : ℤ) : 𝓞 K) = 3710 * (t : 𝓞 K) ^ 2 - 5618 * t * v + 141336 * v * w - 3297840 * w ^ 2 := by
    rw [hTR, tR]; push_cast; ring
  have cV : ((VR : ℤ) : 𝓞 K) = 2450 * (t : 𝓞 K) * v + 141336 * t * w - 3710 * v ^ 2 - 4993872 * w ^ 2 := by
    rw [hVR, vR]; push_cast; ring
  have hAP : ((t : 𝓞 K) - v) ≠ 0 := by
    rw [← Int.cast_sub]; exact_mod_cast sub_ne_zero.mpr htv
  have hK1 : (277442568 : 𝓞 K) ≠ 0 := by norm_num
  have hclass : ((TR : 𝓞 K) - VR * η) * (3926 * δ * (-3 * (t : 𝓞 K) + 3 * η * v + (106 * η - 70) * w)) ^ 3 =
      ((TR - VR : ℤ) : 𝓞 K) * (η ^ 2 * 15413476) *
        (γ * ((-210 * η - 528) * (t : 𝓞 K) + (210 * η + 528) * v + 23556 * η * w)) ^ 3 := by
    apply mul_left_cancel₀ (mul_ne_zero hK1 hAP)
    push_cast at he ⊢
    rw [cT, cV]
    linear_combination (3926 : 𝓞 K) ^ 3 * δ ^ 3 * kid +
      (3926 : 𝓞 K) ^ 3 * (35 + 88 * (η : 𝓞 K)) *
        ((3710 * (t : 𝓞 K) ^ 2 - 5618 * t * v + 141336 * v * w - 3297840 * w ^ 2) -
          (2450 * (t : 𝓞 K) * v + 141336 * t * w - 3710 * v ^ 2 - 4993872 * w ^ 2)) *
        ((-210 * η - 528) * (t : 𝓞 K) + (210 * η + 528) * v + 23556 * η * w) ^ 3 * he -
      57712200 * (3926 : 𝓞 K) ^ 2 * ((t : 𝓞 K) - v) *
        ((3710 * (t : 𝓞 K) ^ 2 - 5618 * t * v + 141336 * v * w - 3297840 * w ^ 2) -
          (2450 * (t : 𝓞 K) * v + 141336 * t * w - 3710 * v ^ 2 - 4993872 * w ^ 2)) * γ ^ 3 *
        ((-210 * η - 528) * (t : 𝓞 K) + (210 * η + 528) * v + 23556 * η * w) ^ 3 * hrel
  -- `ℓ_A(P′) ≠ 0`, since `P′ ≠ S′`
  have hlA : (-3 * (t : 𝓞 K) + 3 * η * v + (106 * η - 70) * w) ≠ 0 := by
    intro h0
    have hp : ev (η : 𝓞 K) ((-3 * t - 70 * w, 3 * v + 106 * w) : ℤ × ℤ) =
        ev (η : 𝓞 K) ((0, 0) : ℤ × ℤ) := by
      simp only [ev]; push_cast; linear_combination h0
    have hpp := RectangleQuotientRankFactorization.ev_inj hζ hp
    simp only [Prod.mk.injEq] at hpp
    apply hDz
    linear_combination (-3 * v) * hpp.1 - 70 * w * hpp.2
  have hδ' : 3926 * δ * (-3 * (t : 𝓞 K) + 3 * η * v + (106 * η - 70) * w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hδ) hlA
  rw [P2m, Affine.Point.add_of_X_ne hxS]
  exact ExclusiveDiagonal3926Exact.exact_class0 hζ _ hHR htvR hx3 hδ' hclass

include hζ in
/-- **Class `c₂ = 12(53 − 35η)`: `P + P₂ ∈ 3E₃(ℚ)`**, by conjugating to `−P`, which has
class `c₁`. -/
theorem transl_mP2 {x y : ℚ} (h : E3.Nonsingular x y) {t v w : ℤ}
    (hH : t ^ 3 - v ^ 3 = 31408 * w ^ 3) (hw : w ≠ 0) (htv : t ≠ v)
    (hx : x = (t * v : ℚ) / w ^ 2) (hy : y = ((t : ℚ) ^ 3 + v ^ 3) / (2 * w ^ 3))
    (hxS : x ≠ 7420 / 9) {γ δ : 𝓞 K} (hδ : δ ≠ 0)
    (he : ((t : 𝓞 K) - v * η) * δ ^ 3 = ((t - v : ℤ) : 𝓞 K) * (12 * (53 - 35 * η)) * γ ^ 3) :
    ∃ Q : E3.Point, Affine.Point.some x y h + P2 = (3 : ℕ) • Q := by
  have hrel := RectangleQuotientRankFactorization.eta_rel hζ
  have hcube := RectangleQuotientRankFactorization.eta_cube hζ
  have hrel2 := root_sq hrel
  obtain ⟨dp, rfl⟩ := RectangleQuotientRankFactorization.ev_surj hζ δ
  obtain ⟨gp, rfl⟩ := RectangleQuotientRankFactorization.ev_surj hζ γ
  have eL : ∀ z : 𝓞 K, ev z ((t, -v) : ℤ × ℤ) = (t : 𝓞 K) - v * z := fun z => by
    simp only [ev]; push_cast; ring
  have eC : ∀ z : 𝓞 K, ev z ((636, -420) : ℤ × ℤ) = 636 - 420 * z := fun z => by
    simp only [ev]; push_cast; ring
  -- the class equation as pairs, then conjugated (`η ↦ η²`)
  have hp : zmul ((t, -v) : ℤ × ℤ) (zcube dp) =
      zmul (zsmul (t - v) ((636, -420) : ℤ × ℤ)) (zcube gp) := by
    apply RectangleQuotientRankFactorization.ev_inj hζ
    rw [ev_zmul hrel, ev_zmul hrel, ev_zcube hrel, ev_zcube hrel, ev_zsmul, eL, eC]
    push_cast at he ⊢
    linear_combination he
  have hc := congrArg (ev ((η : 𝓞 K) ^ 2)) hp
  rw [ev_zmul hrel2, ev_zmul hrel2, ev_zcube hrel2, ev_zcube hrel2, ev_zsmul, eL, eC] at hc
  push_cast at hc
  have hδ2 : ev ((η : 𝓞 K) ^ 2) dp ≠ 0 := by
    intro h0
    apply hδ
    have hn := ev_norm hrel dp
    rw [h0, mul_zero] at hn
    have : dp = (0, 0) := znorm_eq_zero (by exact_mod_cast hn.symm)
    rw [this]; simp [ev]
  -- `−P = (x, −y)` with cover point `(−v : −t : w)` of class `c₁`
  have hN : E3.Nonsingular x (-y) := E3_nonsing (by linear_combination eqn3 h)
  have hneg : -(Affine.Point.some x y h) = Affine.Point.some x (-y) hN := by
    rw [Affine.Point.neg_some]; simp only [negY3]
  obtain ⟨Q, hQ⟩ := transl_P2 hζ hN (t := -v) (v := -t) (w := w)
    (by linear_combination hH) hw (fun h0 => htv (by linarith)) (by rw [hx]; push_cast; ring)
    (by rw [hy]; push_cast; ring) hxS hδ2 (γ := ev ((η : 𝓞 K) ^ 2) gp) (by
      push_cast
      linear_combination (η : 𝓞 K) * hc + ((v : 𝓞 K) * (ev ((η : 𝓞 K) ^ 2) dp) ^ 3 -
        420 * ((t : 𝓞 K) - v) * (ev ((η : 𝓞 K) ^ 2) gp) ^ 3) * hcube)
  refine ⟨-Q, ?_⟩
  rw [neg_nsmul, ← hQ, ← hneg, P2m_eq, neg_add, neg_neg, neg_neg]

end Eisenstein

end OMA.SemiMagicCubes.ExclusiveDiagonal3926Translation

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Translation.H_R
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Translation.K_R
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Translation.transl_P2
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Translation.transl_mP2
