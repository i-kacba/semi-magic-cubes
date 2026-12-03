import ExclusiveDiagonalExactness

/-! # Translation by `S = G + T` in the φ-descent, and `Weak3` for `E : y² = x³ + 784`

`ExclusiveDiagonalExactness.kernel_cases` leaves the points of `ker κ` with `φ`-class `π₁` or
`η·π₂`. This file proves, with no hypothesis, that they lie in `∓S + 3E(ℚ)`. Composed with
`P ↦ P + κ(P)•T`, this gives `Weak3`. Then `not_781_of_weak2` excludes the class `(7,1,8)` from
`Weak2` and the reduction maps at 11, 17, 23 and 71 alone.

The translation is low-degree, done on the cover `H : t³ − v³ = 56w³` with origin `O′ = (1:1:0)`
(a flex):

* `P′ − S′ = R(t, v, w)` is quadratic: the negated third point of the line through `P′` and
  `−S′ = (4, 2, 1)` (`tR`, `vR`, `wR`). `H_R` is `F(R) = q·F`, and `E_R` matches `x(φ̂(R))` with
  Mathlib's `x(P + (−S))`.
* The Kummer function `f = (t − ηv)/(t − v)` has divisor `3(T′) − 3(O′)`, `T′ = (η : 1 : 0)`.
  So `f(R)/f(P′) = (3η + 1)/10584 · (ℓ_B/ℓ_A)³` with lines `ℓ_A = −t + ηv + (4η − 2)w` (through
  `S′` and `T′`) and `ℓ_B` (`K_R`). Since `(3η + 1)·π₁ = −7η²`, the class `π₁` becomes
  `η²·7²`, and `exact_class0` applies to `P − S`.
* The class `η·π₂` reduces to `π₁` by `P ↦ −P`: conjugate the class equation and use
  `(t : v : w) ↦ (−v : −t : w)`.
* Exceptional points: `P = ±S` (where `x = 8`) are handled directly. `ℓ_A(P′) ≠ 0` and
  `w_R ≠ 0` otherwise. The identity `O` is covered by `kernel_cases`.

PARI found the cofactors (`exclusive_diagonal_translation_cofactor.gp`); Lean re-checks each one
with `linear_combination`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalTranslation

open WeierstrassCurve ExclusiveDiagonalMW ExclusiveDiagonalTorsion ExclusiveDiagonalKummer
  RectangleQuotientRankDual NumberField

/-! ## The point `P′ − S′` of the cover -/

def tR (t v w : ℤ) : ℤ := 4 * t ^ 2 - 8 * t * v + 28 * v * w - 56 * w ^ 2
def vR (t v w : ℤ) : ℤ := 2 * t * v + 28 * t * w - 4 * v ^ 2 - 112 * w ^ 2
def wR (t v w : ℤ) : ℤ := -2 * t ^ 2 + 8 * t * w + v ^ 2 - 2 * v * w

theorem H_R {t v w : ℤ} (hH : t ^ 3 - v ^ 3 = 56 * w ^ 3) :
    tR t v w ^ 3 - vR t v w ^ 3 = 56 * wR t v w ^ 3 := by
  simp only [tR, vR, wR]
  linear_combination (512*t^3 + (-384*v - 5376*w)*t^2 + (96*v^2 + 2688*w*v + 18816*w^2)*t + (-8*v^3 - 336*w*v^2 - 4704*w^2*v - 21952*w^3)) * hH

/-- `x(P − S)` from the cover: `x(P + (8, 36))·4w²(tv − 8w²)² = (t³ + v³ − 72w³)² − 4(tv − 8w²)²(tv + 8w²)`
and this equals `4w²(tv − 8w²)²·t_R v_R / w_R²`. -/
theorem E_R {t v w : ℚ} (hH : t ^ 3 - v ^ 3 = 56 * w ^ 3) :
    ((t ^ 3 + v ^ 3 - 72 * w ^ 3) ^ 2 - 4 * (t * v - 8 * w ^ 2) ^ 2 * (t * v + 8 * w ^ 2)) *
        (-2 * t ^ 2 + 8 * t * w + v ^ 2 - 2 * v * w) ^ 2 =
      4 * w ^ 2 * (t * v - 8 * w ^ 2) ^ 2 * ((4 * t ^ 2 - 8 * t * v + 28 * v * w - 56 * w ^ 2) *
        (2 * t * v + 28 * t * w - 4 * v ^ 2 - 112 * w ^ 2)) := by
  linear_combination (4*t^7 - 32*w*t^6 + (-4*v^2 + 8*w*v + 64*w^2)*t^5 + (-4*v^3 + 16*w*v^2 - 32*w^2*v - 352*w^3)*t^4 + (v^4 + 28*w*v^3 + 132*w^2*v^2 + 2816*w^4)*t^3 + (4*v^5 - 8*w*v^4 - 96*w^2*v^3 - 1120*w^3*v^2 + 320*w^4*v - 5632*w^5)*t^2 + (-16*w*v^5 + 32*w^2*v^4 + 2944*w^4*v^2 + 1792*w^5*v - 7168*w^6)*t + (-v^7 + 4*w*v^6 - 4*w^2*v^5 + 200*w^3*v^4 - 800*w^4*v^3 + 800*w^5*v^2 - 14336*w^6*v + 28672*w^7)) * hH

/-- The class identity `10584·f(R)·ℓ_A³ = (3η + 1)·f(P′)·ℓ_B³`, cleared of denominators. -/
theorem K_R {R : Type*} [CommRing R] {z t v w : R} (hz : z ^ 2 + z + 1 = 0)
    (hH : t ^ 3 - v ^ 3 = 56 * w ^ 3) :
    10584 * (((4 * t ^ 2 - 8 * t * v + 28 * v * w - 56 * w ^ 2) -
        z * (2 * t * v + 28 * t * w - 4 * v ^ 2 - 112 * w ^ 2)) * (t - v) *
        (-t + z * v + (4 * z - 2) * w) ^ 3) =
      (3 * z + 1) * ((t - z * v) * ((4 * t ^ 2 - 8 * t * v + 28 * v * w - 56 * w ^ 2) -
        (2 * t * v + 28 * t * w - 4 * v ^ 2 - 112 * w ^ 2)) *
        ((-6 * z - 18) * t + (6 * z + 18) * v + 84 * z * w) ^ 3) := by
  linear_combination ((18144*z - 72576)*t^3 + ((96768*z + 311472)*v + (1439424*z + 465696)*w)*t^2 + ((-311472*z - 341712)*v^2 + (-2032128*z + 127008)*w*v + (3132864*z + 5249664)*w^2)*t + ((90720*z + 18144)*v^3 + (592704*z - 592704)*w*v^2 + (-169344*z - 2878848)*w^2*v)) * hH + ((2592*z^2 + 21600*z + 53568)*t^6 + ((-2592*z^3 - 35856*z^2 - 172368*z - 312768)*v + (-127008*z^2 - 731808*z - 883008)*w)*t^5 + ((14256*z^3 + 148608*z^2 + 543024*z + 525312)*v^2 + (127008*z^3 + 1294272*z^2 + 4100544*z + 991872)*w*v + (2322432*z^2 + 7922880*z - 4838400)*w^2)*t^4 + ((-29808*z^3 - 278208*z^2 - 758592*z - 358992)*v^3 + (-562464*z^3 - 4088448*z^2 - 6852384*z - 598752)*w*v^2 + (-2322432*z^3 - 15652224*z^2 - 16136064*z + 1052352)*w^2*v + (-19305216*z^2 - 11346048*z - 846720)*w^3)*t^3 + ((29808*z^3 + 241488*z^2 + 438480*z + 439776)*v^4 + (870912*z^3 + 4983552*z^2 + 5763744*z + 1118880)*w*v^3 + (7729344*z^3 + 28703808*z^2 + 13571712*z + 1741824)*w^2*v^2 + (19305216*z^3 + 54867456*z^2 + 15071616*z + 11346048)*w^3*v + (52157952*z^2 + 7112448*z + 33191424)*w^4)*t^2 + ((-14256*z^3 - 57888*z^2 - 168048*z - 365040)*v^5 + (-562464*z^3 - 2286144*z^2 - 3628800*z - 36288)*w*v^4 + (-7729344*z^3 - 20079360*z^2 - 8394624*z + 4923072)*w^2*v^3 + (-42166656*z^3 - 40981248*z^2 - 5757696*z - 16257024)*w^3*v^2 + (-71124480*z^3 - 11854080*z^2 - 64012032*z - 2370816)*w^4*v + (-23708160*z^2 - 161215488*z + 298722816)*w^5)*t + ((2592*z^3 - 20736*z^2 + 95904*z + 18144)*v^6 + (127008*z^3 + 223776*z^2 + 1348704*z - 592704)*w*v^5 + (2322432*z^3 + 4705344*z^2 + 3036096*z - 2878848)*w^2*v^4 + (19305216*z^3 + 11346048*z^2 + 846720*z + 1016064)*w^3*v^3 + (71124480*z^3 - 40303872*z^2 + 56899584*z - 30820608)*w^4*v^2 + (99574272*z^3 - 142248960*z^2 + 194406912*z - 165957120)*w^5*v)) * hz

/-! ## The points `±S` -/

theorem hS8 : E.Nonsingular 8 36 := E_nonsing (by norm_num)

/-- `−S = (8, 36)`. -/
def Sm : E.Point := .some 8 36 hS8

theorem S_eq : G + T = -Sm := by
  rw [G, T, Affine.Point.add_of_X_ne (by norm_num), Sm, Affine.Point.neg_some]
  simp only [Affine.Point.some.injEq]
  rw [Affine.slope_of_X_ne (by norm_num)]
  simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, curve_a₁, curve_a₂,
    curve_a₃]
  norm_num

/-- `x = 8` forces `P = ±S`. -/
theorem x_eight {y : ℚ} (h : E.Nonsingular 8 y) :
    Affine.Point.some 8 y h = Sm ∨ Affine.Point.some 8 y h = -Sm := by
  have e := eqn h
  have hy : (y - 36) * (y + 36) = 0 := by linear_combination e
  rcases mul_eq_zero.mp hy with h1 | h1
  · left; have : y = 36 := by linarith
    subst this; rfl
  · right; have : y = -36 := by linarith
    subst this; rw [Sm, Affine.Point.neg_some]; simp only [negY_E]

/-! ## Translation of the class `π₁` -/

section Eisenstein

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

include hζ in
/-- **Class `π₁`: `P − S ∈ 3E(ℚ)`.** -/
theorem transl_pi1 {x y : ℚ} (h : E.Nonsingular x y) {t v w : ℤ}
    (hH : t ^ 3 - v ^ 3 = 56 * w ^ 3) (hw : w ≠ 0) (htv : t ≠ v)
    (hx : x = (t * v : ℚ) / w ^ 2) (hy : y = ((t : ℚ) ^ 3 + v ^ 3) / (2 * w ^ 3)) (hx8 : x ≠ 8)
    {γ δ : 𝓞 K} (hδ : δ ≠ 0)
    (he : ((t : 𝓞 K) - v * η) * δ ^ 3 = ((t - v : ℤ) : 𝓞 K) * (1 - 2 * η) * γ ^ 3) :
    ∃ Q : E.Point, Affine.Point.some x y h + Sm = (3 : ℕ) • Q := by
  have hrel := RectangleQuotientRankFactorization.eta_rel hζ
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hq : (t : ℚ) ^ 3 - (v : ℚ) ^ 3 = 56 * (w : ℚ) ^ 3 := by exact_mod_cast hH
  have h8 : (t : ℚ) * v - 8 * w ^ 2 ≠ 0 := by
    intro h0; apply hx8; rw [hx]; field_simp; linear_combination h0
  -- the cover point `R` of `P − S`
  set TR := tR t v w with hTR
  set VR := vR t v w with hVR
  set WR := wR t v w with hWR
  have hHR : TR ^ 3 - VR ^ 3 = 56 * WR ^ 3 := H_R hH
  have eR := E_R hq
  have cTR : ((TR : ℤ) : ℚ) = 4 * (t : ℚ) ^ 2 - 8 * t * v + 28 * v * w - 56 * w ^ 2 := by
    rw [hTR, tR]; push_cast; ring
  have cVR : ((VR : ℤ) : ℚ) = 2 * (t : ℚ) * v + 28 * t * w - 4 * v ^ 2 - 112 * w ^ 2 := by
    rw [hVR, vR]; push_cast; ring
  have cWR : ((WR : ℤ) : ℚ) = -2 * (t : ℚ) ^ 2 + 8 * t * w + v ^ 2 - 2 * v * w := by
    rw [hWR, wR]; push_cast; ring
  rw [← cTR, ← cVR, ← cWR] at eR
  -- `w_R ≠ 0`
  have hWR0 : WR ≠ 0 := by
    intro h0
    have hq0 : ((WR : ℤ) : ℚ) = 0 := by exact_mod_cast h0
    rw [hq0] at eR
    have hTV0q : (TR : ℚ) * VR = 0 := by
      have : 4 * (w : ℚ) ^ 2 * ((t : ℚ) * v - 8 * w ^ 2) ^ 2 * ((TR : ℚ) * VR) = 0 := by
        rw [← eR]; ring
      exact (mul_eq_zero.mp this).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw')) (pow_ne_zero 2 h8))
    have hTV0 : TR * VR = 0 := by exact_mod_cast hTV0q
    have hTV : TR = VR := by
      have : TR ^ 3 = VR ^ 3 := by rw [h0] at hHR; linear_combination hHR
      exact (Odd.pow_inj (by decide : Odd 3)).mp this
    have hT0 : TR = 0 := by
      rw [← hTV] at hTV0; exact mul_self_eq_zero.mp hTV0
    have hV0 : VR = 0 := by rw [← hTV, hT0]
    rw [hTR, tR] at hT0; rw [hVR, vR] at hV0; rw [hWR, wR] at h0
    apply h8
    have key : t * v - 8 * w ^ 2 = 0 := by
      by_cases hd0 : 8 * t - 2 * v - 28 * w = 0
      · have hv : v = 4 * t - 14 * w := by linarith
        subst hv
        have e14 : 14 * (t - 4 * w) ^ 2 = 0 := by linear_combination h0
        have ht : t = 4 * w := by
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
            ((mul_eq_zero.mp e14).resolve_left (by norm_num))
          linarith
        rw [ht]; ring
      · have e1 : (8 * t - 2 * v - 28 * w) * (t - 4 * w) = 0 := by
          linear_combination -hV0 - 4 * h0
        have e2 : (8 * t - 2 * v - 28 * w) * (v - 2 * w) = 0 := by
          linear_combination -hT0 - 2 * h0
        have ht : t = 4 * w := by linarith [(mul_eq_zero.mp e1).resolve_left hd0]
        have hv : v = 2 * w := by linarith [(mul_eq_zero.mp e2).resolve_left hd0]
        rw [ht, hv]; ring
    exact_mod_cast key
  have htvR : TR ≠ VR := by
    intro h0
    apply hWR0
    have : 56 * WR ^ 3 = 0 := by rw [← hHR, h0]; ring
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      ((mul_eq_zero.mp this).resolve_left (by norm_num))
  have hWRq : (WR : ℚ) ≠ 0 := by exact_mod_cast hWR0
  -- `x(P − S) = t_R v_R / w_R²`
  have hx8' : (t : ℚ) * v / w ^ 2 - 8 ≠ 0 := by rw [← hx]; exact sub_ne_zero.mpr hx8
  have hx8e : x - 8 = ((t : ℚ) * v - 8 * w ^ 2) / w ^ 2 := by rw [hx]; field_simp
  have hlam : (((y - 36) / (x - 8)) ^ 2 - x - 8) * (4 * (w : ℚ) ^ 2 * ((t : ℚ) * v - 8 * w ^ 2) ^ 2) =
      ((t : ℚ) ^ 3 + v ^ 3 - 72 * w ^ 3) ^ 2 - 4 * ((t : ℚ) * v - 8 * w ^ 2) ^ 2 *
        ((t : ℚ) * v + 8 * w ^ 2) := by
    have hxw : x * (w : ℚ) ^ 2 = t * v := by rw [hx]; field_simp
    have hl : ((y - 36) / (x - 8)) * (2 * w * ((t : ℚ) * v - 8 * w ^ 2)) =
        (t : ℚ) ^ 3 + v ^ 3 - 72 * w ^ 3 := by
      have hl0 : ((y - 36) / (x - 8)) * (x - 8) = y - 36 :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr hx8)
      have hyw : 2 * (w : ℚ) ^ 3 * y = (t : ℚ) ^ 3 + v ^ 3 := by rw [hy]; field_simp
      linear_combination (-2 * (w : ℚ) * ((y - 36) / (x - 8))) * hxw + 2 * (w : ℚ) ^ 3 * hl0 + hyw
    linear_combination (((y - 36) / (x - 8)) * (2 * w * ((t : ℚ) * v - 8 * w ^ 2)) +
      ((t : ℚ) ^ 3 + v ^ 3 - 72 * w ^ 3)) * hl - 4 * ((t : ℚ) * v - 8 * w ^ 2) ^ 2 * hxw
  have hx3 : E.addX x 8 (E.slope x 8 y 36) = ((TR : ℚ) * (VR : ℚ)) / (WR : ℚ) ^ 2 := by
    rw [Affine.slope_of_X_ne hx8]
    simp only [Affine.addX, curve_a₁, curve_a₂, mul_zero, add_zero, sub_zero]
    rw [eq_div_iff (pow_ne_zero 2 hWRq)]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℚ) ≠ 0)
      (pow_ne_zero 2 hw')) (pow_ne_zero 2 h8))
    linear_combination (WR : ℚ) ^ 2 * hlam + eR
  -- the class of `R` is `η²·7²`
  have hHK : (t : 𝓞 K) ^ 3 - (v : 𝓞 K) ^ 3 = 56 * (w : 𝓞 K) ^ 3 := by exact_mod_cast hH
  have kid := K_R (R := 𝓞 K) hrel hHK
  have cT : ((TR : ℤ) : 𝓞 K) = 4 * (t : 𝓞 K) ^ 2 - 8 * t * v + 28 * v * w - 56 * w ^ 2 := by
    rw [hTR, tR]; push_cast; ring
  have cV : ((VR : ℤ) : 𝓞 K) = 2 * (t : 𝓞 K) * v + 28 * t * w - 4 * v ^ 2 - 112 * w ^ 2 := by
    rw [hVR, vR]; push_cast; ring
  have hAP : ((t : 𝓞 K) - v) ≠ 0 := by
    rw [← Int.cast_sub]; exact_mod_cast sub_ne_zero.mpr htv
  have hclass : ((TR : 𝓞 K) - VR * η) * (42 * δ * (-(t : 𝓞 K) + η * v + (4 * η - 2) * w)) ^ 3 =
      ((TR - VR : ℤ) : 𝓞 K) * (η ^ 2 * 49) *
        (-γ * ((-6 * η - 18) * (t : 𝓞 K) + (6 * η + 18) * v + 84 * η * w)) ^ 3 := by
    apply mul_left_cancel₀ hAP
    push_cast at he ⊢
    rw [cT, cV]
    linear_combination 7 * δ ^ 3 * kid +
      7 * (3 * (η : 𝓞 K) + 1) * ((4 * (t : 𝓞 K) ^ 2 - 8 * t * v + 28 * v * w - 56 * w ^ 2) -
        (2 * (t : 𝓞 K) * v + 28 * t * w - 4 * v ^ 2 - 112 * w ^ 2)) *
        ((-6 * η - 18) * (t : 𝓞 K) + (6 * η + 18) * v + 84 * η * w) ^ 3 * he +
      7 * ((t : 𝓞 K) - v) * ((4 * (t : 𝓞 K) ^ 2 - 8 * t * v + 28 * v * w - 56 * w ^ 2) -
        (2 * (t : 𝓞 K) * v + 28 * t * w - 4 * v ^ 2 - 112 * w ^ 2)) * γ ^ 3 *
        ((-6 * η - 18) * (t : 𝓞 K) + (6 * η + 18) * v + 84 * η * w) ^ 3 * hrel
  -- `ℓ_A(P′) ≠ 0`, since `P′ ≠ S′`
  have hlA : (-(t : 𝓞 K) + η * v + (4 * η - 2) * w) ≠ 0 := by
    intro h0
    have hp : ev (η : 𝓞 K) ((-t - 2 * w, v + 4 * w) : ℤ × ℤ) = ev (η : 𝓞 K) ((0, 0) : ℤ × ℤ) := by
      simp only [ev]; push_cast; linear_combination h0
    have hpp := RectangleQuotientRankFactorization.ev_inj hζ hp
    simp only [Prod.mk.injEq] at hpp
    apply h8
    have ht : t = -2 * w := by linarith [hpp.1]
    have hv : v = -4 * w := by linarith [hpp.2]
    rw [ht, hv]; push_cast; ring
  have hδ' : 42 * δ * (-(t : 𝓞 K) + η * v + (4 * η - 2) * w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hδ) hlA
  rw [Sm, Affine.Point.add_of_X_ne hx8]
  exact ExclusiveDiagonalExactness.exact_class0 hζ _ hHR htvR hx3 hδ' hclass

include hζ in
/-- **Class `η·π₂`: `P + S ∈ 3E(ℚ)`**, by conjugating to `−P`, which has class `π₁`. -/
theorem transl_pi2 {x y : ℚ} (h : E.Nonsingular x y) {t v w : ℤ}
    (hH : t ^ 3 - v ^ 3 = 56 * w ^ 3) (hw : w ≠ 0) (htv : t ≠ v)
    (hx : x = (t * v : ℚ) / w ^ 2) (hy : y = ((t : ℚ) ^ 3 + v ^ 3) / (2 * w ^ 3)) (hx8 : x ≠ 8)
    {γ δ : 𝓞 K} (hδ : δ ≠ 0)
    (he : ((t : 𝓞 K) - v * η) * δ ^ 3 = ((t - v : ℤ) : 𝓞 K) * (η * (3 + 2 * η)) * γ ^ 3) :
    ∃ Q : E.Point, Affine.Point.some x y h + -Sm = (3 : ℕ) • Q := by
  have hrel := RectangleQuotientRankFactorization.eta_rel hζ
  have hcube := RectangleQuotientRankFactorization.eta_cube hζ
  have hrel2 := root_sq hrel
  obtain ⟨dp, rfl⟩ := RectangleQuotientRankFactorization.ev_surj hζ δ
  obtain ⟨gp, rfl⟩ := RectangleQuotientRankFactorization.ev_surj hζ γ
  -- the class equation as pairs, then conjugated (`η ↦ η²`)
  have hp : zmul (ExclusiveDiagonalPhi.LX t v) (zcube dp) = zmul (zsmul (t - v) ((-2, 1) : ℤ × ℤ)) (zcube gp) := by
    apply RectangleQuotientRankFactorization.ev_inj hζ
    rw [ev_zmul hrel, ev_zmul hrel, ev_zcube hrel, ev_zcube hrel, ev_zsmul,
      ExclusiveDiagonalSelmer.ev_LX', show ev (η : 𝓞 K) ((-2, 1) : ℤ × ℤ) = -2 + η by simp [ev]]
    push_cast at he ⊢
    linear_combination he + ((t : 𝓞 K) - v) * (ev (η : 𝓞 K) gp) ^ 3 * (2 : 𝓞 K) * hrel
  have hc := congrArg (ev ((η : 𝓞 K) ^ 2)) hp
  rw [ev_zmul hrel2, ev_zmul hrel2, ev_zcube hrel2, ev_zcube hrel2, ev_zsmul,
    ExclusiveDiagonalSelmer.ev_LX',
    show ev ((η : 𝓞 K) ^ 2) ((-2, 1) : ℤ × ℤ) = -2 + η ^ 2 by simp [ev]] at hc
  push_cast at hc
  have hδ2 : ev ((η : 𝓞 K) ^ 2) dp ≠ 0 := by
    intro h0
    apply hδ
    have hn := ev_norm hrel dp
    rw [h0, mul_zero] at hn
    have : dp = (0, 0) := znorm_eq_zero (by exact_mod_cast hn.symm)
    rw [this]; simp [ev]
  -- `−P = (x, −y)` with cover point `(−v : −t : w)` of class `π₁`
  have hN : E.Nonsingular x (-y) := E_nonsing (by linear_combination eqn h)
  have hneg : -(Affine.Point.some x y h) = Affine.Point.some x (-y) hN := by
    rw [Affine.Point.neg_some]; simp only [negY_E]
  obtain ⟨Q, hQ⟩ := transl_pi1 hζ hN (t := -v) (v := -t) (w := w)
    (by linear_combination hH) hw (fun h0 => htv (by linarith)) (by rw [hx]; push_cast; ring)
    (by rw [hy]; push_cast; ring) hx8 hδ2 (γ := ev ((η : 𝓞 K) ^ 2) gp) (by
      push_cast
      linear_combination (η : 𝓞 K) * hc + ((v : 𝓞 K) * (ev ((η : 𝓞 K) ^ 2) dp) ^ 3 +
        ((t : 𝓞 K) - v) * (ev ((η : 𝓞 K) ^ 2) gp) ^ 3) * hcube)
  refine ⟨-Q, ?_⟩
  rw [neg_nsmul, ← hQ, ← hneg, neg_add, neg_neg]

end Eisenstein

/-! ## `Weak3` -/

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- **`ker κ ⊆ {0, S, −S} + 3E(ℚ)`**, the identity and `±S` included. -/
theorem kernel_three (P : E.Point) (hk : kappa P = 0) :
    ∃ Q : E.Point, P = (3 : ℕ) • Q ∨ P = -Sm + (3 : ℕ) • Q ∨ P = Sm + (3 : ℕ) • Q := by
  rcases ExclusiveDiagonalExactness.kernel_cases P hk with ⟨Q, hQ⟩ |
    ⟨x, y, h, t, v, w, rfl, -, hw, hH, htv, hx, hy, c, γ, δ, hc, hδ, he⟩
  · exact ⟨Q, Or.inl hQ⟩
  by_cases hx8 : x = 8
  · subst hx8
    rcases x_eight h with h1 | h1
    · exact ⟨0, Or.inr (Or.inr (by rw [h1, nsmul_zero, add_zero]))⟩
    · exact ⟨0, Or.inr (Or.inl (by rw [h1, nsmul_zero, add_zero]))⟩
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  rcases hc with rfl | rfl
  · rw [show ev hζ.toInteger ExclusiveDiagonalPhi.pi1 = 1 - 2 * hζ.toInteger by
      simp only [ev, ExclusiveDiagonalPhi.pi1]; push_cast; ring] at he
    obtain ⟨Q, hQ⟩ := transl_pi1 hζ h hH hw htv hx hy hx8 hδ he
    exact ⟨Q, Or.inr (Or.inl (by rw [← hQ]; abel))⟩
  · rw [show ev hζ.toInteger ExclusiveDiagonalPhi.pi2 = 3 + 2 * hζ.toInteger by
      simp only [ev, ExclusiveDiagonalPhi.pi2]; push_cast; ring] at he
    obtain ⟨Q, hQ⟩ := transl_pi2 hζ h hH hw htv hx hy hx8 hδ he
    exact ⟨Q, Or.inr (Or.inr (by rw [← hQ]; abel))⟩

lemma zsmul_T (j : ℤ) : j • T = ((j % 3).toNat : ℕ) • T := by
  have h3 : (3 : ℤ) • T = 0 := by rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul, three_T]
  have e : j = j % 3 + 3 * (j / 3) := by omega
  have e3 : (3 * (j / 3)) • T = 0 := by rw [mul_comm, ← smul_smul, h3, zsmul_zero]
  conv_lhs => rw [e, add_zsmul, e3, add_zero]
  rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg j (by norm_num))]

/-- **`Weak3` holds**: `E(ℚ) = ℤG + ℕT + 3E(ℚ)`. -/
theorem weak3 : Weak3 := by
  intro P
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ZMod 3) = kappa P := ⟨(kappa P).val, ZMod.natCast_zmod_val _⟩
  have hk0 : kappa (P + k • T) = 0 := by
    rw [map_add, map_nsmul, kappa_apply T, kap_T, ← hk, nsmul_eq_mul]
    have : ∀ a : ZMod 3, a + a * 2 = 0 := by decide
    exact this _
  have hSG : -Sm = G + T := S_eq.symm
  obtain ⟨Q, hQ | hQ | hQ⟩ := kernel_three _ hk0
  · refine ⟨0, (((-(k : ℤ)) % 3).toNat), Q, ?_⟩
    rw [← zsmul_T, show P = P + k • T - k • T from (add_sub_cancel_right _ _).symm, hQ]
    module
  · refine ⟨1, (((1 - (k : ℤ)) % 3).toNat), Q, ?_⟩
    rw [← zsmul_T, show P = P + k • T - k • T from (add_sub_cancel_right _ _).symm, hQ, hSG]
    module
  · refine ⟨-1, (((-1 - (k : ℤ)) % 3).toNat), Q, ?_⟩
    have hS : Sm = -(G + T) := by rw [← hSG, neg_neg]
    rw [← zsmul_T, show P = P + k • T - k • T from (add_sub_cancel_right _ _).symm, hQ, hS]
    module

/-- **`(7,1,8)` from the 2-Selmer statement alone.** With `Weak3` proved, `Weak2` and the
reduction homomorphisms at 11, 17, 23, 71 exclude the class. -/
theorem not_781_of_weak2 (hW2 : Weak2) (h11 : ReductionHom 11) (h17 : ReductionHom 17)
    (h23 : ReductionHom 23) (h71 : ReductionHom 71) {a b c w h P0 P1 P2 : ℕ} (hab : a < b)
    (hbc : b < c) (cop : a.Coprime w) (hb : b ^ 3 = a ^ 3 + 152551 * w ^ 3)
    (hc : c ^ 3 = a ^ 3 + 8727992 * w ^ 3) (hh : 0 < h) (q2 : 0 < P2)
    (e0 : b - a = h * (7 * P0 ^ 3)) (e1 : c - b = h * (1 * P1 ^ 3)) (e2 : c - a = h * (8 * P2 ^ 3))
    (c02 : Nat.Coprime (7 * P0 ^ 3) (8 * P2 ^ 3)) (c12 : Nat.Coprime (1 * P1 ^ 3) (8 * P2 ^ 3)) :
    False :=
  not_781_of_weak hW2 weak3 h11 h17 h23 h71 hab hbc cop hb hc hh q2 e0 e1 e2 c02 c12

end OMA.SemiMagicCubes.ExclusiveDiagonalTranslation

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTranslation.transl_pi1
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTranslation.transl_pi2
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTranslation.kernel_three
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTranslation.weak3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalTranslation.not_781_of_weak2
