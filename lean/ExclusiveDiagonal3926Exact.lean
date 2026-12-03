import ExclusiveDiagonal3926Height
import RectangleQuotientRankFactorization

/-! # Exactness of the trivial dual class on `y² = x³ + 16·3926²`

The cover of `E₃ : y² = x³ + 15704²` is `H : t³ − v³ = 31408w³`, with
`φ̂(t : v : w) = (tv/w², (t³ + v³)/(2w³))`. This is `ExclusiveDiagonal3926DescentCover.lift_H`,
with `(a, b) = (t, v)`. The dual descent element is `(t − ηv)/(t − v)` in `ℚ(ζ₃)`, as for
`y² = x³ + 784` in `ExclusiveDiagonalExactness`.

This file proves, with no hypothesis, that the trivial class `η²·3926²` gives `P ∈ 3E₃(ℚ)`
(`exact_class0`).

* The preimage is explicit. Put `g = −7852·λγ/δ = g₁ + g₂η` with `λ = η − 1`. Then
  `(t − ηv)/(t − v) = −λ g³/282672`, where `282672 = 9·31408`.
* The two coordinates are `282672t = (t − v)(a + b)` and `−282672v = (t − v)(2b − a)`, with
  `a = g₁³ + g₂³ − 3g₁g₂²` and `b = 3g₁²g₂ − 3g₁g₂²`. Their sum gives
  `g₁g₂(g₁ − g₂) = 31408`.
* `exact_core`: `Q = (g₁² − g₁g₂, g₁³ − g₁²g₂ − 15704)` is a rational point of `E₃`, and
  `x(3Q) = x(P)`, so `P = ±3Q`.
  - The tripling is `ExclusiveDiagonal3926Height.triple_some3`: `x(3Q) = Fx3/Gx3` with
    `Gx3 = ψ₃²`.
  - The identity `9N(g)²·Fx3(x_Q) + (a + b)(2b − a)·Gx3(x_Q) ≡ 0 mod g₁g₂(g₁ − g₂) − 31408` has
    a cofactor computed by exact polynomial division. The same division at `c = 28` reproduces
    the published 784 cofactor of `ExclusiveDiagonalExactness.exact_core`. Here it is checked by
    `linear_combination`.
* The class `η²·3926²` is `−λ/282672` modulo cubes: `9 = λ⁴η` and `282672 = 2⁴·3²·13·151`.
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal3926Exact

open WeierstrassCurve ExclusiveDiagonal3926Sieve ExclusiveDiagonal3926Height
  RectangleQuotientRankDual NumberField

/-- `a`, `b` with `(1 − η)(g₁ + g₂η)³ = (a + b) + (2b − a)η`, and the norm `N(g)`. -/
def aa (g1 g2 : ℚ) : ℚ := g1 ^ 3 + g2 ^ 3 - 3 * g1 * g2 ^ 2
def bb (g1 g2 : ℚ) : ℚ := 3 * g1 ^ 2 * g2 - 3 * g1 * g2 ^ 2
def NN (g1 g2 : ℚ) : ℚ := g1 ^ 2 - g1 * g2 + g2 ^ 2

/-- **Exactness, rational core.** If `282672t = (t − v)(a + b)` and `−282672v = (t − v)(2b − a)`
for some `g = g₁ + g₂η`, then the point `P = (tv/w², ·)` of `E₃` is three times a rational
point. -/
theorem exact_core {t v w g1 g2 x y : ℚ} (hH : t ^ 3 - v ^ 3 = 31408 * w ^ 3) (hA : t - v ≠ 0)
    (h1 : 282672 * t = (t - v) * (aa g1 g2 + bb g1 g2))
    (h2 : -(282672 * v) = (t - v) * (2 * bb g1 g2 - aa g1 g2))
    (h : E3.Nonsingular x y) (hx : x = t * v / w ^ 2) :
    ∃ Q : E3.Point, Affine.Point.some x y h = (3 : ℕ) • Q := by
  -- the constraint `g₁g₂(g₁ − g₂) = 31408`
  have e0 : (t - v) * (282672 - 3 * bb g1 g2) = 0 := by linear_combination h1 + h2
  have e1 := (mul_eq_zero.mp e0).resolve_left hA
  have hC : g1 * g2 * (g1 - g2) = 31408 := by
    simp only [bb] at e1; linear_combination (-1 / 9 : ℚ) * e1
  have hN0 : NN g1 g2 ≠ 0 := by
    intro h0
    simp only [NN] at h0
    have hg2 : g2 = 0 := by nlinarith [sq_nonneg (2 * g1 - g2), sq_nonneg g2]
    rw [hg2] at hC; norm_num at hC
  -- `94224 w = (t − v) N(g)`
  have hv : 282672 * v = -((t - v) * (2 * bb g1 g2 - aa g1 g2)) := by linarith
  have eN : (282672 : ℚ) ^ 2 * (t ^ 2 + t * v + v ^ 2) = 3 * (t - v) ^ 2 * NN g1 g2 ^ 3 := by
    rw [show (282672 : ℚ) ^ 2 * (t ^ 2 + t * v + v ^ 2) =
      (282672 * t) ^ 2 + (282672 * t) * (282672 * v) + (282672 * v) ^ 2 by ring, h1, hv]
    simp only [aa, bb, NN]; ring
  have hw3 : w ^ 3 = ((t - v) * NN g1 g2 / 94224) ^ 3 := by
    have e : 31408 * w ^ 3 = (t - v) * (t ^ 2 + t * v + v ^ 2) := by linear_combination -hH
    linear_combination (1 / 31408 : ℚ) * e + ((t - v) / (31408 * 282672 ^ 2)) * eN
  have hwN : w = (t - v) * NN g1 g2 / 94224 := (Odd.pow_inj (by decide : Odd 3)).mp hw3
  -- `x(P) = −(a + b)(2b − a)/(9N²)`
  have hprod : (282672 * t) * (-(282672 * v)) =
      ((t - v) * (aa g1 g2 + bb g1 g2)) * ((t - v) * (2 * bb g1 g2 - aa g1 g2)) := by
    linear_combination (-(282672 * v)) * h1 + ((t - v) * (aa g1 g2 + bb g1 g2)) * h2
  have hxw : x * ((t - v) * NN g1 g2 / 94224) ^ 2 = t * v := by
    have hw0 : w ≠ 0 := by
      rw [hwN]; exact div_ne_zero (mul_ne_zero hA hN0) (by norm_num)
    rw [hx, ← hwN]; field_simp
  have k : (t - v) ^ 2 * (x * (9 * NN g1 g2 ^ 2)) =
      (t - v) ^ 2 * (-((aa g1 g2 + bb g1 g2) * (2 * bb g1 g2 - aa g1 g2))) := by
    linear_combination (282672 ^ 2 : ℚ) * hxw - hprod
  have hx9 := mul_left_cancel₀ (pow_ne_zero 2 hA) k
  -- the preimage `Q`
  have hQe : (g1 ^ 3 - g1 ^ 2 * g2 - 15704) ^ 2 = (g1 ^ 2 - g1 * g2) ^ 3 + 246615616 := by
    linear_combination (g1 ^ 2 * (g1 - g2)) * hC
  have hQ : E3.Nonsingular (g1 ^ 2 - g1 * g2) (g1 ^ 3 - g1 ^ 2 * g2 - 15704) := E3_nonsing hQe
  have hxq0 : g1 ^ 2 - g1 * g2 ≠ 0 := by
    intro h0
    have : (31408 : ℚ) = 0 := by linear_combination -hC + g2 * h0
    norm_num at this
  obtain ⟨x', y', h', h3, hx'⟩ := triple_some3 hQ hxq0
  have hG0 : Gx3 (g1 ^ 2 - g1 * g2) ≠ 0 := by
    rw [Gx3]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hxq0))
      (pow_ne_zero _ (no_cube4 _))
  -- `x(3Q) = x(P)`
  have hF : 9 * NN g1 g2 ^ 2 * Fx3 (g1 ^ 2 - g1 * g2) +
      (aa g1 g2 + bb g1 g2) * (2 * bb g1 g2 - aa g1 g2) * Gx3 (g1 ^ 2 - g1 * g2) = 0 := by
    simp only [aa, bb, NN, Fx3, Gx3]
    linear_combination (234*g1^18*g2 - 2106*g1^17*g2^2 + 8406*g1^16*g2^3 + 7349472*g1^16 - 19512*g1^15*g2^4 - 58795776*g1^15*g2 + 28971*g1^14*g2^5 + 205219872*g1^14*g2^2 - 28413*g1^13*g2^6 - 407613024*g1^13*g2^3 + 18207*g1^12*g2^7 + 502308144*g1^12*g2^4 - 17756324352*g1^12*g2 - 7101*g1^11*g2^8 - 390087360*g1^11*g2^5 + 106537946112*g1^11*g2^2 + 1287*g1^10*g2^9 + 181758096*g1^10*g2^6 - 541567892736*g1^10*g2^3 - 557690635247616*g1^10 + 99*g1^9*g2^10 - 41270112*g1^9*g2^7 + 1731241624320*g1^9*g2^4 + 2788453176238080*g1^9*g2 - 81*g1^8*g2^11 - 848016*g1^8*g2^8 - 3036331464192*g1^8*g2^5 - 14221111198814208*g1^8*g2^2 + 9*g1^7*g2^12 + 2261376*g1^7*g2^9 + 2929793518080*g1^7*g2^6 + 40153725737828352*g1^7*g2^3 - 282672*g1^6*g2^10 - 1500409407744*g1^6*g2^7 - 55211372889513984*g1^6*g2^4 - 8757973735928561664*g1^6*g2 + 346248324864*g1^5*g2^8 + 36807581926342656*g1^5*g2^5 + 26273921207785684992*g1^5*g2^2 - 17756324352*g1^4*g2^9 - 10317276752080896*g1^4*g2^6 - 43789868679642808320*g1^4*g2^3 - 275070439098044264742912*g1^4 + 557690635247616*g1^3*g2^7 + 43789868679642808320*g1^3*g2^4 + 550140878196088529485824*g1^3*g2 - 26273921207785684992*g1^2*g2^5 - 825211317294132794228736*g1^2*g2^2 + 8757973735928561664*g1*g2^6 + 550140878196088529485824*g1*g2^3 - 275070439098044264742912*g2^4) * hC
  have hxx : x' = x := by
    rw [hx', div_eq_iff hG0]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (9 : ℚ) ≠ 0) (pow_ne_zero 2 hN0))
    linear_combination hF - Gx3 (g1 ^ 2 - g1 * g2) * hx9
  rcases (Affine.Point.X_eq_iff (h₁ := h') (h₂ := h)).mp hxx with h4 | h4
  · exact ⟨_, by rw [← h4, ← h3]⟩
  · exact ⟨-Affine.Point.some _ _ hQ, by rw [neg_nsmul, h3, h4, neg_neg]⟩

/-! ## From the trivial class to the rational core -/

section Eisenstein

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

include hζ in
/-- **Exactness for the class `η²·3926²`.** A point `P = (tv/w², ·)` of `E₃` attached to a
point of `H : t³ − v³ = 31408w³` whose descent element satisfies
`(t − ηv)·δ³ = (t − v)·η²·3926²·γ³`, `δ ≠ 0`, lies in `3E₃(ℚ)`. -/
theorem exact_class0 {x y : ℚ} (h : E3.Nonsingular x y) {t v w : ℤ}
    (hH : t ^ 3 - v ^ 3 = 31408 * w ^ 3) (htv : t ≠ v) (hx : x = (t * v : ℚ) / w ^ 2)
    {γ δ : 𝓞 K} (hδ : δ ≠ 0)
    (he : ((t : 𝓞 K) - v * η) * δ ^ 3 = ((t - v : ℤ) : 𝓞 K) * (η ^ 2 * 15413476) * γ ^ 3) :
    ∃ Q : E3.Point, Affine.Point.some x y h = (3 : ℕ) • Q := by
  have hrel := RectangleQuotientRankFactorization.eta_rel hζ
  obtain ⟨dp, hdp⟩ := RectangleQuotientRankFactorization.ev_surj hζ δ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = znorm dp := ⟨_, rfl⟩
  have hnδ : δ * ev ((η : 𝓞 K) ^ 2) dp = (n : 𝓞 K) := by
    rw [← hdp, ev_norm hrel, hn]
  have hn0 : n ≠ 0 := by
    intro h0
    apply hδ
    have hdp0 : dp = (0, 0) := znorm_eq_zero (x := dp) (by rw [← hn, h0])
    rw [← hdp, hdp0]
    simp [ev]
  obtain ⟨Gp, hGp⟩ := RectangleQuotientRankFactorization.ev_surj hζ
    (-7852 * ((η : 𝓞 K) - 1) * γ * ev ((η : 𝓞 K) ^ 2) dp)
  have key : 282672 * ((t : 𝓞 K) - v * η) * (n : 𝓞 K) ^ 3 =
      -((η : 𝓞 K) - 1) * ((t - v : ℤ) : 𝓞 K) * ev (η : 𝓞 K) Gp ^ 3 := by
    rw [hGp, ← hnδ]
    linear_combination 282672 * ev ((η : 𝓞 K) ^ 2) dp ^ 3 * he -
      484106454208 * ((t - v : ℤ) : 𝓞 K) * γ ^ 3 * ev ((η : 𝓞 K) ^ 2) dp ^ 3 *
        ((η : 𝓞 K) ^ 2 - 5 * η + 1) * hrel
  have hpair : ((282672 * t * n ^ 3, -(282672 * v * n ^ 3)) : ℤ × ℤ) =
      ((t - v) * ((Gp.1 ^ 3 + Gp.2 ^ 3 - 3 * Gp.1 * Gp.2 ^ 2) +
          (3 * Gp.1 ^ 2 * Gp.2 - 3 * Gp.1 * Gp.2 ^ 2)),
        (t - v) * (2 * (3 * Gp.1 ^ 2 * Gp.2 - 3 * Gp.1 * Gp.2 ^ 2) -
          (Gp.1 ^ 3 + Gp.2 ^ 3 - 3 * Gp.1 * Gp.2 ^ 2))) := by
    apply RectangleQuotientRankFactorization.ev_inj hζ
    have key' := key
    simp only [ev] at key' ⊢
    push_cast at key' ⊢
    linear_combination key' + (-3 * ((t : 𝓞 K) - v) * Gp.2 * Gp.1 ^ 2 +
      (-3 * ((t : 𝓞 K) - v) * η + 6 * ((t : 𝓞 K) - v)) * Gp.2 ^ 2 * Gp.1 +
      (-((t : 𝓞 K) - v) * η ^ 2 + 2 * ((t : 𝓞 K) - v) * η - ((t : 𝓞 K) - v)) * Gp.2 ^ 3) * hrel
  obtain ⟨p1, p2⟩ := Prod.ext_iff.mp hpair
  simp only at p1 p2
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  have hA : (t : ℚ) - v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast htv)
  have p1q := congrArg (Int.cast : ℤ → ℚ) p1
  have p2q := congrArg (Int.cast : ℤ → ℚ) p2
  push_cast at p1q p2q
  refine exact_core (t := t) (v := v) (w := w) (g1 := Gp.1 / n) (g2 := Gp.2 / n)
    (by exact_mod_cast hH) hA ?_ ?_ h hx
  · simp only [aa, bb]
    field_simp
    linear_combination p1q
  · simp only [aa, bb]
    field_simp
    linear_combination p2q

end Eisenstein

end OMA.SemiMagicCubes.ExclusiveDiagonal3926Exact

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Exact.exact_core
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Exact.exact_class0
