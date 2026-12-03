import ExclusiveDiagonal1406Height
import RectangleQuotientRankFactorization

/-! # Exactness of the trivial dual class on `y² = x³ + 16·1406²`

The cover of `E₆ : y² = x³ + 5624²` is `H : t³ − v³ = 11248w³`, with
`φ̂(t : v : w) = (tv/w², (t³ + v³)/(2w³))`. This is the cover of `ExclusiveDiagonal3926DescentCover.lift_H` for `k = 1406`,
with `(a, b) = (t, v)`. The dual descent element is `(t − ηv)/(t − v)` in `ℚ(ζ₃)`, as for
`y² = x³ + 784` in `ExclusiveDiagonalExactness`.

This file proves, with no hypothesis, that the trivial class `η²·1406²` gives `P ∈ 3E₆(ℚ)`
(`exact_class0`).

* The preimage is explicit. Put `g = −2812·λγ/δ = g₁ + g₂η` with `λ = η − 1`. Then
  `(t − ηv)/(t − v) = −λ g³/101232`, where `101232 = 9·11248`.
* The two coordinates are `101232t = (t − v)(a + b)` and `−101232v = (t − v)(2b − a)`, with
  `a = g₁³ + g₂³ − 3g₁g₂²` and `b = 3g₁²g₂ − 3g₁g₂²`. Their sum gives
  `g₁g₂(g₁ − g₂) = 11248`.
* `exact_core`: `Q = (g₁² − g₁g₂, g₁³ − g₁²g₂ − 5624)` is a rational point of `E₆`, and
  `x(3Q) = x(P)`, so `P = ±3Q`.
  - The tripling is `ExclusiveDiagonal1406Height.triple_some3`: `x(3Q) = Fx6/Gx6` with
    `Gx6 = ψ₃²`.
  - The identity `9N(g)²·Fx6(x_Q) + (a + b)(2b − a)·Gx6(x_Q) ≡ 0 mod g₁g₂(g₁ − g₂) − 11248` has
    a cofactor computed by exact polynomial division. The same division at `c = 28` reproduces
    the published 784 cofactor of `ExclusiveDiagonalExactness.exact_core`. Here it is checked by
    `linear_combination`.
* The class `η²·1406²` is `−λ/101232` modulo cubes: `9 = λ⁴η` and `101232 = 2⁴·3²·19·37`.
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406Exact

open WeierstrassCurve ExclusiveDiagonal1406Curve ExclusiveDiagonal1406Height
  RectangleQuotientRankDual NumberField

/-- `a`, `b` with `(1 − η)(g₁ + g₂η)³ = (a + b) + (2b − a)η`, and the norm `N(g)`. -/
def aa (g1 g2 : ℚ) : ℚ := g1 ^ 3 + g2 ^ 3 - 3 * g1 * g2 ^ 2
def bb (g1 g2 : ℚ) : ℚ := 3 * g1 ^ 2 * g2 - 3 * g1 * g2 ^ 2
def NN (g1 g2 : ℚ) : ℚ := g1 ^ 2 - g1 * g2 + g2 ^ 2

/-- **Exactness, rational core.** If `101232t = (t − v)(a + b)` and `−101232v = (t − v)(2b − a)`
for some `g = g₁ + g₂η`, then the point `P = (tv/w², ·)` of `E₆` is three times a rational
point. -/
theorem exact_core {t v w g1 g2 x y : ℚ} (hH : t ^ 3 - v ^ 3 = 11248 * w ^ 3) (hA : t - v ≠ 0)
    (h1 : 101232 * t = (t - v) * (aa g1 g2 + bb g1 g2))
    (h2 : -(101232 * v) = (t - v) * (2 * bb g1 g2 - aa g1 g2))
    (h : E6.Nonsingular x y) (hx : x = t * v / w ^ 2) :
    ∃ Q : E6.Point, Affine.Point.some x y h = (3 : ℕ) • Q := by
  -- the constraint `g₁g₂(g₁ − g₂) = 11248`
  have e0 : (t - v) * (101232 - 3 * bb g1 g2) = 0 := by linear_combination h1 + h2
  have e1 := (mul_eq_zero.mp e0).resolve_left hA
  have hC : g1 * g2 * (g1 - g2) = 11248 := by
    simp only [bb] at e1; linear_combination (-1 / 9 : ℚ) * e1
  have hN0 : NN g1 g2 ≠ 0 := by
    intro h0
    simp only [NN] at h0
    have hg2 : g2 = 0 := by nlinarith [sq_nonneg (2 * g1 - g2), sq_nonneg g2]
    rw [hg2] at hC; norm_num at hC
  -- `33744 w = (t − v) N(g)`
  have hv : 101232 * v = -((t - v) * (2 * bb g1 g2 - aa g1 g2)) := by linarith
  have eN : (101232 : ℚ) ^ 2 * (t ^ 2 + t * v + v ^ 2) = 3 * (t - v) ^ 2 * NN g1 g2 ^ 3 := by
    rw [show (101232 : ℚ) ^ 2 * (t ^ 2 + t * v + v ^ 2) =
      (101232 * t) ^ 2 + (101232 * t) * (101232 * v) + (101232 * v) ^ 2 by ring, h1, hv]
    simp only [aa, bb, NN]; ring
  have hw3 : w ^ 3 = ((t - v) * NN g1 g2 / 33744) ^ 3 := by
    have e : 11248 * w ^ 3 = (t - v) * (t ^ 2 + t * v + v ^ 2) := by linear_combination -hH
    linear_combination (1 / 11248 : ℚ) * e + ((t - v) / (11248 * 101232 ^ 2)) * eN
  have hwN : w = (t - v) * NN g1 g2 / 33744 := (Odd.pow_inj (by decide : Odd 3)).mp hw3
  -- `x(P) = −(a + b)(2b − a)/(9N²)`
  have hprod : (101232 * t) * (-(101232 * v)) =
      ((t - v) * (aa g1 g2 + bb g1 g2)) * ((t - v) * (2 * bb g1 g2 - aa g1 g2)) := by
    linear_combination (-(101232 * v)) * h1 + ((t - v) * (aa g1 g2 + bb g1 g2)) * h2
  have hxw : x * ((t - v) * NN g1 g2 / 33744) ^ 2 = t * v := by
    have hw0 : w ≠ 0 := by
      rw [hwN]; exact div_ne_zero (mul_ne_zero hA hN0) (by norm_num)
    rw [hx, ← hwN]; field_simp
  have k : (t - v) ^ 2 * (x * (9 * NN g1 g2 ^ 2)) =
      (t - v) ^ 2 * (-((aa g1 g2 + bb g1 g2) * (2 * bb g1 g2 - aa g1 g2))) := by
    linear_combination (101232 ^ 2 : ℚ) * hxw - hprod
  have hx9 := mul_left_cancel₀ (pow_ne_zero 2 hA) k
  -- the preimage `Q`
  have hQe : (g1 ^ 3 - g1 ^ 2 * g2 - 5624) ^ 2 = (g1 ^ 2 - g1 * g2) ^ 3 + 31629376 := by
    linear_combination (g1 ^ 2 * (g1 - g2)) * hC
  have hQ : E6.Nonsingular (g1 ^ 2 - g1 * g2) (g1 ^ 3 - g1 ^ 2 * g2 - 5624) := E6_nonsing hQe
  have hxq0 : g1 ^ 2 - g1 * g2 ≠ 0 := by
    intro h0
    have : (11248 : ℚ) = 0 := by linear_combination -hC + g2 * h0
    norm_num at this
  obtain ⟨x', y', h', h3, hx'⟩ := triple_some3 hQ hxq0
  have hG0 : Gx6 (g1 ^ 2 - g1 * g2) ≠ 0 := by
    rw [Gx6]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hxq0))
      (pow_ne_zero _ (no_cube4 _))
  -- `x(3Q) = x(P)`
  have hF : 9 * NN g1 g2 ^ 2 * Fx6 (g1 ^ 2 - g1 * g2) +
      (aa g1 g2 + bb g1 g2) * (2 * bb g1 g2 - aa g1 g2) * Gx6 (g1 ^ 2 - g1 * g2) = 0 := by
    simp only [aa, bb, NN, Fx6, Gx6]
    linear_combination (234*g1^18*g2 - 2106*g1^17*g2^2 + 8406*g1^16*g2^3 + 2632032*g1^16 - 19512*g1^15*g2^4 - 21056256*g1^15*g2 + 28971*g1^14*g2^5 + 73494432*g1^14*g2^2 - 28413*g1^13*g2^6 - 145976544*g1^13*g2^3 + 18207*g1^12*g2^7 + 179889264*g1^12*g2^4 - 2277315072*g1^12*g2 - 7101*g1^11*g2^8 - 139700160*g1^11*g2^5 + 13663890432*g1^11*g2^2 + 1287*g1^10*g2^9 + 65092176*g1^10*g2^6 - 69458109696*g1^10*g2^3 - 25615239929856*g1^10 + 99*g1^9*g2^10 - 14779872*g1^9*g2^7 + 222038219520*g1^9*g2^4 + 128076199649280*g1^9*g2 - 81*g1^8*g2^11 - 303696*g1^8*g2^8 - 389420877312*g1^8*g2^5 - 653188618211328*g1^8*g2^2 + 9*g1^7*g2^12 + 809856*g1^7*g2^9 + 375756986880*g1^7*g2^6 + 1844297274949632*g1^7*g2^3 - 101232*g1^6*g2^10 - 192433123584*g1^6*g2^7 - 2535908753055744*g1^6*g2^4 - 144060109365510144*g1^6*g2 + 44407643904*g1^5*g2^8 + 1690605835370496*g1^5*g2^5 + 432180328096530432*g1^5*g2^2 - 2277315072*g1^4*g2^9 - 473881938702336*g1^4*g2^6 - 720300546827550720*g1^4*g2^3 - 1620388110143258099712*g1^4 + 25615239929856*g1^3*g2^7 + 720300546827550720*g1^3*g2^4 + 3240776220286516199424*g1^3*g2 - 432180328096530432*g1^2*g2^5 - 4861164330429774299136*g1^2*g2^2 + 144060109365510144*g1*g2^6 + 3240776220286516199424*g1*g2^3 - 1620388110143258099712*g2^4) * hC
  have hxx : x' = x := by
    rw [hx', div_eq_iff hG0]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (9 : ℚ) ≠ 0) (pow_ne_zero 2 hN0))
    linear_combination hF - Gx6 (g1 ^ 2 - g1 * g2) * hx9
  rcases (Affine.Point.X_eq_iff (h₁ := h') (h₂ := h)).mp hxx with h4 | h4
  · exact ⟨_, by rw [← h4, ← h3]⟩
  · exact ⟨-Affine.Point.some _ _ hQ, by rw [neg_nsmul, h3, h4, neg_neg]⟩

/-! ## From the trivial class to the rational core -/

section Eisenstein

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

include hζ in
/-- **Exactness for the class `η²·1406²`.** A point `P = (tv/w², ·)` of `E₆` attached to a
point of `H : t³ − v³ = 11248w³` whose descent element satisfies
`(t − ηv)·δ³ = (t − v)·η²·1406²·γ³`, `δ ≠ 0`, lies in `3E₆(ℚ)`. -/
theorem exact_class0 {x y : ℚ} (h : E6.Nonsingular x y) {t v w : ℤ}
    (hH : t ^ 3 - v ^ 3 = 11248 * w ^ 3) (htv : t ≠ v) (hx : x = (t * v : ℚ) / w ^ 2)
    {γ δ : 𝓞 K} (hδ : δ ≠ 0)
    (he : ((t : 𝓞 K) - v * η) * δ ^ 3 = ((t - v : ℤ) : 𝓞 K) * (η ^ 2 * 1976836) * γ ^ 3) :
    ∃ Q : E6.Point, Affine.Point.some x y h = (3 : ℕ) • Q := by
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
    (-2812 * ((η : 𝓞 K) - 1) * γ * ev ((η : 𝓞 K) ^ 2) dp)
  have key : 101232 * ((t : 𝓞 K) - v * η) * (n : 𝓞 K) ^ 3 =
      -((η : 𝓞 K) - 1) * ((t - v : ℤ) : 𝓞 K) * ev (η : 𝓞 K) Gp ^ 3 := by
    rw [hGp, ← hnδ]
    linear_combination 101232 * ev ((η : 𝓞 K) ^ 2) dp ^ 3 * he -
      22235451328 * ((t - v : ℤ) : 𝓞 K) * γ ^ 3 * ev ((η : 𝓞 K) ^ 2) dp ^ 3 *
        ((η : 𝓞 K) ^ 2 - 5 * η + 1) * hrel
  have hpair : ((101232 * t * n ^ 3, -(101232 * v * n ^ 3)) : ℤ × ℤ) =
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

end OMA.SemiMagicCubes.ExclusiveDiagonal1406Exact

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Exact.exact_core
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Exact.exact_class0
