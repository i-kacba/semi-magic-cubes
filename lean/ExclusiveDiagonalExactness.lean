import ExclusiveDiagonalSelmer

/-! # Exactness of the φ-descent for the trivial class of `E : y² = x³ + 784`

`ExclusiveDiagonalSelmer.kummer_class` puts every affine point `P` of `ker κ` on the cover
`H : t³ − v³ = 56w³` with `(t − ηv)·δ³ = (t − v)·c·γ³` and `c ∈ {η²·7², π₁, η·π₂}`. This file
proves, with no hypothesis, that the representative `c = η²·7²` gives `P ∈ 3E(ℚ)` in Mathlib's
group (`exact_class0`), and records the resulting trichotomy on `ker κ` (`kernel_cases`).

The preimage is explicit. Put `g = −14λγ/δ = g₁ + g₂η` with `λ = η − 1`. Then
`(t − ηv)/(t − v) = −λ g³/504` (`key`), whose two coordinates are `504t = (t − v)(a + b)` and
`−504v = (t − v)(2b − a)`, with `a = g₁³ + g₂³ − 3g₁g₂²` and `b = 3g₁²g₂ − 3g₁g₂²`. Their sum
gives `g₁g₂(g₁ − g₂) = 56`. Then:

* `Q = (g₁² − g₁g₂, g₁³ − g₁²g₂ − 28)` is a rational point of `E` (`exact_core`). It is not
  2- or 3-torsion, because `x³ = −784` and `x³ = −3136` have no rational root
  (`ExclusiveDiagonalTorsion.no_cube`).
* `triple_some` is Mathlib's chord-tangent tripling, `x(3Q)·ψ₃(x)² = φ₃(x)`.
* `9N(g)²·φ₃(x_Q) + (a + b)(2b − a)·ψ₃(x_Q)²` is a polynomial multiple of `g₁g₂(g₁ − g₂) − 56`.
  The cofactor was found with PARI and is checked by `linear_combination`. With
  `168w = (t − v)·N(g)` this gives `x(3Q) = tv/w² = x(P)`, so `P = ±3Q`.

For the `H`-point `(73, 17, 19)` of `3G` the construction returns `Q = (56, 420) = G − T`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalExactness

open WeierstrassCurve ExclusiveDiagonalMW ExclusiveDiagonalTorsion RectangleQuotientRankDual
  NumberField

/-- The 3-division polynomial `ψ₃ = 3x⁴ + 12·784·x`. -/
def psi3 (x : ℚ) : ℚ := 3 * x ^ 4 + 9408 * x

/-- `φ₃ = x ψ₃² − ψ₂ψ₄ = x⁹ − 96·784 x⁶ + 48·784² x³ + 64·784³`. -/
def phi3 (x : ℚ) : ℚ := x ^ 9 - 75264 * x ^ 6 + 29503488 * x ^ 3 + 30840979456

theorem three_nsmul (P : E.Point) : (3 : ℕ) • P = P + P + P := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]

/-- Tripling in coordinates, from Mathlib's chord-tangent formulas: `x(3P) ψ₃(x)² = φ₃(x)`. -/
theorem triple_some {x y : ℚ} (h : E.Nonsingular x y) (hy : y ≠ 0) (hψ : psi3 x ≠ 0) :
    ∃ (x' y' : ℚ) (h' : E.Nonsingular x' y'),
      (3 : ℕ) • Affine.Point.some x y h = Affine.Point.some x' y' h' ∧ x' * psi3 x ^ 2 = phi3 x := by
  have heq : y ^ 2 = x ^ 3 + 784 := eqn h
  have hf : x ^ 3 + 784 ≠ 0 := heq ▸ pow_ne_zero 2 hy
  have hneg : y ≠ E.negY x y := by
    rw [negY_E]; intro h'; apply hy; linarith
  have hℓ : E.slope x x y y = (3 * x ^ 2) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hneg, negY_E]
    simp only [curve_a₁, curve_a₂, curve_a₄, mul_zero, zero_mul, add_zero, sub_zero]
    congr 1; ring
  have hx₂ : E.addX x x (E.slope x x y y) = ((3 * x ^ 2) / (2 * y)) ^ 2 - 2 * x := by
    rw [hℓ]; simp only [Affine.addX, curve_a₁, curve_a₂]; ring
  have hy₂ : E.addY x x y (E.slope x x y y) =
      -((3 * x ^ 2) / (2 * y) * (E.addX x x (E.slope x x y y) - x) + y) := by
    rw [Affine.addY, negY_E, hℓ]; simp only [Affine.negAddY]
  have hd : E.addX x x (E.slope x x y y) - x = -psi3 x / (4 * (x ^ 3 + 784)) := by
    rw [hx₂, div_pow, show (2 * y) ^ 2 = 4 * y ^ 2 by ring, heq]
    field_simp
    simp only [psi3]
    ring
  have hdne : E.addX x x (E.slope x x y y) ≠ x := by
    intro h'
    have : -psi3 x / (4 * (x ^ 3 + 784)) = 0 := by rw [← hd, h', sub_self]
    rcases div_eq_zero_iff.mp this with h0 | h0
    · exact hψ (neg_eq_zero.mp h0)
    · exact hf (by linarith)
  rw [three_nsmul, Affine.Point.add_self_of_Y_ne hneg, Affine.Point.add_of_X_ne hdne]
  refine ⟨_, _, _, rfl, ?_⟩
  rw [Affine.slope_of_X_ne hdne]
  generalize E.addY x x y (E.slope x x y y) = y₂ at hy₂ ⊢
  generalize E.addX x x (E.slope x x y y) = x₂ at hd hy₂ ⊢
  simp only [Affine.addX, curve_a₁, curve_a₂, sub_zero]
  have hℓ' : (y₂ - y) / (x₂ - x) = -((3 * x ^ 2) / (2 * y)) + 8 * y * (x ^ 3 + 784) / psi3 x := by
    rw [hy₂, hd]
    field_simp
    ring
  have hx₂' : x₂ = x - psi3 x / (4 * (x ^ 3 + 784)) := by linear_combination hd
  have hsq : (-((3 * x ^ 2) / (2 * y)) + 8 * y * (x ^ 3 + 784) / psi3 x) ^ 2 =
      (3 * x ^ 2) ^ 2 / (4 * (x ^ 3 + 784)) - 8 * (3 * x ^ 2) * (x ^ 3 + 784) / psi3 x +
        64 * (x ^ 3 + 784) ^ 3 / psi3 x ^ 2 := by
    have e : (-((3 * x ^ 2) / (2 * y)) + 8 * y * (x ^ 3 + 784) / psi3 x) ^ 2 =
        (3 * x ^ 2) ^ 2 / (4 * y ^ 2) - 8 * (3 * x ^ 2) * (x ^ 3 + 784) / psi3 x +
          64 * y ^ 2 * (x ^ 3 + 784) ^ 2 / psi3 x ^ 2 := by
      field_simp
      ring
    rw [e, heq]
    ring
  rw [hℓ', hsq, hx₂']
  field_simp
  simp only [psi3, phi3]
  ring

/-! ## The rational core -/

/-- `a`, `b` with `(1 − η)(g₁ + g₂η)³ = (a + b) + (2b − a)η`, and the norm `N(g)`. -/
def aa (g1 g2 : ℚ) : ℚ := g1 ^ 3 + g2 ^ 3 - 3 * g1 * g2 ^ 2
def bb (g1 g2 : ℚ) : ℚ := 3 * g1 ^ 2 * g2 - 3 * g1 * g2 ^ 2
def NN (g1 g2 : ℚ) : ℚ := g1 ^ 2 - g1 * g2 + g2 ^ 2

/-- **Exactness, rational core.** If `504t = (t − v)(a + b)` and `−504v = (t − v)(2b − a)` for
some `g = g₁ + g₂η`, then the point `P = (tv/w², ·)` of `E` is three times a rational point. -/
theorem exact_core {t v w g1 g2 x y : ℚ} (hH : t ^ 3 - v ^ 3 = 56 * w ^ 3) (hA : t - v ≠ 0)
    (h1 : 504 * t = (t - v) * (aa g1 g2 + bb g1 g2))
    (h2 : -(504 * v) = (t - v) * (2 * bb g1 g2 - aa g1 g2))
    (h : E.Nonsingular x y) (hx : x = t * v / w ^ 2) :
    ∃ Q : E.Point, Affine.Point.some x y h = (3 : ℕ) • Q := by
  -- the constraint `g₁g₂(g₁ − g₂) = 56`
  have e0 : (t - v) * (504 - 3 * bb g1 g2) = 0 := by linear_combination h1 + h2
  have e1 := (mul_eq_zero.mp e0).resolve_left hA
  have hC : g1 * g2 * (g1 - g2) = 56 := by
    simp only [bb] at e1; linear_combination (-1 / 9 : ℚ) * e1
  have hN0 : NN g1 g2 ≠ 0 := by
    intro h0
    simp only [NN] at h0
    have hg2 : g2 = 0 := by nlinarith [sq_nonneg (2 * g1 - g2), sq_nonneg g2]
    rw [hg2] at hC; norm_num at hC
  -- `168 w = (t − v) N(g)`
  have hv : 504 * v = -((t - v) * (2 * bb g1 g2 - aa g1 g2)) := by linarith
  have eN : (504 : ℚ) ^ 2 * (t ^ 2 + t * v + v ^ 2) = 3 * (t - v) ^ 2 * NN g1 g2 ^ 3 := by
    rw [show (504 : ℚ) ^ 2 * (t ^ 2 + t * v + v ^ 2) =
      (504 * t) ^ 2 + (504 * t) * (504 * v) + (504 * v) ^ 2 by ring, h1, hv]
    simp only [aa, bb, NN]; ring
  have hw3 : w ^ 3 = ((t - v) * NN g1 g2 / 168) ^ 3 := by
    have e : 56 * w ^ 3 = (t - v) * (t ^ 2 + t * v + v ^ 2) := by linear_combination -hH
    linear_combination (1 / 56 : ℚ) * e + ((t - v) / (56 * 504 ^ 2)) * eN
  have hwN : w = (t - v) * NN g1 g2 / 168 := (Odd.pow_inj (by decide : Odd 3)).mp hw3
  have hw0 : w ≠ 0 := by
    rw [hwN]; exact div_ne_zero (mul_ne_zero hA hN0) (by norm_num)
  -- `x(P) = −(a + b)(2b − a)/(9N²)`
  have hprod : (504 * t) * (-(504 * v)) =
      ((t - v) * (aa g1 g2 + bb g1 g2)) * ((t - v) * (2 * bb g1 g2 - aa g1 g2)) := by
    linear_combination (-(504 * v)) * h1 + ((t - v) * (aa g1 g2 + bb g1 g2)) * h2
  have hxw : x * ((t - v) * NN g1 g2 / 168) ^ 2 = t * v := by
    rw [hx, ← hwN]; field_simp
  have k : (t - v) ^ 2 * (x * (9 * NN g1 g2 ^ 2)) =
      (t - v) ^ 2 * (-((aa g1 g2 + bb g1 g2) * (2 * bb g1 g2 - aa g1 g2))) := by
    linear_combination (504 ^ 2 : ℚ) * hxw - hprod
  have hx9 := mul_left_cancel₀ (pow_ne_zero 2 hA) k
  -- the preimage `Q`
  have hQe : (g1 ^ 3 - g1 ^ 2 * g2 - 28) ^ 2 = (g1 ^ 2 - g1 * g2) ^ 3 + 784 := by
    linear_combination (g1 ^ 2 * (g1 - g2)) * hC
  have hQ : E.Nonsingular (g1 ^ 2 - g1 * g2) (g1 ^ 3 - g1 ^ 2 * g2 - 28) := E_nonsing hQe
  have hyq : g1 ^ 3 - g1 ^ 2 * g2 - 28 ≠ 0 := by
    intro h0
    rw [h0] at hQe
    exact no_cube (x := g1 ^ 2 - g1 * g2) (Or.inl rfl) (by linear_combination -hQe)
  have hxq0 : g1 ^ 2 - g1 * g2 ≠ 0 := by
    intro h0
    have : (56 : ℚ) = 0 := by linear_combination -hC + g2 * h0
    norm_num at this
  have hψ : psi3 (g1 ^ 2 - g1 * g2) ≠ 0 := by
    intro h0
    simp only [psi3] at h0
    have h0' : (g1 ^ 2 - g1 * g2) * (3 * ((g1 ^ 2 - g1 * g2) ^ 3 + 3136)) = 0 := by
      linear_combination h0
    rcases mul_eq_zero.mp h0' with h0' | h0'
    · exact hxq0 h0'
    · exact no_cube (x := g1 ^ 2 - g1 * g2) (Or.inr rfl) (by linear_combination h0' / 3)
  obtain ⟨x', y', h', h3, hx'⟩ := triple_some hQ hyq hψ
  -- `x(3Q) = x(P)`
  have hF : 9 * NN g1 g2 ^ 2 * phi3 (g1 ^ 2 - g1 * g2) +
      (aa g1 g2 + bb g1 g2) * (2 * bb g1 g2 - aa g1 g2) * psi3 (g1 ^ 2 - g1 * g2) ^ 2 = 0 := by
    simp only [aa, bb, NN, phi3, psi3]
    linear_combination (234*g2*g1^18 - 2106*g2^2*g1^17 + (8406*g2^3 + 13104)*g1^16 + (-19512*g2^4 - 104832*g2)*g1^15 + (28971*g2^5 + 365904*g2^2)*g1^14 + (-28413*g2^6 - 726768*g2^3)*g1^13 + (18207*g2^7 + 895608*g2^4 - 56448*g2)*g1^12 + (-7101*g2^8 - 695520*g2^5 + 338688*g2^2)*g1^11 + (1287*g2^9 + 324072*g2^6 - 1721664*g2^3 - 3161088)*g1^10 + (99*g2^10 - 73584*g2^7 + 5503680*g2^4 + 15805440*g2)*g1^9 + (-81*g2^11 - 1512*g2^8 - 9652608*g2^5 - 80607744*g2^2)*g1^8 + (9*g2^12 + 4032*g2^9 + 9313920*g2^6 + 227598336*g2^3)*g1^7 + (-504*g2^10 - 4769856*g2^7 - 312947712*g2^4 - 88510464*g2)*g1^6 + (1100736*g2^8 + 208631808*g2^5 + 265531392*g2^2)*g1^5 + (-56448*g2^9 - 58480128*g2^6 - 442552320*g2^3 - 4956585984)*g1^4 + (3161088*g2^7 + 442552320*g2^4 + 9913171968*g2)*g1^3 + (-265531392*g2^5 - 14869757952*g2^2)*g1^2 + (88510464*g2^6 + 9913171968*g2^3)*g1 - 4956585984*g2^4) * hC
  have e2 : (9 * NN g1 g2 ^ 2 * psi3 (g1 ^ 2 - g1 * g2) ^ 2) * (x' - x) = 0 := by
    linear_combination (9 * NN g1 g2 ^ 2) * hx' - psi3 (g1 ^ 2 - g1 * g2) ^ 2 * hx9 + hF
  have hxx : x' = x := by
    have := (mul_eq_zero.mp e2).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hN0)) (pow_ne_zero 2 hψ))
    linear_combination this
  rcases (Affine.Point.X_eq_iff (h₁ := h') (h₂ := h)).mp hxx with h4 | h4
  · exact ⟨_, by rw [← h4, ← h3]⟩
  · exact ⟨-Affine.Point.some _ _ hQ, by rw [neg_nsmul, h3, h4, neg_neg]⟩

/-! ## From the Kummer class to the rational core -/

section Eisenstein

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

include hζ in
/-- **Exactness for the class `η²·7²`.** A point `P = (tv/w², ·)` of `E` attached to a point of
`H` whose descent element satisfies `(t − ηv)·δ³ = (t − v)·η²·49·γ³`, `δ ≠ 0`, lies in
`3E(ℚ)`. -/
theorem exact_class0 {x y : ℚ} (h : E.Nonsingular x y) {t v w : ℤ}
    (hH : t ^ 3 - v ^ 3 = 56 * w ^ 3) (htv : t ≠ v) (hx : x = (t * v : ℚ) / w ^ 2)
    {γ δ : 𝓞 K} (hδ : δ ≠ 0)
    (he : ((t : 𝓞 K) - v * η) * δ ^ 3 = ((t - v : ℤ) : 𝓞 K) * (η ^ 2 * 49) * γ ^ 3) :
    ∃ Q : E.Point, Affine.Point.some x y h = (3 : ℕ) • Q := by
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
    (-14 * ((η : 𝓞 K) - 1) * γ * ev ((η : 𝓞 K) ^ 2) dp)
  have key : 504 * ((t : 𝓞 K) - v * η) * (n : 𝓞 K) ^ 3 =
      -((η : 𝓞 K) - 1) * ((t - v : ℤ) : 𝓞 K) * ev (η : 𝓞 K) Gp ^ 3 := by
    rw [hGp, ← hnδ]
    linear_combination 504 * ev ((η : 𝓞 K) ^ 2) dp ^ 3 * he -
      2744 * ((t - v : ℤ) : 𝓞 K) * γ ^ 3 * ev ((η : 𝓞 K) ^ 2) dp ^ 3 *
        ((η : 𝓞 K) ^ 2 - 5 * η + 1) * hrel
  have hpair : ((504 * t * n ^ 3, -(504 * v * n ^ 3)) : ℤ × ℤ) =
      ((t - v) * ((Gp.1 ^ 3 + Gp.2 ^ 3 - 3 * Gp.1 * Gp.2 ^ 2) + (3 * Gp.1 ^ 2 * Gp.2 - 3 * Gp.1 * Gp.2 ^ 2)),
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

/-! ## The kernel of `κ` -/

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- **The trichotomy on `ker κ`.** Every rational point with trivial `y − 28` class is in
`3E(ℚ)`, or is affine and attached to a point of `H` whose `φ`-class is `π₁` or `η·π₂`. -/
theorem kernel_cases (P : E.Point) (hk : ExclusiveDiagonalKummer.kappa P = 0) :
    (∃ Q : E.Point, P = (3 : ℕ) • Q) ∨
      ∃ (x y : ℚ) (h : E.Nonsingular x y) (t v w : ℤ), P = Affine.Point.some x y h ∧
        Primitive t v w ∧ w ≠ 0 ∧ t ^ 3 - v ^ 3 = 56 * w ^ 3 ∧ t ≠ v ∧
        x = (t * v : ℚ) / w ^ 2 ∧ y = ((t : ℚ) ^ 3 + v ^ 3) / (2 * w ^ 3) ∧
        ∃ c γ δ : 𝓞 (CyclotomicField 3 ℚ),
          (c = ev (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger
              ExclusiveDiagonalPhi.pi1 ∨
            c = (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger *
              ev (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger
                ExclusiveDiagonalPhi.pi2) ∧
          δ ≠ 0 ∧
          ((t : 𝓞 (CyclotomicField 3 ℚ)) -
            v * (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger) * δ ^ 3 =
            ((t - v : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * c * γ ^ 3 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl ⟨0, (nsmul_zero 3).symm⟩
  obtain ⟨t, v, w, hp, hw, hH, htv, hx, hy, c, γ, δ, hc, hδ, he⟩ :=
    ExclusiveDiagonalSelmer.kummer_class h hk
  rcases hc with hc | hc
  · left
    subst hc
    exact exact_class0 (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) h hH htv hx hδ he
  · right
    exact ⟨x, y, h, t, v, w, rfl, hp, hw, hH, htv, hx, hy, c, γ, δ, hc, hδ, he⟩

end OMA.SemiMagicCubes.ExclusiveDiagonalExactness

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalExactness.triple_some
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalExactness.exact_core
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalExactness.exact_class0
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalExactness.kernel_cases
