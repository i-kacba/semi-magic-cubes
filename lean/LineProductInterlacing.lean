import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-! Interlacing of the two parities of line products.

Two positive real triples with equal sums and equal products have monic cubics that
differ by `c * T`. For `c > 0` the sorted roots interlace as `R K K R R K`. This is the
abstract order classification. The physical identification of `c` with the six-gap
product is in `WholeSquareScoreFermatDefects` and `WholeSquareLineProductGaps`. -/
namespace OMA.SemiMagicCubes.LineProductInterlacing

/-- With equal `T²` and constant coefficients, the two monic cubics differ by `c * T`. -/
theorem cubic_difference (R1 R2 R3 K1 K2 K3 T : ℝ)
    (hsum : R1 + R2 + R3 = K1 + K2 + K3) (hprod : R1 * R2 * R3 = K1 * K2 * K3) :
    (T - R1) * (T - R2) * (T - R3) - (T - K1) * (T - K2) * (T - K3)
      = ((R1 * R2 + R1 * R3 + R2 * R3) - (K1 * K2 + K1 * K3 + K2 * K3)) * T := by
  linear_combination (-(T ^ 2)) * hsum - hprod

/-- Sign pattern forced by the value of one cubic at the least root and of the other
    at the greatest root. The middle inequality then follows from the equal sums. -/
theorem interlace_core (R1 R2 R3 K1 K2 K3 c : ℝ)
    (hR12 : R1 ≤ R2) (hR23 : R2 ≤ R3)
    (hK1 : 0 < K1) (hK12 : K1 ≤ K2) (hK23 : K2 ≤ K3)
    (hsum : R1 + R2 + R3 = K1 + K2 + K3) (hc : 0 < c)
    (atK1 : (K1 - R1) * (K1 - R2) * (K1 - R3) = c * K1)
    (atR3 : (R3 - K1) * (R3 - K2) * (R3 - K3) = -(c * R3)) :
    R1 < K1 ∧ K2 < R2 ∧ R3 < K3 := by
  have hA : R1 < K1 := by
    by_contra h
    rw [not_lt] at h
    have h1 : 0 ≤ R1 - K1 := by linarith
    have h2 : 0 ≤ R2 - K1 := by linarith
    have h3 : 0 ≤ R3 - K1 := by linarith
    have hp : 0 ≤ (R1 - K1) * (R2 - K1) * (R3 - K1) := mul_nonneg (mul_nonneg h1 h2) h3
    have hq : 0 < c * K1 := mul_pos hc hK1
    nlinarith [hp, hq, atK1]
  have hB : R3 < K3 := by
    by_contra h
    rw [not_lt] at h
    have h1 : 0 ≤ R3 - K1 := by linarith
    have h2 : 0 ≤ R3 - K2 := by linarith
    have h3 : 0 ≤ R3 - K3 := by linarith
    have hp : 0 ≤ (R3 - K1) * (R3 - K2) * (R3 - K3) := mul_nonneg (mul_nonneg h1 h2) h3
    have hR3 : 0 < R3 := by linarith
    have hq : 0 < c * R3 := mul_pos hc hR3
    linarith [hp, hq, atR3]
  have hC : K2 < R2 := by
    by_contra h
    rw [not_lt] at h
    linarith
  exact ⟨hA, hC, hB⟩

/-- Two sorted triples with equal sums and products, `K` positive, and the larger second
    symmetric function on `R`, interlace as `R1 < K1 ≤ K2 < R2 ≤ R3 < K3`. -/
theorem interlace (R1 R2 R3 K1 K2 K3 : ℝ)
    (hR12 : R1 ≤ R2) (hR23 : R2 ≤ R3)
    (hK1 : 0 < K1) (hK12 : K1 ≤ K2) (hK23 : K2 ≤ K3)
    (hsum : R1 + R2 + R3 = K1 + K2 + K3) (hprod : R1 * R2 * R3 = K1 * K2 * K3)
    (hc : K1 * K2 + K1 * K3 + K2 * K3 < R1 * R2 + R1 * R3 + R2 * R3) :
    R1 < K1 ∧ K2 < R2 ∧ R3 < K3 := by
  refine interlace_core R1 R2 R3 K1 K2 K3
    ((R1 * R2 + R1 * R3 + R2 * R3) - (K1 * K2 + K1 * K3 + K2 * K3))
    hR12 hR23 hK1 hK12 hK23 hsum (by linarith) ?_ ?_
  · linear_combination (-(K1 ^ 2)) * hsum - hprod
  · linear_combination (R3 ^ 2) * hsum + hprod

/-- Equal second symmetric functions force the same multiset: every root of one
    cubic is a root of the other. -/
theorem same_roots_of_tie (R1 R2 R3 K1 K2 K3 T : ℝ)
    (hsum : R1 + R2 + R3 = K1 + K2 + K3) (hprod : R1 * R2 * R3 = K1 * K2 * K3)
    (htie : R1 * R2 + R1 * R3 + R2 * R3 = K1 * K2 + K1 * K3 + K2 * K3) :
    (T - R1) * (T - R2) * (T - R3) = (T - K1) * (T - K2) * (T - K3) := by
  linear_combination (-(T ^ 2)) * hsum + T * htie - hprod

/-- Order classification. Two sorted positive triples with equal sums and equal products
    have the same cubic, or interlace as `R K K R R K`, or as `K R R K K R`.
    Ties inside one triple are allowed. -/
theorem order_classification (R1 R2 R3 K1 K2 K3 : ℝ)
    (hR1 : 0 < R1) (hR12 : R1 ≤ R2) (hR23 : R2 ≤ R3)
    (hK1 : 0 < K1) (hK12 : K1 ≤ K2) (hK23 : K2 ≤ K3)
    (hsum : R1 + R2 + R3 = K1 + K2 + K3) (hprod : R1 * R2 * R3 = K1 * K2 * K3) :
    (∀ T : ℝ, (T - R1) * (T - R2) * (T - R3) = (T - K1) * (T - K2) * (T - K3))
      ∨ (R1 < K1 ∧ K2 < R2 ∧ R3 < K3) ∨ (K1 < R1 ∧ R2 < K2 ∧ K3 < R3) := by
  rcases lt_trichotomy (K1 * K2 + K1 * K3 + K2 * K3) (R1 * R2 + R1 * R3 + R2 * R3)
    with h | h | h
  · exact Or.inr (Or.inl
      (interlace R1 R2 R3 K1 K2 K3 hR12 hR23 hK1 hK12 hK23 hsum hprod h))
  · exact Or.inl (fun T => same_roots_of_tie R1 R2 R3 K1 K2 K3 T hsum hprod h.symm)
  · exact Or.inr (Or.inr
      (interlace K1 K2 K3 R1 R2 R3 hK12 hK23 hR1 hR12 hR23 hsum.symm hprod.symm h))

end OMA.SemiMagicCubes.LineProductInterlacing

#print axioms OMA.SemiMagicCubes.LineProductInterlacing.cubic_difference
#print axioms OMA.SemiMagicCubes.LineProductInterlacing.interlace_core
#print axioms OMA.SemiMagicCubes.LineProductInterlacing.interlace
#print axioms OMA.SemiMagicCubes.LineProductInterlacing.same_roots_of_tie
#print axioms OMA.SemiMagicCubes.LineProductInterlacing.order_classification
