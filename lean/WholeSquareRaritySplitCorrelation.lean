import WholeSquareRarityLocalLayers
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! The finite support expansion and the first-order split-prime coefficient.
The Weil estimate used on three distinct shifts is external to this file. -/
namespace OMA.SemiMagicCubes.WholeSquareRaritySplitCorrelation

open Finset WholeSquareRarityLocal
open scoped BigOperators

def row (S : Finset Cell) (i : Fin 3) : Finset (Fin 3) :=
  univ.filter fun j => (i,j) ∈ S

def col (S : Finset Cell) (j : Fin 3) : Finset (Fin 3) :=
  univ.filter fun i => (i,j) ∈ S

def activeRows (S : Finset Cell) : ℕ :=
  (univ.filter fun i : Fin 3 => (row S i).Nonempty).card

def activeCols (S : Finset Cell) : ℕ :=
  (univ.filter fun j : Fin 3 => (col S j).Nonempty).card

def noLeaves (S : Finset Cell) : Prop :=
  (∀ i : Fin 3, (row S i).card ≠ 1) ∧ (∀ j : Fin 3, (col S j).card ≠ 1)

instance (S : Finset Cell) : Decidable (noLeaves S) :=
  inferInstanceAs (Decidable ((∀ i : Fin 3, (row S i).card ≠ 1) ∧
    (∀ j : Fin 3, (col S j).card ≠ 1)))

def admissible : Finset (Finset Cell) := (univ : Finset Cell).powerset.filter noLeaves

def shapeCount (a b : ℕ) : ℕ :=
  (admissible.filter fun S => activeRows S = a ∧ activeCols S = b).card

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- Count the supports without leaves by their active rows and columns. -/
theorem support_census :
    admissible.card = 50 ∧ shapeCount 0 0 = 1 ∧ shapeCount 2 2 = 9 ∧
      shapeCount 2 3 = 3 ∧ shapeCount 3 2 = 3 ∧ shapeCount 3 3 = 34 := by
  decide +kernel

/-- The characteristic-independent expansion over the nine-cell linear-form arrangement. -/
theorem pointwise_expansion {F R : Type*} [Sub F] [CommSemiring R]
    (f : F → R) (u v : Fin 3 → F) :
    (∏ ij : Cell, (1 + f (u ij.1 - v ij.2))) =
      ∑ S ∈ (univ : Finset Cell).powerset, ∏ ij ∈ S, f (u ij.1 - v ij.2) :=
  Finset.prod_one_add _

/-- Fubini over the independent row labels. -/
theorem row_fubini {F R : Type*} [Fintype F] [Sub F] [CommSemiring R]
    (f : F → R) (S : Finset Cell) (v : Fin 3 → F) :
    (∑ u : Fin 3 → F, ∏ i : Fin 3, ∏ j ∈ row S i, f (u i - v j)) =
      ∏ i : Fin 3, ∑ x : F, ∏ j ∈ row S i, f (x - v j) := by
  classical
  simpa only [Fintype.piFinset_univ] using
    (Finset.sum_prod_piFinset (univ : Finset F)
      (fun i : Fin 3 => fun x => ∏ j ∈ row S i, f (x - v j)))

/-- A row of degree one makes the conditional support moment zero. -/
theorem row_leaf {F R : Type*} [Fintype F] [AddCommGroup F] [CommSemiring R]
    (f : F → R) (hf : ∑ x : F, f x = 0)
    (S : Finset Cell) (v : Fin 3 → F) (i j : Fin 3) (leaf : row S i = {j}) :
    (∑ u : Fin 3 → F, ∏ i' : Fin 3, ∏ j' ∈ row S i', f (u i' - v j')) = 0 := by
  rw [row_fubini]
  apply Finset.prod_eq_zero (mem_univ i)
  rw [leaf]
  simp only [Finset.prod_singleton]
  exact ((Fintype.sum_equiv (Equiv.subRight (v j))
    (fun x => f (x - v j)) f (by intro x; rfl))).trans hf

theorem jacobi_shift {F R : Type*} [Field F] [Fintype F] [CommRing R]
    (χ ψ : MulChar F R) (d : F) (hd : d ≠ 0) :
    (∑ x : F, χ x * ψ (x + d)) = χ (-d) * ψ d * jacobiSum χ ψ := by
  let e := Equiv.mulLeft₀ (-d) (neg_ne_zero.mpr hd)
  have he (x : F) : e x = (-d)*x := rfl
  calc
    _ = ∑ t : F, χ (e t) * ψ (e t + d) :=
      (Fintype.sum_equiv e (fun t => χ (e t) * ψ (e t + d)) _ (by intro; rfl)).symm
    _ = _ := by
      rw [jacobiSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [he, show (-d)*t+d = d*(1-t) by ring, map_mul, map_mul]
      ring

/-- Opposite and inverse Jacobi pairs controlling the two-row moment. -/
theorem jacobi_controls {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (hχ : χ ≠ 1) (hχ₂ : χ*χ ≠ 1) (char : ringChar ℂ ≠ ringChar F)
    (neg : χ (-1) = 1) :
    jacobiSum χ χ⁻¹ = -1 ∧ jacobiSum χ χ * jacobiSum χ⁻¹ χ⁻¹ = Fintype.card F :=
  ⟨by rw [jacobiSum_nontrivial_inv hχ, neg], jacobiSum_mul_jacobiSum_inv char hχ hχ hχ₂⟩

private def phase₀ (a b : ℂ) := a + b
private def phase₁ (z a b : ℂ) := a*z + b*z^2
private def phase₂ (z a b : ℂ) := a*z^2 + b*z

/-- The three equally sized character cosets eliminate linear and unmatched quadratic terms. -/
theorem phase_moments (z a b : ℂ) (hz : 1 + z + z^2 = 0) (hz3 : z^3 = 1) :
    phase₀ a b + phase₁ z a b + phase₂ z a b = 0 ∧
    phase₀ a b ^ 2 + phase₁ z a b ^ 2 + phase₂ z a b ^ 2 = 6*a*b ∧
    phase₀ a b ^ 3 + phase₁ z a b ^ 3 + phase₂ z a b ^ 3 = 3*(a^3+b^3) := by
  have hz4 : z^4 = z := by rw [show (4:ℕ) = 3 + 1 by decide, pow_add, hz3, pow_one, one_mul]
  have hz5 : z^5 = z^2 := by rw [show (5:ℕ) = 3 + 2 by decide, pow_add, hz3, one_mul]
  have hz6 : z^6 = 1 := by rw [show (6:ℕ) = 3 + 3 by decide, pow_add, hz3, one_mul]
  constructor
  · rw [show phase₀ a b + phase₁ z a b + phase₂ z a b = (a+b)*(1+z+z^2) by
      unfold phase₀ phase₁ phase₂; ring, hz, mul_zero]
  constructor
  · calc
      _ = (a^2+b^2)*(1+z^2+z^4)+a*b*(2+4*z^3) := by unfold phase₀ phase₁ phase₂; ring
      _ = _ := by rw [hz4, hz3, show 1+z^2+z = 0 by linear_combination hz]; ring
  · calc
      _ = (a^3+b^3)*(1+z^3+z^6) + 3*(a^2*b+a*b^2)*(1+z^4+z^5) := by
        unfold phase₀ phase₁ phase₂
        ring
      _ = _ := by rw [hz3, hz6, hz4, hz5, hz]; ring

/-- The nonzero-coset average of the triangle term is the first Jacobi trace. -/
theorem triangle_phase (z a b : ℂ) (hz : 1 + z + z^2 = 0) (hz3 : z^3 = 1) :
    (2*(phase₀ a b-2)+(z+z^2)*((phase₁ z a b-2)+(phase₂ z a b-2)))/3 = a+b := by
  have h := (phase_moments z a b hz hz3).1
  have hz' : z+z^2 = -1 := by linear_combination hz
  rw [hz']
  unfold phase₀ at *
  apply (div_eq_iff (by norm_num : (3:ℂ) ≠ 0)).2
  linear_combination -h

/-- Exact K₂,₂ and K₂,₃ contributions after averaging the nonzero differences.
The zero-difference contribution is included with mass 1/p. -/
theorem pair_contributions (p z a b : ℂ) (hp : p ≠ 0)
    (hz : 1 + z + z^2 = 0) (hz3 : z^3 = 1) (norm : a*b = p) :
    let moment (k : ℕ) :=
      (2*(1-1/p))^k/p +
        (1-1/p) * (((phase₀ a b-2)/p)^k + ((phase₁ z a b-2)/p)^k +
          ((phase₂ z a b-2)/p)^k)/3
    moment 2 = 6/p - 6/p^2 ∧
      moment 3 = (2*(1-1/p))^3/p + (1-1/p)*(a^3+b^3-12*p-8)/p^3 := by
  let x := phase₀ a b
  let y := phase₁ z a b
  let w := phase₂ z a b
  obtain ⟨h₁, h₂, h₃⟩ := phase_moments z a b hz hz3
  change x+y+w = 0 at h₁
  change x^2+y^2+w^2 = 6*a*b at h₂
  change x^3+y^3+w^3 = 3*(a^3+b^3) at h₃
  have h₂' : x^2+y^2+w^2 = 6*p := by rw [h₂, mul_assoc, norm]
  have q₂ : (x-2)^2+(y-2)^2+(w-2)^2 = 6*p+12 := by linear_combination h₂' - 4*h₁
  have q₃ : (x-2)^3+(y-2)^3+(w-2)^3 = 3*(a^3+b^3-12*p-8) := by
    linear_combination h₃ - 6*h₂' + 12*h₁
  constructor
  · change (2*(1-1/p))^2/p+(1-1/p)*(((x-2)/p)^2+((y-2)/p)^2+((w-2)/p)^2)/3 = _
    field_simp [hp]
    linear_combination (p-1)*q₂
  · change (2*(1-1/p))^3/p+(1-1/p)*(((x-2)/p)^3+((y-2)/p)^3+((w-2)/p)^3)/3 = _
    field_simp [hp]
    linear_combination (p-1)*q₃

/-- The collapsed row at a two-column collision reduces to the pair correlation.
Inputs are finite sums over a common set and the centred first moment is zero. -/
theorem collapsed_row {I : Type*} (S : Finset I) (f g z : I → ℝ)
    (centred : ∑ i ∈ S, g i = 0)
    (two_values : ∀ i ∈ S, f i ^ 2 = 2 - 2*z i + f i) :
    (∑ i ∈ S, f i ^ 2*g i) = (∑ i ∈ S, f i*g i) - 2*(∑ i ∈ S, z i*g i) := by
  calc
    _ = ∑ i ∈ S, ((2*g i-2*(z i*g i)) + f i*g i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [two_values i hi]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, centred]; ring

theorem leading_coefficients :
    (9*6 + (3+3)*8 - 4 : ℤ) = 98 ∧ (6-1 : ℤ) = 5 ∧ (98-4*5 : ℤ) = 78 := by norm_num

/-- Cancels the constant and first-order terms in the projected correlation quotient. -/
theorem ratio_cancellation (t : ℝ) :
    (1+98*t) - (1+78*t)*(1+5*t)^4 =
      -t^2*(1710+12200*t+39625*t^2+48750*t^3) := by ring

/-- A summable error in the positive renormalized factors gives a positive finite product. -/
theorem positive_product {I : Type*} (f : I → ℝ) (pos : ∀ i, 0 < f i)
    (error : Summable (fun i => f i - 1)) :
    ∃ c : ℝ, 0 < c ∧ HasProd f c := by
  have h := Real.summable_log_one_add_of_summable error
  have hl : Summable (fun i => Real.log (f i)) :=
    h.congr fun i => by congr 1; ring
  exact ⟨_, Real.exp_pos _, Real.hasProd_of_hasSum_log pos hl.hasSum⟩

/-- First-order divergence comparison before mixing any data from different primes. -/
theorem log_ratio_lower (R t : ℝ) (hR : 0 < R) (ht : t < 1) :
    Real.log (R*(1-t)^78) + 78*t ≤ Real.log R := by
  have hp : 0 < 1-t := by linarith
  rw [Real.log_mul (ne_of_gt hR) (pow_ne_zero _ (ne_of_gt hp)), Real.log_pow]
  have h := Real.log_le_sub_one_of_pos hp
  norm_num at *
  linarith

#print axioms support_census
#print axioms pointwise_expansion
#print axioms row_fubini
#print axioms row_leaf
#print axioms jacobi_shift
#print axioms jacobi_controls
#print axioms phase_moments
#print axioms triangle_phase
#print axioms pair_contributions
#print axioms collapsed_row
#print axioms leading_coefficients
#print axioms ratio_cancellation
#print axioms positive_product
#print axioms log_ratio_lower
end OMA.SemiMagicCubes.WholeSquareRaritySplitCorrelation
