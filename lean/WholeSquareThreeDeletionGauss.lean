import Mathlib

/-! Weighted elliptic readouts and the numerical tests for three deletion projections. -/
namespace OMA.SemiMagicCubes.WholeSquareThreeDeletionGauss

theorem elliptic_readout {K : Type*} [Field K] {l k t p : K}
    (hk : k^3 = l*(l-1)) (hp : p^3 = t*(t+1)*(t+l)) (hd : t+l ≠ 0) :
    let u := (l-1)*t/(t+l)
    let v := k*p/(t+l)
    u+1 = l*(t+1)/(t+l) ∧
      l-1-u = l*(l-1)/(t+l) ∧ v^3 = u*(u+1) := by
  dsimp only
  have hplus : (l-1)*t/(t+l)+1 = l*(t+1)/(t+l) := by
    field_simp [hd]
    ring
  refine ⟨hplus, ?_, ?_⟩
  · field_simp [hd]
    ring
  · rw [hplus, div_pow, mul_pow, hk, hp]
    field_simp [hd]

theorem row_value_ratios {K : Type*} [Field K] {l t : K}
    (hl : l ≠ 0) (hl1 : l-1 ≠ 0) (hd : t+l ≠ 0) :
    let u := (l-1)*t/(t+l)
    t/(t+l) = u/(l-1) ∧ (t+1)/(t+l) = (u+1)/l := by
  dsimp only
  constructor <;> field_simp [hl, hl1, hd]
  ring

/-- This factor converts the homogeneous residue form in a retained pair
from the pivot-root chart to the common-gap chart. -/
theorem deletion_volume_factor {K : Type*} [Field K] {t p q : K}
    (ht : t ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    (1/t^4)/(p^2*q^2/t^4) = 1/(p^2*q^2) := by
  field_simp [ht, hp, hq]

/-- The derivative of the Möbius readout, divided by the square of its
weighted elliptic coordinate, gives the common cubic scalar. -/
theorem elliptic_differential_factor {K : Type*} [Field K] {k l t p : K}
    (hk : k^3 = l*(l-1)) (hk0 : k ≠ 0) (hp : p ≠ 0) (hd : t+l ≠ 0) :
    (l*(l-1)/(t+l)^2)/(k*p/(t+l))^2 = k/p^2 := by
  rw [← hk]
  field_simp [hk0, hp, hd]

theorem volume_phase {K : Type*} [Field K] {z a : K} (h : z^3 = 1) :
    z*z*z*a = a := by
  calc
    z*z*z*a = z^3*a := by ring
    _ = a := by rw [h, one_mul]

theorem regular_top_form_descends {r n : ℤ} (hr : 0 < r)
    (h : 0 ≤ r*n+r-1) : 0 ≤ n := by
  by_contra hn
  have hn' : n+1 ≤ 0 := by omega
  have hmul := mul_nonpos_of_nonneg_of_nonpos hr.le hn'
  rw [mul_add, mul_one] at hmul
  omega

def torsionOrders (i : Fin 3) : ZMod 3 × ZMod 3 :=
  (![ (1,0), (0,1), (2,2)] : Fin 3 → ZMod 3 × ZMod 3) i

theorem torsion_orders_detect (i j : Fin 3) (h : i ≠ j) :
    (torsionOrders i).1 - (torsionOrders j).1 ≠ 0 ∨
      (torsionOrders i).2 - (torsionOrders j).2 ≠ 0 := by
  revert i j
  decide

/-- The three marked graphs use phases `1,1,z`. Their tangent directions
are independent on the translate with missing row `3Q+T-P₀-P₁`. -/
theorem marked_graph_differentials {K : Type*} [Field K] {z q p₀ p₁ : K}
    (hz : z ≠ 1) (h₀ : p₀-q = 0) (h₁ : p₁-q = 0)
    (h₂ : (3-z)*q-p₀-p₁ = 0) : q = 0 ∧ p₀ = 0 ∧ p₁ = 0 := by
  have hp₀ : p₀ = q := sub_eq_zero.mp h₀
  have hp₁ : p₁ = q := sub_eq_zero.mp h₁
  have hh : (1-z)*q = 0 := by linear_combination h₂ + h₀ + h₁
  have hq : q = 0 := (mul_eq_zero.mp hh).resolve_left
    (sub_ne_zero.mpr (Ne.symm hz))
  exact ⟨hq, hp₀.trans hq, hp₁.trans hq⟩

theorem quotient_budget {A w : ℚ} (hA : 4 ≤ A) (hw : w ≤ A) :
    1 ≤ (A-w/4)/3 := by linarith

/-- The nine real values are ordered by column if the start width is
less than either consecutive column gap. -/
theorem chamber_chain {a b c l : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h1 : c-a < 1) (h2 : c-a < l-1) :
    0 < a ∧ a < b ∧ b < c ∧ c < a+1 ∧ a+1 < b+1 ∧ b+1 < c+1 ∧
      c+1 < a+l ∧ a+l < b+l ∧ b+l < c+l := by
  refine ⟨ha, hab, hbc, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

#print axioms elliptic_readout
#print axioms row_value_ratios
#print axioms deletion_volume_factor
#print axioms elliptic_differential_factor
#print axioms volume_phase
#print axioms regular_top_form_descends
#print axioms torsion_orders_detect
#print axioms marked_graph_differentials
#print axioms quotient_budget
#print axioms chamber_chain

end OMA.SemiMagicCubes.WholeSquareThreeDeletionGauss
