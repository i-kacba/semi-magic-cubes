import WholeSquareHeronFixedTwist
import Mathlib.Tactic.Module

/-! Local algebra and descent criteria for the rank-two Heron matching locus. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronRankTwoMatching

abbrev I := Fin 3
abbrev Footprint := I → I → Bool

private def number (f : I → Bool) : ℕ := (f 0).toNat + (f 1).toNat + (f 2).toNat

private def lineSizes (P : Footprint) : Prop :=
  (∀ r, number (P r) ≠ 2) ∧ (∀ c, number (fun r => P r c) ≠ 2)

/-- The polar supports of a matching array are a partial matching, one full
line, a full cross, or the whole array. The empty support is included. -/
theorem footprint_classification (P : Footprint) (h : lineSizes P) :
    ((∀ r, number (P r) ≤ 1) ∧ (∀ c, number (fun r => P r c) ≤ 1)) ∨
    (∃ r₀, ∀ r c, P r c = decide (r = r₀)) ∨
    (∃ c₀, ∀ r c, P r c = decide (c = c₀)) ∨
    (∃ r₀ c₀, ∀ r c, P r c = decide (r = r₀ ∨ c = c₀)) ∨
    (∀ r c, P r c = true) := by
  have certificate : ∀ Q : Footprint, lineSizes Q →
      ((∀ r, number (Q r) ≤ 1) ∧ (∀ c, number (fun r => Q r c) ≤ 1)) ∨
      (∃ r₀, ∀ r c, Q r c = decide (r = r₀)) ∨
      (∃ c₀, ∀ r c, Q r c = decide (c = c₀)) ∨
      (∃ r₀ c₀, ∀ r c, Q r c = decide (r = r₀ ∨ c = c₀)) ∨
      (∀ r c, Q r c = true) := by
    unfold lineSizes
    decide +kernel
  exact certificate P h

section Local

open PowerSeries
variable {F : Type*} [Field F]

/-- Multiplying through by the two true pole orders leaves exactly one
nonzero constant term, even if the orders differ. -/
theorem two_poles_with_orders {B : F} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {u v q : PowerSeries F} (hu : constantCoeff u ≠ 0) (hv : constantCoeff v ≠ 0)
    (eq : u*v + X^n*u*q + X^m*v*q = C (-B)*X^(m+n)) : False := by
  have hmn : m+n ≠ 0 := by omega
  apply mul_ne_zero hu hv
  simpa [hm, hn, hmn] using congrArg (constantCoeff : PowerSeries F →+* F) eq

/-- At one pole, the exact trace identity controls the sum to the full
pole order plus the vanishing order of the finite numerator. -/
theorem one_pole_sum_order {B : F} {e m : ℕ} {u y z : PowerSeries F}
    (hu : constantCoeff u ≠ 0) (hz : X^m ∣ C (-B)-y*z)
    (eq : u*(y+z) = X^e*(C (-B)-y*z)) : X^(e+m) ∣ y+z := by
  obtain ⟨v,hv⟩ := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu)
  obtain ⟨q,hq⟩ := hz
  have inv : (↑v⁻¹ : PowerSeries F)*u = 1 := by rw [←hv, Units.inv_mul]
  refine ⟨(↑v⁻¹ : PowerSeries F)*q,?_⟩
  calc
    y+z = (↑v⁻¹ : PowerSeries F)*(u*(y+z)) := by rw [←mul_assoc,inv,one_mul]
    _ = _ := by rw [eq,hq,pow_add]; ring

/-- If one of three pole parameters has higher order, the two lower-order
parameters have opposite cubes in the leading coefficient. -/
theorem three_pole_cubic_one_zero {a b c : F}
    (ha : a = 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (leading : 1/b^3+1/c^3=0) : a^3+b^3+c^3=0 := by
  field_simp [hb,hc] at leading
  rw [ha]
  simpa [add_comm] using leading

/-- In the order-three ramified case two of the three phase factors have
order m. The third has order strictly larger than the pole parameter. -/
theorem phase_order_exceeds_pole {e m k : ℕ} (he : 0 < e)
    (orders : 3*e+3*m ≤ k+2*m) : e < k := by omega

/-- Two one-pole lines at the same branch impose proportional transverse
forms if both kill the initial tangent vector. -/
theorem dependent_tangent_forms {a b c d s t : F} (nz : s ≠ 0 ∨ t ≠ 0)
    (h₁ : a*s+b*t = 0) (h₂ : c*s+d*t = 0) : a*d-b*c = 0 := by
  rcases nz with hs | ht
  · have eq : (a*d-b*c)*s = 0 := by linear_combination d*h₁-b*h₂
    exact (mul_eq_zero.mp eq).resolve_right hs
  · have eq : (a*d-b*c)*t = 0 := by linear_combination a*h₂-c*h₁
    exact (mul_eq_zero.mp eq).resolve_right ht

end Local

section Torsion

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The two independent readings at a pole lie in a bounded torsion group.
Multiplying by the conjugate determinant gives the integer norm in CM. -/
theorem determinant_annihilates {a b c d m n : R} {P Q : M}
    (h₁ : m • (a • P + b • Q) = 0) (h₂ : m • (c • P + d • Q) = 0)
    (norm : n = m*(a*d-b*c)) : n • P = 0 ∧ n • Q = 0 := by
  constructor
  · calc
      n • P = d • (m • (a • P + b • Q)) - b • (m • (c • P + d • Q)) := by rw [norm]; module
      _ = 0 := by simp [h₁,h₂]
  · calc
      n • Q = a • (m • (c • P + d • Q)) - c • (m • (a • P + b • Q)) := by rw [norm]; module
      _ = 0 := by simp [h₁,h₂]

end Torsion

/-- Hadamard and the disk covolume bound give the explicit coefficient
cutoff without choosing a short integral lattice basis. -/
theorem bounded_coefficient {ε L B μ v a : ℚ} (Lp : 0 < L) (ap : 0 ≤ a)
    (height : B ≤ 3*L) (floor : ε*L < 72*μ) (disk : 3*μ/4 ≤ v) (hadamard : a*v ≤ B) :
    ε*a < 288 := by
  have h := (mul_le_mul_of_nonneg_left disk ap).trans (hadamard.trans height)
  by_contra! contra
  have a0 : 0 < a := by
    by_contra! nonpos
    have az : a = 0 := le_antisymm nonpos ap
    rw [az, mul_zero] at contra
    norm_num at contra
  have big := mul_le_mul_of_nonneg_right contra Lp.le
  have low := mul_lt_mul_of_pos_left floor a0
  nlinarith only [h, big, low]

/-- The order-six CM scalar minus one is a unit. Thus a translated
surface supporting a full sextic character is the unshifted subgroup. -/
theorem primitive_sixth_difference_unit {R : Type*} [CommRing R] {z : R}
    (root : z^2-z+1=0) : (z-1)*(-z)=1 := by linear_combination -root

/-- Each new packet with positive projection rank uses one dimension, once
its intersection with the corresponding translated packet image is proper. -/
theorem add_packet_dimension {d r δ : ℕ} (positive : 0 < δ) (fiber : d ≤ r+(δ-1)) :
    d+1 ≤ r+δ := by omega

section Descent

variable {G X : Type*} [Group G] [MulAction G X]

/-- Off the finite multiple-component locus a conjugation realized by
simultaneous diagonal CM must stabilize the component. -/
theorem common_action_stabilizes {C : Set X} {P : X} {g : G}
    (h : g • P ∈ C)
    (unique : ∀ a : G, P ∈ (fun x : X => a • x) '' C → (fun x : X => a • x) '' C = C) :
    (fun x : X => g • x) '' C = C := by
  have inv : (fun x : X => g⁻¹ • x) '' C = C :=
    unique g⁻¹ ⟨g • P,h,inv_smul_smul g P⟩
  have image := congrArg (fun S : Set X => (fun x : X => g • x) '' S) inv
  simpa only [Set.image_image,Function.comp_apply,smul_inv_smul,Set.image_id'] using image.symm

/-- One curve quotient suffices when its total fixed-branch contribution
is strictly below 2g-2. The equation is Riemann–Hurwitz without subtraction. -/
theorem quotient_genus {g h q R : ℕ} (small : R+2 < 2*g)
    (rh : 2*g+2*h = 2*h*q+R+2) : 2 ≤ q := by
  by_contra! less
  have le : 2*h*q ≤ 2*h := by simpa using Nat.mul_le_mul_left (2*h) (show q ≤ 1 by omega)
  omega

/-- Smooth embedded curves in an abelian surface have at most 16 fixed
points under inversion, 9 under either order-three CM unit, and 1 under
either primitive sixth root. The thresholds use the corresponding sums. -/
theorem smooth_quotient_thresholds {g h q R : ℕ}
    (budget : (h = 2 ∧ R ≤ 16 ∧ 10 ≤ g) ∨ (h = 3 ∧ R ≤ 18 ∧ 11 ≤ g) ∨
      (h = 6 ∧ R ≤ 36 ∧ 20 ≤ g)) (rh : 2*g+2*h = 2*h*q+R+2) : 2 ≤ q := by
  apply quotient_genus _ rh
  rcases budget with h | h | h <;> omega

end Descent

#print axioms footprint_classification
#print axioms two_poles_with_orders
#print axioms one_pole_sum_order
#print axioms three_pole_cubic_one_zero
#print axioms phase_order_exceeds_pole
#print axioms dependent_tangent_forms
#print axioms determinant_annihilates
#print axioms bounded_coefficient
#print axioms primitive_sixth_difference_unit
#print axioms add_packet_dimension
#print axioms common_action_stabilizes
#print axioms quotient_genus
#print axioms smooth_quotient_thresholds

end OMA.SemiMagicCubes.WholeSquareHeronRankTwoMatching
