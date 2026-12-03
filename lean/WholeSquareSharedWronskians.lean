import WholeSquareArrangementRankOne

/-! Arithmetic and exact incidence counts for shared Wronskian budgets. -/
namespace OMA.SemiMagicCubes.WholeSquareSharedWronskians

open scoped BigOperators

def derivativeLoss (s q : ℤ) := q*(2*s-q-1)/2

/-- Accounting after removing the same fixed divisor from the entire circuit. -/
theorem circuit_fixed_part {s b mass loss W : ℤ}
    (localBound : s*b+(mass-(s+1)*b)-loss ≤ W) :
    mass-b-loss ≤ W := by
  linarith only [localBound]

theorem singleton_charge (s : ℕ) (hs : 1 ≤ s) (ht : s ≤ 5) :
    (0:ℤ) ⊔ (3-derivativeLoss s 1) = ((4-s : ℕ) : ℤ) := by
  interval_cases s <;> decide

theorem isolated_minor_coefficients {K : Type*} [CommRing K] (z : K) :
    (Matrix.det !![1,z^3; 0,3*z^2] = 3*z^2) ∧
      Matrix.det !![1,z,z^3; 0,1,3*z^2; 0,0,6*z] = 6*z := by
  constructor
  · simp [Matrix.det_fin_two]
  · simp [Matrix.det_fin_three]

/-- No leading gain from any one fixed subspace with the geometric
ray-count bounds. The multiplicity of a proportional ray is counted once. -/
theorem subspace_capacity (s n : ℕ) (hs : 1 ≤ s)
    (one : s=1 → n≤1) (two : s=2 → n≤3) (three : s=3 → n≤6) :
    (4-s)*n ≤ 3*s := by
  by_cases h : s < 4
  · interval_cases s <;> simp_all <;> omega
  · have z : 4-s=0 := by omega
    simp [z]

theorem subspace_saturation (s n : ℕ) (hs : 1 ≤ s) (three : s=3 → n≤6)
    (eq : (4-s)*n = 3*s) : (s=1 ∧ n=1) ∨ (s=2 ∧ n=3) := by
  by_cases h : s < 4
  · interval_cases s <;> simp_all
    all_goals omega
  · have z : 4-s=0 := by omega
    rw [z,zero_mul] at eq
    omega

theorem weighted_no_leading_gain {I : Type*} (S : Finset I) (w charge cost : I → ℕ)
    (bound : ∀ i ∈ S, charge i ≤ cost i) :
    (∑ i ∈ S, w i * charge i) ≤ ∑ i ∈ S, w i * cost i :=
  Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (bound i hi)

abbrev Cell := Fin 3 × Fin 3
abbrev Rectangle := (Fin 3 × Fin 3) × (Fin 3 × Fin 3)

def rectangles : Finset Rectangle :=
  Finset.univ.filter fun p => p.1.1 < p.1.2 ∧ p.2.1 < p.2.2

abbrev belongs (e : Cell) (r : Rectangle) : Prop :=
  (e.1 = r.1.1 ∨ e.1 = r.1.2) ∧ (e.2 = r.2.1 ∨ e.2 = r.2.2)

def topRectangles : Finset Rectangle := rectangles.filter fun r => r.1.1=0

theorem rectangle_incidence :
    rectangles.card = 9 ∧ topRectangles.card = 6 ∧
      ∀ e : Cell, (rectangles.filter fun r => belongs e r).card = 4 ∧
        (topRectangles.filter fun r => belongs e r).card = if e.1=0 then 4 else 2 := by
  unfold rectangles topRectangles belongs
  decide +kernel

/-- Exact residual budgets on the isolated-contact profile with three branch
marks and six of the nine sections of order one at each branch mark. -/
theorem isolated_ray_budget (M : ℤ) :
    let D := 3*M
    let N := 3*M+6*(M-1)
    N = 3*D-6 ∧
      9*(3*D-6)-4*N-27 = 15*D-57 ∧
      7*(3*D-6)-(3*4*M+6*3*(M-1))-9 = 11*D-33 := by
  dsimp only
  constructor
  · ring
  · constructor <;> ring

/-- The marked fibres in an equality pencil have three unramified points
on the base and every remaining contact is triple. -/
theorem marked_pencil_equality {d N : ℤ} (h : 3*N+3 = 3*d) :
    2*N = 2*d-2 := by omega

theorem all_translation_classes {I K : Type*} [Field K] (g : I → K) {c : K}
    (hg : Function.Injective g) (nonzero : ∀ i, g i ≠ 0) (hc : c ≠ 0) :
    Function.Injective fun i => (g i+c)/g i := by
  intro i j e
  apply hg
  have h := (div_eq_div_iff (nonzero i) (nonzero j)).mp e
  apply mul_left_cancel₀ hc
  linear_combination -h

theorem basis_multiplicity_budget {I : Type*} (s : Finset I) (m : I → ℤ)
    (n : ℤ) (exponents : I → ℤ) (total : (∑ i ∈ s, exponents i)=n)
    (bound : ∀ i ∈ s, exponents i ≤ n-m i) :
    (∑ i ∈ s, m i) ≤ ((s.card:ℤ)-1)*n := by
  have h := Finset.sum_le_sum (s := s) bound
  rw [total,Finset.sum_sub_distrib] at h
  simp at h
  linarith only [h]

theorem three_minor_slack {n m₁ m₂ m₃ m₄ rest : ℤ}
    (basis : m₁+m₂+m₃+m₄ ≤ 3*n) (outside : rest ≤ 5*n) :
    m₁+m₂+m₃+m₄+rest ≤ 8*n := by linarith

theorem bezout_cubic_budget {n k residual m : ℤ}
    (degree : n=3*k+residual) (bezout : m≤9*k+3*residual) :
    m≤3*n := by omega

def lattice (i : Fin 3) : ℚ := ![-1,0,1] i
def weight (i : Fin 3) : ℚ := ![1/2,-1,1/2] i

theorem cartesian_cubic_relation (a b : ℕ) (h : a+b ≤ 3) :
    (∑ i : Fin 3, ∑ j : Fin 3, weight i * weight j *
      lattice i ^ a * lattice j ^ b) = 0 := by
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  interval_cases a <;> interval_cases b
  all_goals first | omega | norm_num [Fin.sum_univ_three,lattice,weight,Matrix.cons_val_two]

theorem cartesian_first_variation :
    (∑ i : Fin 3, ∑ j : Fin 3, weight i * weight j *
      (-2*lattice j^2)*(3*lattice i^2-1)) = -6 ∧
    (∑ i : Fin 3, ∑ j : Fin 3, weight i * weight j *
      lattice i^2*(3*lattice j^2-1)) = 3 := by
  norm_num [Fin.sum_univ_three,lattice,weight,Matrix.cons_val_two]

theorem smooth_limit_affine {K : Type*} [Field K] [CharZero K] {x y : K}
    (f : x^3-x+2*(y^3-y)=0) (dx : 3*x^2-1=0) (dy : 3*y^2-1=0) : False := by
  have h : 2*(x+2*y)=0 := calc
    _ = x*(3*x^2-1)+2*y*(3*y^2-1)-3*(x^3-x+2*(y^3-y)) := by ring
    _ = _ := by simp [f,dx,dy]
  have hl := (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hx : x = -2*y := by linear_combination hl
  have impossible : (3:K)=0 := by
    rw [hx] at dx
    linear_combination dx - 4*dy
  exact (by norm_num : (3:K) ≠ 0) impossible

theorem smooth_limit_infinity {K : Type*} [Field K] [CharZero K] {x y : K}
    (dx : 3*x^2=0) (dy : 6*y^2=0) : x=0 ∧ y=0 := by
  exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp dx).resolve_left (by norm_num)),
    sq_eq_zero_iff.mp ((mul_eq_zero.mp dy).resolve_left (by norm_num))⟩

#print axioms circuit_fixed_part
#print axioms singleton_charge
#print axioms isolated_minor_coefficients
#print axioms subspace_capacity
#print axioms subspace_saturation
#print axioms weighted_no_leading_gain
#print axioms rectangle_incidence
#print axioms isolated_ray_budget
#print axioms marked_pencil_equality
#print axioms all_translation_classes
#print axioms basis_multiplicity_budget
#print axioms three_minor_slack
#print axioms bezout_cubic_budget
#print axioms cartesian_cubic_relation
#print axioms cartesian_first_variation
#print axioms smooth_limit_affine
#print axioms smooth_limit_infinity

end OMA.SemiMagicCubes.WholeSquareSharedWronskians
