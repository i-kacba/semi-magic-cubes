import CubeProgressions

/-! Arithmetic tests for the two axial and two mixed factors of the fixed-core curve. -/
namespace OMA.SemiMagicCubes.WholeSquareFixedCoreRank

open CubeProgressions (no_positive_rational_cube_progression)

def axialX (b A : ℚ) : ℚ := 4*b*A
def axialY (a b t : ℚ) : ℚ := 4*b*(2*b*t+a)
def axialC (a b : ℚ) : ℚ := 4*a*b

theorem axial_model {a b t A : ℚ} (h : A^3=t*(a+b*t)) :
    axialY a b t ^ 2 = axialX b A ^ 3 + axialC a b ^ 2 := by
  unfold axialX axialY axialC
  linear_combination -64*b^3*h

/-- In physical coordinates the order-six abscissa would force a forbidden
progression on any opposite line. The torsion classification is a written input. -/
theorem physical_axial_abscissa {a b t A m₀ m₁ m₂ u v w : ℚ}
    (an : a<0) (bp : 0<b) (tp : 0<t) (xp : 0<a+b*t)
    (hp : A^3=t*(a+b*t)) (row : m₂=a*m₀+b*m₁)
    (h₀ : m₀=u^3) (h₁ : m₁=t*v^3) (h₂ : m₂=(a+b*t)*w^3)
    (up : 0<u) (uv : u<v) (vw : v<w) :
    0 < axialX b A ∧ axialX b A ^ 3 ≠ 8*axialC a b ^ 2 := by
  have ap : 0<A := by
    have hc : 0<A^3 := hp ▸ mul_pos tp xp
    by_contra! h
    have h' : A^3 ≤ 0 := by
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A) h
    linarith
  refine ⟨mul_pos (by positivity) ap, ?_⟩
  intro hx
  have model := axial_model hp
  rw [hx] at model
  unfold axialY axialC at model
  have fact : (16*b^2*(2*b*t-2*a))*(2*b*t+4*a)=0 := by
    linear_combination model
  have linearPos : 0 < 2*b*t-2*a := by linarith [mul_pos bp tp]
  have nonzero : 16*b^2*(2*b*t-2*a) ≠ 0 :=
    mul_ne_zero (by positivity) linearPos.ne'
  have tt : b*t = -2*a := by
    have h := (mul_eq_zero.mp fact).resolve_left nonzero
    linarith
  rw [h₀,h₁,h₂] at row
  have impossible : a*(u^3+w^3-2*v^3)=0 := by
    linear_combination -row + tt*(w^3-v^3)
  have apLine : u^3+w^3=2*v^3 := by
    have e := (mul_eq_zero.mp impossible).resolve_left an.ne
    linarith
  exact no_positive_rational_cube_progression up uv vw apLine

/-- For a Jacobian whose rational 3-torsion has dimension `g`, a pair
of dual-direction isogeny Selmer bounds counts the free rank after subtracting
`g`. Here `injection` and `exactSize` are dimensions from the written descent. -/
theorem isogeny_budget {r g i j s t : ℕ}
    (injection₁ : i ≤ s) (injection₂ : j ≤ t)
    (exactSize : r + g = i + j) : r + g ≤ s + t := by omega

theorem genus_ten_selmer_budget {r₁ r₂ r₃ r₄ s₁ s₂ s₃ s₄ : ℕ}
    (h₁ : r₁ + 1 ≤ s₁) (h₂ : r₂ + 1 ≤ s₂)
    (h₃ : r₃ + 4 ≤ s₃) (h₄ : r₄ + 4 ≤ s₄)
    (budget : s₁ + s₂ + s₃ + s₄ ≤ 19) :
    r₁ + r₂ + r₃ + r₄ ≤ 9 := by omega

theorem rank_from_support {r h s : ℕ} (bound : r + h ≤ h*(1+s)) :
    r ≤ h*s := by rw [Nat.mul_add, Nat.mul_one] at bound; omega

theorem doubling_zero_abscissa {X Y C : ℚ} (curve : Y^2 = X^3+C^2)
    (slope : (3*X^2)^2 = 2*X*(2*Y)^2) (nx : X ≠ 0) : X^3 = 8*C^2 := by
  have h : X*(X^3-8*C^2)=0 := by linear_combination slope + 8*X*curve
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nx)

theorem unit_equation {d e u v : ℚ} (den : d*v ≠ 0) :
    (e*u)/(d*v) + (d*v-e*u)/(d*v) = 1 := by
  rw [← add_div]
  have h : e*u + (d*v-e*u) = d*v := by ring
  rw [h, div_self den]

theorem opposite_branch_values {a b d u v : ℚ} (hd : d ≠ 0)
    (relation : v^3 = a*d^3+b*u^3) :
    a+b*(u/d)^3=(v/d)^3 := by
  rw [div_pow, div_pow]
  field_simp [hd]
  linarith

theorem collision_minor (D P Q : ℚ) :
    P*(Q-D)-Q*(P-D) = D*(Q-P) := by ring

theorem four_rank_floor {r₁ r₂ r₃ r₄ : ℕ}
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) (h₃ : 0 < r₃) (h₄ : 0 < r₄) :
    4 ≤ r₁+r₂+r₃+r₄ := by omega

theorem torsion_collision {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (torsion : AddSubgroup G) (reduction : G →+ H)
    (injects : Set.InjOn reduction torsion) {p q : G}
    (hq : q ∈ torsion) (same : reduction p = reduction q) (distinct : p ≠ q) :
    p ∉ torsion := fun hp => distinct (injects hp hq same)

/-- Newton identities and reciprocal symmetry for the genus-four zeta numerator. -/
def jacobianOrder (p n₁ n₂ n₃ n₄ : ℚ) : ℚ :=
  let s₁ := n₁ - 1 - p
  let s₂ := n₂ - 1 - p^2
  let s₃ := n₃ - 1 - p^3
  let s₄ := n₄ - 1 - p^4
  let c₂ := (s₁^2 + s₂)/2
  let c₃ := (s₁*c₂ + s₂*s₁ + s₃)/3
  let c₄ := (s₁*c₃ + s₂*c₂ + s₃*s₁ + s₄)/4
  1 + (1+p^3)*s₁ + (1+p^2)*c₂ + (1+p)*c₃ + c₄ + p^4

/-- The point counts are supplied by the finite-field enumeration. -/
theorem separated_control_orders :
    jacobianOrder 41 42 1722 68922 2818074 = 2857680 ∧
    jacobianOrder 41 42 1776 68922 2828496 = 2906604 ∧
    jacobianOrder 47 48 2226 103824 4880118 = 4897503 ∧
    jacobianOrder 47 48 2388 103824 4879632 = 5080320 ∧
    jacobianOrder 67 45 4527 300396 20155275 = 14349636 ∧
    jacobianOrder 67 54 4482 300882 20147454 = 16337619 := by
  norm_num [jacobianOrder]

theorem separated_control_torsion_bounds :
    Nat.gcd (Nat.gcd 2857680 4897503) 14349636 = 81 ∧
    Nat.gcd (Nat.gcd 2906604 5080320) 16337619 = 81 := by decide +kernel

end OMA.SemiMagicCubes.WholeSquareFixedCoreRank

open OMA.SemiMagicCubes.WholeSquareFixedCoreRank
#print axioms axial_model
#print axioms physical_axial_abscissa
#print axioms isogeny_budget
#print axioms genus_ten_selmer_budget
#print axioms rank_from_support
#print axioms doubling_zero_abscissa
#print axioms unit_equation
#print axioms opposite_branch_values
#print axioms collision_minor
#print axioms four_rank_floor
#print axioms torsion_collision
#print axioms separated_control_orders
#print axioms separated_control_torsion_bounds
