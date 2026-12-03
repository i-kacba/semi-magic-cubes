import SlopeQuarticEffective
import WholeSquareOuterSlopeGalois

/-! A bounded-degree family of simultaneous nine-cell specializations and
the two smooth ramification limits for the marked Prym classes. -/
namespace OMA.SemiMagicCubes.WholeSquarePrymFamily
open SlopeQuarticReverse

def a {R : Type*} [NatCast R] (i : Fin 3) : R := ((![0,63,124] : Fin 3 → ℕ) i : ℕ)
def b {R : Type*} [NatCast R] (i : Fin 3) : R := ((![0,124,215] : Fin 3 → ℕ) i : ℕ)
def value {R : Type*} [CommRing R] (t : R) (i j : Fin 3) : R :=
  (t*(1-t))^3 + a i*(1-t)^3 + b j*t^3

theorem additive {R : Type*} [CommRing R] (t : R) (i j : Fin 3) :
    value t i j+value t 0 0=value t i 0+value t 0 j := by
  dsimp [value,a,b]
  ring

theorem gaps {R : Type*} [CommRing R] (t : R) (i j : Fin 3) :
    value t i j-value t i 0=b j*t^3 ∧ value t i j-value t 0 j=a i*(1-t)^3 := by
  dsimp [value,a,b]
  constructor <;> ring

theorem real_sorted {t : ℝ} (t0 : 0<t) (t1 : t<1) : ∀ i j : Fin 3,
    0<value t i j ∧ (∀ l, i<l → value t i j<value t l j) ∧
                    (∀ l, j<l → value t i j<value t i l) := by
  have pos := sub_pos.mpr t1
  have ap : ∀ i : Fin 3, 0≤(a i:ℝ) := by intro i; fin_cases i <;> norm_num [a]
  have bp : ∀ i : Fin 3, 0≤(b i:ℝ) := by intro i; fin_cases i <;> norm_num [b]
  have ai : StrictMono (a (R:=ℝ)) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [a] at *
  have bi : StrictMono (b (R:=ℝ)) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [b] at *
  intro i j
  refine ⟨?_,fun l il => ?_,fun l jl => ?_⟩
  · have x := ap i
    have y := bp j
    unfold value
    positivity
  · unfold value
    gcongr
    exact ai il
  · unfold value
    gcongr
    exact bi jl

theorem large_slope {F : Type*} [Field F] {w x y c d : F}
    (wy : y-w≠0) (cw : x^3-w^3=c) (dw : y^3-w^3=d) (dn : d≠0)
    (xn : x^2+x*w+w^2≠0) :
    (x-w)/(y-w) = c/d*((y^2+y*w+w^2)/(x^2+x*w+w^2)) := by
  rw [div_mul_div_comm,div_eq_div_iff wy (mul_ne_zero dn xn),←cw,←dw]
  ring

theorem pole_ordinate {F : Type*} [Field F] {k s y u : F} (un : u≠0)
    (curve : 3*(k*s-1)*u^2+3*(k*s^2-1)*u=1-k*s^3)
    (ord : y=6*(k*s-1)*u+3*(k*s^2-1)) :
    y=3*(1-k*s^2)+2*(1-k*s^3)/u := by
  rw [ord]
  field_simp
  linear_combination 2*curve

/-- Smaller and larger slope in each boundary fiber. Physical compatibility,
disjoint pole marks, and genus five persist at both. -/
theorem tame_limits : ∀ (i : Fin 2),
    let s : ℚ := (![124/215,63/124] : Fin 2 → ℚ) i
    let r : ℚ := (![4/5,3/4] : Fin 2 → ℚ) i
    0<s ∧ s<r ∧ r<1 ∧ r^3<s ∧ D (1/s) r≠0 ∧ D (1/r) s≠0 ∧
    D (1/s) s=(3*(1-s))^2 := by decide +kernel

def modGrid : Fin 3 → Fin 3 → ZMod 11 := ![![1,9,3],![10,1,9],![9,3,6]]
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem reduction_grid :
    (∀ i j, (modGrid i j)^3*value (6:ZMod 11) 0 0=value 6 i j ∧ modGrid i j≠0) ∧
    (∀ i : Fin 2,
      let r := (![0,2] : Fin 2 → Fin 3) i
      let g := modGrid
      g r 2-g r 0≠0 ∧ (g r 1-g r 0)/(g r 2-g r 0)=(![4,2]:Fin 2 → ZMod 11) i ∧
      g 2 r-g 0 r≠0 ∧ (g 1 r-g 0 r)/(g 2 r-g 0 r)=(![8,2]:Fin 2 → ZMod 11) i) := by
  decide +kernel

#print axioms additive
#print axioms gaps
#print axioms real_sorted
#print axioms large_slope
#print axioms pole_ordinate
#print axioms tame_limits
#print axioms reduction_grid
end OMA.SemiMagicCubes.WholeSquarePrymFamily

