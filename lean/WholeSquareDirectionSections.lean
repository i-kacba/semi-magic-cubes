import WholeSquareDirectionFibration

/-! The real Hesse triangles, all diagonal sections in a common score
scale, and persistence of the cubic class in a regular extension. -/
namespace OMA.SemiMagicCubes.WholeSquareDirectionSections
open Polynomial

theorem hesse_singular {a b c k x y z : ℝ} (xyz : x*y*z≠0)
    (dx : 3*a*x^2= -k*y*z) (dy : 3*b*y^2= -k*x*z) (dz : 3*c*z^2= -k*x*y) :
    k^3= -27*a*b*c := by
  apply mul_right_cancel₀ (pow_ne_zero 2 xyz)
  calc
    _ = -((-k*y*z)*(-k*x*z)*(-k*x*y)) := by ring
    _ = _ := by rw [←dx,←dy,←dz]; ring

theorem real_triangle (x y z : ℝ) :
    x^3+y^3+z^3-3*x*y*z=0 ↔ x+y+z=0 ∨ (x=y ∧ y=z) := by
  have fac : 2*(x^3+y^3+z^3-3*x*y*z)=(x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2) := by ring
  constructor
  · intro h
    rw [h,mul_zero] at fac
    rcases mul_eq_zero.mp fac.symm with h|h
    · exact Or.inl h
    · exact Or.inr ⟨by nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)],
                    by nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]⟩
  · rintro (h|⟨rfl,rfl⟩)
    · rw [h,zero_mul] at fac; linarith
    · ring

theorem diagonal_alternatives {K : Type*} [Field K] {a b c k u v w : K}
    (plane : a+b+c=0) (du : u^3=1+k*a) (dv : v^3=1+k*b) (dw : w^3=1+k*c)
    (product : u*v*w=1) :
    (k=0 ∧ u^3=1 ∧ v^3=1 ∧ w^3=1) ∨
    (u^3*(a*b*c)=a^3 ∧ v^3*(a*b*c)=b^3 ∧ w^3*(a*b*c)=c^3) := by
  by_cases zero : k=0
  · left; simp_all
  right
  have fp : (u*v*w)^3=1 := by rw [product,one_pow]
  rw [mul_pow,mul_pow,du,dv,dw] at fp
  have e : k^2*(a*b+a*c+b*c+k*a*b*c)=0 := by linear_combination fp-k*plane
  have sol := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ zero)
  rw [du,dv,dw]
  refine ⟨?_,?_,?_⟩
  · linear_combination a*sol-a^2*plane
  · linear_combination b*sol-b^2*plane
  · linear_combination c*sol-c^2*plane

theorem positive_diagonal {a b c k u v w : ℝ} (a0 : 0<a) (b0 : b<0)
    (u0 : 0<u) (v0 : 0<v) (plane : a+b+c=0) (du : u^3=1+k*a)
    (dv : v^3=1+k*b) (dw : w^3=1+k*c) (product : u*v*w=1) :
    u=1 ∧ v=1 ∧ w=1 := by
  rcases diagonal_alternatives plane du dv dw product with ⟨_,U,V,W⟩ | ⟨U,V,_⟩
  · have inj := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective
    exact ⟨inj (U.trans (one_pow _).symm),inj (V.trans (one_pow _).symm),inj (W.trans (one_pow _).symm)⟩
  · have eq : v^3*a^3=u^3*b^3 := by linear_combination u^3*V-v^3*U
    have lhs : 0<v^3*a^3 := by positivity
    have rhs : u^3*b^3<0 := mul_neg_of_pos_of_neg (pow_pos u0 _) ((by decide : Odd 3).pow_neg b0)
    linarith

theorem persists {F K : Type*} [Field F] [Field K] [Algebra F K] (a : F)
    (regular : ∀ x : K,IsIntegral F x → ∃ z : F,algebraMap F K z=x)
    (noncube : ∀ z : F,z^3≠a) (x : K) : x^3≠algebraMap F K a := by
  intro e
  have integral : IsIntegral F x := ⟨X^3-C a,monic_X_pow_sub_C _ (by decide),by simp [e]⟩
  obtain ⟨z,rfl⟩ := regular x integral
  exact noncube z ((algebraMap F K).injective (by simpa only [map_pow] using e))

/-- If a degree-d elliptic multisection has dual isogeny, its whole
image is represented over the single base change by [d*k]. -/
theorem multiplication_dominates {E B X : Type} [AddCommGroup E] [AddCommGroup B]
    (φ : B →+ E) (dual : E →+ B) (d k : ℕ) (point : B → X)
    (pair : ∀ p,φ (dual p)=d • p) (onto : Function.Surjective (fun p : E => dual (k • p))) :
    (∀ p : E,φ (dual (k • p))=(d*k) • p) ∧
    Set.range (fun p : E => point (dual (k • p)))=Set.range point := by
  constructor
  · intro p
    rw [pair,mul_smul]
  · ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨b,rfl⟩
      obtain ⟨p,h⟩ := onto b
      exact ⟨p,congrArg point h⟩

#print axioms multiplication_dominates
#print axioms hesse_singular
#print axioms real_triangle
#print axioms diagonal_alternatives
#print axioms positive_diagonal
#print axioms persists
end OMA.SemiMagicCubes.WholeSquareDirectionSections
