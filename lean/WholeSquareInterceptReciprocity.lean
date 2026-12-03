import WholeSquareInterceptArithmetic

/-! Phase content, reciprocal intercepts and the homogeneous Phi_36 form. -/
namespace OMA.SemiMagicCubes.WholeSquareInterceptReciprocity

open Finset

def phi36 {R : Type*} [CommRing R] (a b : R) :=
  a^12-a^6*b^6+b^12

theorem eisenstein_norm {R : Type*} [CommRing R] {w : R} (h : w^2+w+1=0) (a b : R) :
    phi36 a b = (a^6+w*b^6)*(a^6+w^2*b^6) := by
  unfold phi36
  linear_combination -(a^6*b^6+(w-1)*b^12)*h

theorem reduction_cube {R : Type*} [CommRing R] {a b : R} (h : a=0 ∨ b=0) :
    ∃ c : R, phi36 a b=c^3 := by
  rcases h with rfl | rfl
  · exact ⟨b^4,by unfold phi36; ring⟩
  · exact ⟨a^4,by unfold phi36; ring⟩

def differenceFactor {R : Type*} [CommRing R] (x y : R) :=
  (x-y)*(x^10+x^8*y^2+x^6*y^4+x^4*y^6+x^2*y^8+y^10-x^4-x^2*y^2-y^4)

theorem phi36_difference {R : Type*} [CommRing R] (x y : R) :
    phi36 x 1-phi36 y 1=(x+y)*differenceFactor x y := by unfold phi36 differenceFactor; ring

theorem difference_at_opposite {R : Type*} [CommRing R] (x : R) :
    differenceFactor x (-x)=6*x^5*(2*x^6-1) := by unfold differenceFactor; ring

theorem eighteen_factor {R : Type*} [CommRing R] (x : R) :
    x^18+1=(x^6+1)*phi36 x 1 := by unfold phi36; ring

theorem shared_phase {R : Type*} [CommRing R] {r x y : R}
    (rel : y=r^3*x) (hx : x^18 = -1) (hy : y^18 = -1) :
    r^54=1 := by
  rw [rel,mul_pow,←pow_mul,hx,mul_neg_one] at hy
  exact neg_injective hy

theorem norm_phases {K : Type*} [Field K] {s t : K}
    (hs : s^2-s+1=0) (ht : t^2-t+1=0) :
    s=t ∨ s+t=1 := by
  have f : (s-t)*(s+t-1)=0 := by linear_combination hs-ht
  rcases mul_eq_zero.mp f with f | f
  · exact Or.inl (sub_eq_zero.mp f)
  · exact Or.inr (sub_eq_zero.mp f)

theorem simple_root {K : Type*} [Field K] {x : K} (h2 : (2:K)≠0) (h3 : (3:K)≠0)
    (h : phi36 x 1=0) : differenceFactor x (-x)≠0 := by
  unfold phi36 at h
  have x0 : x≠0 := by intro e; simp [e] at h
  have d : 2*x^6-1≠0 := by
    intro e
    apply h3
    linear_combination 4*h-(2*x^6-1)*e
  have h6 : (6:K)≠0 := by
    rw [show (6:K)=2*3 by ring]
    exact mul_ne_zero h2 h3
  rw [difference_at_opposite]
  exact mul_ne_zero (mul_ne_zero h6 (pow_ne_zero 5 x0)) d

def beta {K : Type*} [Field K] (x y z : K) := (x-y)*(x-z)/x^2
def mu {K : Type*} [Field K] (x y z : K) := (x-y)*(x-z)/(y*z)

/-- Here x and y are the two cubed products sharing the positive
content. Their paired intercepts approach opposite residues. -/
theorem opposite_readings {K : Type*} [Field K] {x y z : K} (hx : x≠0) (hy : y≠0) :
    beta x y z+beta y x z = (x-y)^2*((x+y)*z-x*y)/(x^2*y^2) := by
  unfold beta
  field_simp [hx,hy]
  ring

theorem phase_difference_order {p : ℕ} [Fact p.Prime] {d u v : ℚ}
    (d0 : d≠0) (linear : u-v≠0) (norm : u^2+u*v+v^2≠0)
    (linearUnit : padicValRat p (u-v)=0) :
    padicValRat p ((d*u)^3-(d*v)^3) =
      3*padicValRat p d+padicValRat p (u^2+u*v+v^2) := by
  rw [show (d*u)^3-(d*v)^3=d^3*(u-v)*(u^2+u*v+v^2) by ring,
    padicValRat.mul (mul_ne_zero (pow_ne_zero 3 d0) linear) norm,
    padicValRat.mul (pow_ne_zero 3 d0) linear, padicValRat.pow,linearUnit,add_zero]
  norm_num

theorem paired_orders {p : ℕ} [Fact p.Prime] {x y z : ℚ} {e h : ℤ}
    (x0 : x≠0) (y0 : y≠0) (z0 : z≠0) (xy0 : x-y≠0) (xz0 : x-z≠0)
    (vx : padicValRat p x=3*e) (vy : padicValRat p y=3*e)
    (vz : padicValRat p z=0) (vxy : padicValRat p (x-y)=3*e+h)
    (vxz : padicValRat p (x-z)=0) :
    padicValRat p (beta x y z)=h-3*e ∧ padicValRat p (mu x y z)=h := by
  unfold beta mu
  constructor
  · rw [padicValRat.div (mul_ne_zero xy0 xz0) (pow_ne_zero 2 x0),
      padicValRat.mul xy0 xz0,padicValRat.pow,vxy,vxz,vx]
    omega
  · rw [padicValRat.div (mul_ne_zero xy0 xz0) (mul_ne_zero y0 z0),
      padicValRat.mul xy0 xz0,padicValRat.mul y0 z0,vxy,vxz,vy,vz]
    omega

theorem paired_sum_order {p : ℕ} [Fact p.Prime] {x y z : ℚ} {e : ℤ}
    (x0 : x≠0) (y0 : y≠0) (xy0 : x-y≠0) (b0 : (x+y)*z-x*y≠0)
    (vx : padicValRat p x=3*e) (vy : padicValRat p y=3*e)
    (vxy : padicValRat p (x-y)=6*e) (vb : padicValRat p ((x+y)*z-x*y)=3*e) :
    padicValRat p (beta x y z+beta y x z)=3*e := by
  rw [opposite_readings x0 y0,
    padicValRat.div (mul_ne_zero (pow_ne_zero 2 xy0) b0)
      (mul_ne_zero (pow_ne_zero 2 x0) (pow_ne_zero 2 y0)),
    padicValRat.mul (pow_ne_zero 2 xy0) b0,
    padicValRat.mul (pow_ne_zero 2 x0) (pow_ne_zero 2 y0)]
  simp only [padicValRat.pow,vx,vy,vxy,vb]
  omega

theorem cube_digit_separation {e h : ℤ} (he : 0<e) (hh : 0<h) :
    (h-3*e=0 → min (4*e) h=3*e) ∧
      (min (4*e) h%3≠0 → h-3*e≠0) ∧ h≠0 := by
  refine ⟨?_,?_,hh.ne'⟩
  · intro z
    rw [show h=3*e by omega,min_eq_right (by omega)]
  · intro ne z
    apply ne
    rw [show h=3*e by omega,min_eq_right (by omega)]
    omega

/-- Column independence is tested after quotienting by the span of
the columns supported at the same fixed set S for every grid. -/
theorem away_support_zero {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module (ZMod 3) M]
    (W : Submodule (ZMod 3) M) (cols : ι → M) (coeff : ι → ZMod 3)
    (lin : LinearIndependent (ZMod 3) (fun i => W.mkQ (cols i)))
    (sum_mem : ∑ i, coeff i • cols i ∈ W) :
    ∀ i, coeff i=0 := by
  have e : ∑ i, coeff i • W.mkQ (cols i)=0 := by
    simp_rw [← map_smul]
    rw [← map_sum]
    exact (Submodule.Quotient.mk_eq_zero W).mpr sum_mem
  exact Fintype.linearIndependent_iff.mp lin coeff e

#print axioms eisenstein_norm
#print axioms reduction_cube
#print axioms phi36_difference
#print axioms difference_at_opposite
#print axioms eighteen_factor
#print axioms shared_phase
#print axioms norm_phases
#print axioms simple_root
#print axioms opposite_readings
#print axioms phase_difference_order
#print axioms paired_orders
#print axioms paired_sum_order
#print axioms cube_digit_separation
#print axioms away_support_zero

end OMA.SemiMagicCubes.WholeSquareInterceptReciprocity
