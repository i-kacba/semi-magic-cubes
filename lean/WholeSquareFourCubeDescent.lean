import WholeSquareFourCubeInteger
import WholeSquareFourCubeEisenstein
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! No sum of two nonzero rational cubes equals four times a cube. -/
namespace OMA.SemiMagicCubes.WholeSquareFourCubeDescent

open WholeSquareFourCubeInteger
open WholeSquareFourCubeEisenstein (descent_factors)

/-- The primitive step decreases the absolute value of the third coordinate. -/
theorem primitive_step {a b c : ℤ} (cop : IsCoprime a b) (cn : c≠0)
    (eq : a^3+b^3=4*c^3) :
    ∃ x y z : ℤ, x≠0 ∧ y≠0 ∧ z≠0 ∧ x^3+y^3=4*z^3 ∧ z.natAbs<c.natAbs := by
  obtain ⟨u,v,hs,hn,lt,ha,_⟩ := primitive_factors cop cn eq
  have un : u≠0 := by
    intro e
    have zero : a+b=0 := by simpa [e] using hs
    have h : (4:ℤ)*c^3=0 := by linear_combination (a^2-a*b+b^2)*zero-eq
    exact (mul_ne_zero (by decide) (pow_ne_zero 3 cn)) h
  obtain ⟨A,B,hAB,factors⟩ := descent_factors cop ha hs hn
  obtain ⟨x,y,z,hx,hy,hz,h,le⟩ := smaller_of_factors hAB un factors
  exact ⟨x,y,z,hx,hy,hz,h,le.trans_lt lt⟩

theorem no_four_int {a b c : ℤ} (ha : a≠0) (hb : b≠0) (hc : c≠0) : a^3+b^3≠4*c^3 :=
  no_four_from_step (fun cop _ _ hn eq => primitive_step cop hn eq) ha hb hc

theorem no_four_rat (a b c : ℚ) (ha : a≠0) (hb : b≠0) (hc : c≠0) : a^3+b^3≠4*c^3 :=
  rational_of_integer no_four_int a b c ha hb hc

private theorem no_four_scalar {t z : ℚ} (zn : z≠0) (e : t^3=4*z^3) : False := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have four : padicValRat 2 (4:ℚ)=2 := by decide +kernel
  have v := congrArg (padicValRat 2) e
  rw [padicValRat.mul (by decide) (pow_ne_zero _ zn),padicValRat.pow,padicValRat.pow,four] at v
  omega

/-- The projective rational solutions lie on the single direction with
zero third coordinate. -/
theorem rat_solutions {x y z : ℚ} : x^3+y^3=4*z^3 ↔ z=0 ∧ x= -y := by
  constructor
  · intro h
    have z0 : z=0 := by
      by_contra zn
      by_cases xn : x=0
      · exact no_four_scalar (t:=y) zn (by simpa [xn] using h)
      by_cases yn : y=0
      · exact no_four_scalar (t:=x) zn (by simpa [yn] using h)
      exact no_four_rat x y z xn yn zn h
    refine ⟨z0,(Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective ?_⟩
    rw [z0] at h
    linear_combination h
  · rintro ⟨rfl,rfl⟩
    ring

#print axioms primitive_step
#print axioms no_four_int
#print axioms no_four_rat
#print axioms rat_solutions

end OMA.SemiMagicCubes.WholeSquareFourCubeDescent
