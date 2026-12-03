import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic

/-! A degree-one 5-adic place for the pure cubic, and a 5-adic obstruction
to the H1 two-division polynomial. -/

namespace OMA.SemiMagicCubes.Scale133Global

open Polynomial

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev D : ℕ := 152551
abbrev N : ℕ := 4*(8727992-152551)

def k (L : Type*) [Field L] : L := (N:L)/D

theorem cubeRoot5 : ∃ t : ℚ_[5], t^3=152551 := by
  let f : ℤ[X] := X^3-C 152551
  have v : aeval (1 : ℤ_[5]) f= -152550 := by simp only [f,map_sub,map_pow,aeval_X,aeval_C]; norm_num
  have d : aeval (1 : ℤ_[5]) f.derivative=3 := by simp only [f,derivative_X_pow,derivative_C,map_sub,map_mul,map_pow,aeval_X,aeval_C]; norm_num
  have d' : ‖(3:ℤ_[5])‖=1 := PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 3)
  have cond : ‖aeval (1:ℤ_[5]) f‖ < ‖aeval (1:ℤ_[5]) f.derivative‖^2 := by
    rw [v,d,d',one_pow,norm_neg]
    exact PadicInt.norm_natCast_lt_one_iff.mpr (by decide : 5∣152550)
  obtain ⟨z,h,_⟩ := hensels_lemma cond
  have hz : z^3=152551 := by simpa only [f,map_sub,map_pow,aeval_X,aeval_C,map_ofNat,sub_eq_zero] using h
  exact ⟨z,congrArg (algebraMap ℤ_[5] ℚ_[5]) hz⟩

/-- After scaling x by D, the two-division equation is monic and integral. -/
noncomputable def scaledCubic (R : Type*) [CommRing R] : R[X] :=
  X^3+C ((9*D:ℕ):R)*X^2-C ((6*N*D:ℕ):R)*X+C ((N^2*D:ℕ):R)

theorem scaled_monic (R : Type*) [CommRing R] [Nontrivial R] : (scaledCubic R).Monic := by
  unfold scaledCubic
  monicity!

theorem noRoot5 : ∀ a : ZMod 5, a^3+(9*D:ℕ)*a^2-(6*N*D:ℕ)*a+(N^2*D:ℕ)≠0 := by
  decide +kernel

theorem noRootPadic (x : ℚ_[5]) : x^3+9*x^2-6*k ℚ_[5]*x+(k ℚ_[5])^2≠0 := by
  intro e
  let z := (D:ℚ_[5])*x
  have eq : z^3+(9*D:ℕ)*z^2-(6*N*D:ℕ)*z+(N^2*D:ℕ)=0 := by
    dsimp [z,k,D,N] at *
    linear_combination (152551:ℚ_[5])^3 * e
  have integral : IsIntegral ℤ_[5] z := ⟨scaledCubic _,scaled_monic _,by
    change aeval z (scaledCubic ℤ_[5])=0
    simpa only [scaledCubic,map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C,map_natCast] using eq⟩
  obtain ⟨y,hy⟩ := (isIntegrallyClosed_iff ℚ_[5]).mp (inferInstance : IsIntegrallyClosed ℤ_[5]) integral
  have ey : y^3+(9*D:ℕ)*y^2-(6*N*D:ℕ)*y+(N^2*D:ℕ)=0 := by
    apply IsFractionRing.injective ℤ_[5] ℚ_[5]
    simpa only [map_add,map_sub,map_mul,map_pow,map_natCast,map_zero,hy] using eq
  apply noRoot5 (PadicInt.toZMod y)
  simpa only [map_add,map_sub,map_mul,map_pow,map_natCast,map_zero] using congrArg PadicInt.toZMod ey

#print axioms cubeRoot5
#print axioms scaled_monic
#print axioms noRoot5
#print axioms noRootPadic

end OMA.SemiMagicCubes.Scale133Global
