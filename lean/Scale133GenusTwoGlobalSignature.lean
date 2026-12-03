import Scale133GenusTwoGlobalQuadrics
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! The signatures and ordinary unit ranks in the scale-133 cubic tower. -/

namespace OMA.SemiMagicCubes.Scale133Global.UnitBound

open Scale133Local NumberField NumberField.InfinitePlace

noncomputable section

instance numberFieldL : NumberField L where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  to_finiteDimensional := Module.finite_of_finrank_pos (by rw [cubic_absolute_degree]; decide)

theorem base_real_unique (f g : F →+* ℝ) : f=g := by
  apply AdjoinRoot.ringHom_ext (Subsingleton.elim _ _)
  apply (Odd.strictMono_pow (by decide : Odd 3)).injective
  have a := congrArg f radicand
  have b := congrArg g radicand
  simp only [map_pow,map_ofNat] at a b
  exact a.trans b.symm

theorem real_root_unique {x t : ℝ} (ht : rhs (k ℝ) t=0) (hx : rhs (k ℝ) x=0) : x=t := by
  by_contra ne
  let c := k ℝ
  have e : (x-t)*(x^2+(t+9)*x+t*(t+9)-6*c)=0 := by
    dsimp only [c,rhs] at *
    linear_combination hx-ht
  have h := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
  have q : (2*x+t+9)^2=81+24*c-18*t-3*t^2 := by linear_combination 4*h
  have d : (3*t^2+18*t-6*c)^2*(81+24*c-18*t-3*t^2)= -27*c^3*(c+4) := by
    change t^3+9*t^2-6*c*t+c^2=0 at ht
    linear_combination (-27*t^3-243*t^2+162*c*t+27*c^2+972*c+2916)*ht
  rw [←q,←mul_pow] at d
  have neg : -27*c^3*(c+4)<0 := by norm_num [c,k,N,D]
  exact (not_lt_of_ge (sq_nonneg _)) (d.trans_lt neg)

theorem field_real_unique (f g : L →+* ℝ) : f=g := by
  apply AdjoinRoot.ringHom_ext (base_real_unique _ _)
  have root (j : L →+* ℝ) : rhs (k ℝ) (j θ)=0 := by
    simpa only [rhs,k,map_add,map_sub,map_mul,map_pow,map_div₀,map_ofNat,map_natCast,map_zero]
      using congrArg j theta_equation
  exact real_root_unique (root g) (root f)

theorem one_real {K : Type*} [Field K] [NumberField K] (odd : Odd (Module.finrank ℚ K))
    (unique : ∀ f g : K →+* ℝ, f=g) : nrRealPlaces K=1 := by
  classical
  have : Subsingleton {w : InfinitePlace K // IsReal w} := ⟨by
    intro w v
    apply Subtype.ext
    apply InfinitePlace.ext
    intro x
    rw [←norm_embedding_of_isReal w.2,←norm_embedding_of_isReal v.2,unique (embedding_of_isReal w.2) (embedding_of_isReal v.2)]⟩
  have le : nrRealPlaces K≤1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have pos := nrRealPlaces_pos_of_odd_finrank odd
  omega

theorem signatures : (nrRealPlaces F=1 ∧ nrComplexPlaces F=1) ∧
    (nrRealPlaces L=1 ∧ nrComplexPlaces L=4) := by
  have f := one_real (K:=F) (by rw [degree_field]; decide) base_real_unique
  have l := one_real (K:=L) (by rw [cubic_absolute_degree]; decide) field_real_unique
  have hf := card_add_two_mul_card_eq_rank F
  have hl := card_add_two_mul_card_eq_rank L
  rw [degree_field] at hf
  rw [cubic_absolute_degree] at hl
  omega

theorem unit_ranks : NumberField.Units.rank F=1 ∧ NumberField.Units.rank L=4 := by
  simp only [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,
    signatures.1.1,signatures.1.2,signatures.2.1,signatures.2.2]
  decide

#print axioms numberFieldL
#print axioms base_real_unique
#print axioms real_root_unique
#print axioms field_real_unique
#print axioms one_real
#print axioms signatures
#print axioms unit_ranks

end
end OMA.SemiMagicCubes.Scale133Global.UnitBound
