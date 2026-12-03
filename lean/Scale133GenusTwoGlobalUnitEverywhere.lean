import Scale133GenusTwoGlobalUnitCoverPrimes
import Scale133GenusTwoGlobalUnitLocalArch

/-! Local Kummer image of the explicit integral cubic unit, in the full
base-changed algebra of the first quotient. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitLocal
open CubicUnits Scale133Local
open scoped TensorProduct
noncomputable section

def LocalPoint (R : Type) [Field R] [CharZero R] [Algebra F R] : Prop :=
  ∃ (x : ℚ) (y : R) (w : (R ⊗[F] L)ˣ), y≠0 ∧ (curve (k R)).Nonsingular (x:R) y ∧
    algebraMap R _ (x:R)-(Algebra.TensorProduct.includeRight : L →ₐ[F] R ⊗[F] L) θ=
    Algebra.TensorProduct.includeRight (inc (unit.val:K))*(w:R ⊗[F] L)^2

theorem rhs_ne (x : ℚ) {R : Type} [Field R] [CharZero R] : rhs (k R) (x:R)≠0 := by
  have mapped (S : Type) [Field S] [CharZero S] :
      algebraMap ℚ S (rhs (k ℚ) x)=rhs (k S) (x:S) := by
    simp only [rhs,k,map_add,map_sub,map_mul,map_pow,map_div₀,map_ofNat,map_natCast]
    rfl
  intro h
  have hz : rhs (k ℚ) x=0 := (map_eq_zero (algebraMap ℚ R)).mp ((mapped R).trans h)
  exact noRoot (x:F) ((mapped F).symm.trans (hz ▸ map_zero _))

theorem point_of_affine {R : Type} [Field R] [CharZero R] [Algebra F R]
    (x : ℚ) (a : AffineAt R (x:R)) : LocalPoint R := by
  let T := R ⊗[F] L
  let i : L →ₐ[F] T := Algebra.TensorProduct.includeRight
  let j : K →+* T := i.toRingHom.comp inc
  obtain ⟨y,w,hy,hw⟩ := tensor_affine a
  have nz : (x:K)-tK≠0 := by
    intro h
    apply rhs_ne (R:=K) x
    rw [sub_eq_zero.mp h]
    exact tK_eq
  have eq : j ((x:K)-tK)=algebraMap R T (x:R)-i θ := by
    have e := DFunLike.congr_fun
      (Subsingleton.elim (j.comp (algebraMap ℚ K)) ((algebraMap R T).comp (algebraMap ℚ R))) x
    rw [map_sub]
    change j (x:K)-i (inc tK)=_
    rw [inc_root]
    exact congrArg (fun z:T => z-i θ) e
  have unitw : IsUnit w := by
    have h := (isUnit_iff_ne_zero.mpr nz).map j
    rw [eq] at h
    exact (isUnit_pow_iff (by decide : 2≠0)).mp (isUnit_of_mul_isUnit_right (hw ▸ h))
  obtain ⟨W,hW⟩ := unitw
  have yn : y≠0 := fun h => rhs_ne (R:=R) x (hy.symm.trans (by simp [h]))
  refine ⟨x,y,W,yn,(WeierstrassCurve.Affine.nonsingular_iff' ..).mpr ⟨?_,Or.inr ?_⟩,?_⟩
  · apply (WeierstrassCurve.Affine.equation_iff ..).mpr
    simpa [curve,rhs,sub_eq_add_neg,add_assoc] using hy
  · simpa [curve] using mul_ne_zero (show (2:R)≠0 by norm_num) yn
  · rw [hW]; exact hw

theorem finite_everywhere (p : ℕ) [Fact (Nat.Prime p)]
    {R : Type} [Field R] [CharZero R] [Algebra F R] (e : ℚ_[p] →+* R) : LocalPoint R := by
  obtain ⟨x,h⟩ := UnitCover.every_prime p
  apply point_of_affine x
  simpa only [map_ratCast] using affine_map e h

theorem arch_everywhere {R : Type} [Field R] [CharZero R] [Algebra F R]
    (e : ℝ →+* R) : LocalPoint R := by
  apply point_of_affine 0
  simpa only [Rat.cast_zero,map_zero] using affine_map e real_affine

#print axioms LocalPoint
#print axioms rhs_ne
#print axioms point_of_affine
#print axioms finite_everywhere
#print axioms arch_everywhere

end
end OMA.SemiMagicCubes.Scale133Global.UnitLocal
