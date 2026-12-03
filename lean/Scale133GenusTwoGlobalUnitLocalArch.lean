import Scale133GenusTwoGlobalUnitLocalFinite
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Simultaneous real and complex roots in the whole archimedean descent algebra. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitLocal
open CubicUnits UnitBound NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped TensorProduct
noncomputable section

def mixHom : (ℝ ⊗[ℚ] K) →ₐ[ℝ] mixedSpace K :=
  AlgHom.liftEquiv ℚ ℝ K _ (mixedEmbedding K).toRatAlgHom

theorem mix_bijective : Function.Bijective mixHom := by
  let B := (integralBasis K).baseChange ℝ
  let e := B.equiv (latticeBasis K) (Equiv.refl _)
  have he : mixHom.toLinearMap=e.toLinearMap := by
    apply B.ext
    intro i
    rw [LinearEquiv.coe_coe,Module.Basis.equiv_apply]
    simp only [B,Module.Basis.baseChange_apply,mixHom,AlgHom.toLinearMap_apply,
      AlgHom.liftEquiv_tmul,one_smul,latticeBasis_apply,Equiv.refl_apply]
    rfl
  change Function.Bijective mixHom.toLinearMap
  rw [he]
  exact e.bijective

theorem cubic_positive (j : K →+* ℝ) : 0<j (unit.val:K) := by
  classical
  have n : 0<Fintype.card {w : InfinitePlace L // IsReal w} := by
    change 0<nrRealPlaces L
    rw [signatures.2.1]; decide
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp n
  let a := embedding_of_isReal w.2
  have pos := RealPlace.norm_square_positive a (fieldUnit L (intoL unit)) ⟨1,by
    change Algebra.norm F (inc (unit.val:K))=(1:F)^2
    rw [norm_unit,one_pow]⟩
  rw [real_unique j (a.comp inc)]
  exact pos

theorem tensor_real_root : ∃ w : ℝ ⊗[ℚ] K, w^2=
    (Algebra.TensorProduct.includeRight : K →ₐ[ℚ] ℝ ⊗[ℚ] K) (unit.val:K) := by
  let a := mixedEmbedding K (unit.val:K)
  choose c hc using (fun i : {w : InfinitePlace K // IsComplex w} =>
    IsAlgClosed.exists_pow_nat_eq (a.2 i) (by decide : 0<2))
  let v : mixedSpace K := (fun i => Real.sqrt (a.1 i),c)
  have eq : v^2=a := by
    apply Prod.ext
    · funext i
      exact Real.sq_sqrt (cubic_positive (embedding_of_isReal i.2)).le
    · funext i; exact hc i
  obtain ⟨w,hw⟩ := mix_bijective.2 v
  refine ⟨w,mix_bijective.1 ?_⟩
  rw [map_pow,hw,eq]
  change a=mixHom (1 ⊗ₜ[ℚ] (unit.val:K))
  simp [mixHom,a]

theorem real_affine : AffineAt ℝ 0 := by
  obtain ⟨w,hw⟩ := tensor_real_root
  refine ⟨⟨k ℝ,by simp [Scale133Local.rhs]⟩,?_⟩
  intro A _ l j
  let : Algebra ℝ A := l.toAlgebra
  let : Algebra ℚ A := (l.comp (algebraMap ℚ ℝ)).toAlgebra
  let : IsScalarTower ℚ ℝ A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a : K →ₐ[ℚ] A := ⟨j,fun r =>
    DFunLike.congr_fun (Subsingleton.elim (j.comp (algebraMap ℚ K)) (algebraMap ℚ A)) r⟩
  let φ := AlgHom.liftEquiv ℚ ℝ K A a
  have eq : (φ w)^2=j (unit.val:K) := by
    rw [←map_pow,hw]
    change φ (1 ⊗ₜ[ℚ] (unit.val:K))=_
    rw [AlgHom.liftEquiv_tmul,one_smul]; rfl
  let U := UnitBound.fieldUnit K unit
  have un : j (unit.val:K)*j ((U⁻¹:Kˣ):K)=1 := by rw [←map_mul]; exact (j.map_one ▸ congrArg j U.val_inv)
  have t := congrArg j s_rel.1
  simp only [map_pow,map_neg] at t
  refine ⟨j s*(φ w)*j ((U⁻¹:Kˣ):K),?_⟩
  rw [map_zero,zero_sub,←t,mul_pow,mul_pow,eq]
  linear_combination -(j s)^2*(j (unit.val:K)*j ((U⁻¹:Kˣ):K)+1)*un

theorem arch_places {R : Type} [Field R] [CharZero R] [Algebra F R] (e : ℝ →+* R) :
    ∃ (y : R) (w : R ⊗[F] L), y^2=Scale133Local.rhs (k R) 0 ∧
      -(Algebra.TensorProduct.includeRight : L →ₐ[F] R ⊗[F] L) θ=
      Algebra.TensorProduct.includeRight (inc (unit.val:K))*w^2 := by
  have h := tensor_affine (affine_map e real_affine)
  simpa only [map_zero,zero_sub] using h

#print axioms mixHom
#print axioms mix_bijective
#print axioms cubic_positive
#print axioms tensor_real_root
#print axioms real_affine
#print axioms arch_places

end
end OMA.SemiMagicCubes.Scale133Global.UnitLocal
