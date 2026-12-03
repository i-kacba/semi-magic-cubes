import Scale133GenusTwoGlobalUnitLocalFrame
import Scale133GenusTwoGlobalUnitLocalLift
import Mathlib.RingTheory.TensorProduct.Basic

/-! The cubic root and elliptic point exist in every base change at every
listed prime, including the full local descent algebra. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitLocal
open CubicUnits CubicUnitData Scale133Local Polynomial
noncomputable section

def AffineAt (R : Type) [Field R] [CharZero R] (x : R) : Prop :=
  (∃ y : R, y^2=rhs (k R) x) ∧
  ∀ {A : Type} [CommRing A] (l : R →+* A) (j : K →+* A),
    ∃ w : A, l x-j tK=j (unit.val:K)*w^2

theorem affine_map {R S : Type} [Field R] [CharZero R] [Field S] [CharZero S]
    (e : R →+* S) {x : R} (h : AffineAt R x) : AffineAt S (e x) := by
  obtain ⟨⟨y,hy⟩,hw⟩ := h
  refine ⟨⟨e y,?_⟩,fun l j => hw (l.comp e) j⟩
  simpa only [rhs,k,map_add,map_sub,map_mul,map_pow,map_natCast,map_ofNat,map_div₀] using congrArg e hy

theorem mapped_table {A : Type} [CommRing A] (j : K →+* A) : Table (j beta) (j gamma) := by
  have t : Table beta gamma := by
    obtain ⟨a,b,c⟩ := table
    norm_num [m] at a b c
    exact ⟨a,b,c⟩
  exact ⟨by simpa only [map_pow,map_sub,map_add,map_mul,map_ofNat] using congrArg j t.1,
    by simpa only [map_pow,map_sub,map_add,map_mul,map_ofNat] using congrArg j t.2.1,
    by simpa only [map_pow,map_sub,map_add,map_mul,map_ofNat] using congrArg j t.2.2⟩

theorem scalar_lift {p : ℕ} [Fact (Nat.Prime p)] (hp : p∣P) (b : O p) :
    ∃ w : O p, w^2=1+4*P*b := by
  let f : (O p)[X] := X^2-C (1+4*P*b)
  have f1 : aeval (1:O p) f= -(4*P*b) := by simp [f]
  have fd : aeval (1:O p) f.derivative=2 := by simp [f]; norm_num
  have cond : ‖aeval (1:O p) f‖<‖aeval (1:O p) f.derivative‖^2 := by
    rw [f1,fd,norm_neg,show (4:O p)=2^2 by norm_num,norm_mul,norm_mul,norm_pow,mul_assoc]
    have h := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one b) (norm_nonneg (P:O p))
    rw [mul_one] at h
    simpa using mul_lt_mul_of_pos_left (h.trans_lt (small_of_dvd P hp)) (sq_pos_of_pos (norm_pos_iff.mpr (by norm_num : (2:O p)≠0)))
  obtain ⟨w,hw,_⟩ := hensels_lemma cond
  exact ⟨w,sub_eq_zero.mp (by simpa [f] using hw)⟩

theorem abscissa_rat {R : Type} [Field R] [CharZero R] : algebraMap ℚ R (abscissa ℚ)=abscissa R := by
  simp only [abscissa,map_div₀,map_pow,map_ofNat,map_intCast]

theorem local_affine {p : ℕ} [Fact (Nat.Prime p)] (hp : p∣P) :
    AffineAt ℚ_[p] (abscissa ℚ_[p]) := by
  let q := algebraMap (O p) ℚ_[p]
  obtain ⟨s,hs⟩ := scalar_lift hp (scalarResidual:O p)
  have hsq := congrArg q hs
  simp only [map_pow,map_add,map_one,map_mul,map_ofNat,map_intCast,map_natCast] at hsq
  refine ⟨⟨amplitude ℚ_[p]*q s,?_⟩,?_⟩
  · rw [mul_pow,hsq,rhs_frame]
  let d : Vec (O p) := ![(residual.x:O p),(residual.y:O p),(residual.z:O p)]
  obtain ⟨z,hz⟩ := simultaneous_root P hp d
  intro A _ l j
  let h := l.comp q
  have ed : val3 h (j beta) (j gamma) d=j (value residual) := by
    change h (residual.x:O p)+h (residual.y:O p)*j beta+h (residual.z:O p)*j gamma=_
    simp only [value,map_add,map_mul,map_intCast]
  have root := hz h (j beta) (j gamma) (mapped_table j)
  rw [ed] at root
  have xeq : j (abscissa K)=l (abscissa ℚ_[p]) := by
    have e : j.comp (algebraMap ℚ K)=l.comp (algebraMap ℚ ℚ_[p]) := Subsingleton.elim _ _
    simpa only [RingHom.comp_apply,abscissa_rat] using DFunLike.congr_fun e (abscissa ℚ)
  have fr := congrArg j unit_frame
  simp only [map_sub,map_mul,map_add,map_one,map_natCast,map_ofNat,map_pow,xeq] at fr
  refine ⟨j amplitudeK*(1+2*P*val3 h (j beta) (j gamma) z),?_⟩
  rw [mul_pow,root,fr]
  ring

open scoped TensorProduct in
theorem tensor_affine {R : Type} [Field R] [CharZero R] [Algebra F R] {x : R} (h : AffineAt R x) :
    ∃ (y : R) (w : R ⊗[F] L), y^2=rhs (k R) x ∧
      algebraMap R _ x-(Algebra.TensorProduct.includeRight : L →ₐ[F] R ⊗[F] L) θ=
      Algebra.TensorProduct.includeRight (inc (unit.val:K))*w^2 := by
  let j := (Algebra.TensorProduct.includeRight : L →ₐ[F] R ⊗[F] L).toRingHom.comp inc
  obtain ⟨y,hy⟩ := h.1
  obtain ⟨w,hw⟩ := h.2 (algebraMap R _) j
  refine ⟨y,w,hy,?_⟩
  simpa only [j,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,inc_root] using hw

open scoped TensorProduct in
theorem all_base_places {p : ℕ} [Fact (Nat.Prime p)]
    (hp : p∈({2,3,7,13,31,37,61,67,151,631} : Finset ℕ))
    {R : Type} [Field R] [CharZero R] [Algebra F R] (e : ℚ_[p] →+* R) :
    ∃ (y : R) (w : R ⊗[F] L), y^2=rhs (k R) (abscissa R) ∧
      algebraMap R _ (abscissa R)-(Algebra.TensorProduct.includeRight : L →ₐ[F] R ⊗[F] L) θ=
      Algebra.TensorProduct.includeRight (inc (unit.val:K))*w^2 := by
  rw [←primes] at hp
  have h := affine_map e (local_affine (Nat.dvd_of_mem_primeFactors hp))
  have eq : e (abscissa ℚ_[p])=abscissa R := by simp only [abscissa,map_div₀,map_pow,map_ofNat,map_intCast]
  exact tensor_affine (eq ▸ h)

#print axioms AffineAt
#print axioms affine_map
#print axioms mapped_table
#print axioms scalar_lift
#print axioms abscissa_rat
#print axioms local_affine
#print axioms tensor_affine
#print axioms all_base_places

end
end OMA.SemiMagicCubes.Scale133Global.UnitLocal
