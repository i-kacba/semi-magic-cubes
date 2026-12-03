import WholeSquareHessePhaseResultant

/-! What remains of the phase resultant after replacing the six-gap
product by the intrinsic invariant of the primitive scores. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedPhaseInvariant

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareHessePhaseResultant
open WholeSquareProjectiveTransversalFiniteness (transversalContent)

def invariant {R : Type*} [CommRing R] (a b : I → R) : R :=
  sym2 (fun i => (a i)^3)-sym2 (fun i => (b i)^3)

theorem invariant_factor {R : Type*} [CommRing R] (a b : I → R)
    (prod : prod3 a=prod3 b) (cube : sum3 (fun i => (a i)^3)=sum3 (fun i => (b i)^3)) :
    invariant a b =
      (sym2 a-sym2 b)*WholeSquareHessePhaseResultant.norm (sym2 a) (sym2 b) -
        prod3 a*(sum3 a-sum3 b)*WholeSquareHessePhaseResultant.norm (sum3 a) (sum3 b) := by
  have h := hesse_elimination a b prod cube
  have pairCubes (c : I→R) :
      sym2 (fun i => (c i)^3)=(sym2 c)^3-3*sym2 c*sum3 c*prod3 c+3*(prod3 c)^2 := by
    unfold sym2 sum3 prod3
    ring
  unfold invariant
  rw [pairCubes a,pairCubes b,←prod]
  unfold WholeSquareHessePhaseResultant.norm at h ⊢
  linear_combination prod3 a*h

private theorem scale_norm {R : Type*} [CommRing R] (g e f : R) :
    WholeSquareHessePhaseResultant.norm (g*e) (g*f)=g^2*WholeSquareHessePhaseResultant.norm e f := by unfold WholeSquareHessePhaseResultant.norm; ring

private theorem coprime_right {e f : ℤ} (co : IsCoprime e f) :
    IsCoprime (WholeSquareHessePhaseResultant.norm e f) f := by
  have h : WholeSquareHessePhaseResultant.norm f e=WholeSquareHessePhaseResultant.norm e f := by unfold WholeSquareHessePhaseResultant.norm; ring
  rw [←h]
  exact (norm_coprime_left co.symm).symm

/-- After taking out the gcd of the two parity sums, the phase norm
also divides the linear relation between the two pair sums. -/
theorem norm_dvd_pair_relation {e f s u v : ℤ} (sn : s≠0)
    (balance : (s*e-s*f)*WholeSquareHessePhaseResultant.norm (s*e) (s*f)=3*((s*e)*u-(s*f)*v)) :
    WholeSquareHessePhaseResultant.norm e f ∣ e*u-f*v := by
  have h : s^2*(e-f)*WholeSquareHessePhaseResultant.norm e f=3*(e*u-f*v) := by
    rw [scale_norm] at balance
    apply mul_left_cancel₀ sn
    linear_combination balance
  have prime : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp (by decide)
  by_cases t : (3:ℤ)∣WholeSquareHessePhaseResultant.norm e f
  · have eq : (e-f)^2=WholeSquareHessePhaseResultant.norm e f-3*e*f := by unfold WholeSquareHessePhaseResultant.norm; ring
    have d : (3:ℤ)∣e-f := by
      apply prime.dvd_of_dvd_pow (n:=2)
      rw [eq]
      exact dvd_sub t (dvd_mul_of_dvd_left (dvd_mul_right (3:ℤ) e) f)
    obtain ⟨k,hk⟩ := d
    refine ⟨s^2*k,?_⟩
    rw [hk] at h
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination -h
  · exact (prime.coprime_iff_not_dvd.mpr t).symm.dvd_of_dvd_mul_left
      ⟨s^2*(e-f),by rw [←h]; ring⟩

theorem norm_dvd_pair_norm {e f u v : ℤ} (co : IsCoprime e f)
    (rel : WholeSquareHessePhaseResultant.norm e f∣e*u-f*v) : WholeSquareHessePhaseResultant.norm e f∣WholeSquareHessePhaseResultant.norm u v := by
  have eq : f^2*WholeSquareHessePhaseResultant.norm u v=WholeSquareHessePhaseResultant.norm e f*u^2-(e*u-f*v)*((f+e)*u+f*v) := by
    unfold WholeSquareHessePhaseResultant.norm
    ring
  have h : WholeSquareHessePhaseResultant.norm e f∣f^2*WholeSquareHessePhaseResultant.norm u v := by
    rw [eq]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left rel _)
  exact ((coprime_right co).pow_right (n:=2)).dvd_of_dvd_mul_left h

/-- The factor, including its ramified part, already divides the
intrinsic invariant on the six-score variety. -/
theorem norm_dvd_invariant {a b : I → ℤ} (prod : prod3 a=prod3 b)
    (cube : sum3 (fun i => (a i)^3)=sum3 (fun i => (b i)^3)) {s e f : ℤ}
    (sn : s≠0) (co : IsCoprime e f) (E : sum3 a=s*e) (F : sum3 b=s*f) :
    WholeSquareHessePhaseResultant.norm e f∣invariant a b := by
  have rel := hesse_elimination a b prod cube
  rw [E,F] at rel
  obtain ⟨t,ht⟩ := norm_dvd_pair_norm co (norm_dvd_pair_relation sn rel)
  refine ⟨(sym2 a-sym2 b)*t-prod3 a*(s*e-s*f)*s^2,?_⟩
  rw [invariant_factor a b prod cube,E,F,scale_norm,ht]
  ring

theorem grid_substitution {g : Grid ℤ} (hg : g∈candidates) {s e f : ℤ}
    (sn : s≠0) (co : IsCoprime e f)
    (E : sum3 (evenScore g)=s*e) (F : sum3 (oddScore g)=s*f)
    (axial : SixGaps.gapProduct g=(transversalContent g:ℤ)^6*
      invariant (evenScore g) (oddScore g)) :
    WholeSquareHessePhaseResultant.norm e f∣invariant (evenScore g) (oddScore g) ∧
      (transversalContent g:ℤ)^4*WholeSquareHessePhaseResultant.norm e f∣(3*f)^2*SixGaps.gapProduct g := by
  obtain ⟨prod,cube⟩ := grid_equations hg
  have dv := norm_dvd_invariant prod cube sn co E F
  refine ⟨dv,?_⟩
  obtain ⟨m,hm⟩ := dv
  refine ⟨(3*f)^2*(transversalContent g:ℤ)^2*m,?_⟩
  rw [axial,hm]
  ring

/-- All six choices give the same total, and a common shift in the
nine mixed exponents is invisible in that total modulo three. -/
theorem transversal_shift (v h : I→ZMod 3) (σ : Equiv.Perm I) (t : ZMod 3) :
    (∑ i : I, (v i+h (σ i)+t)) = (∑ i : I, v i)+(∑ j : I, h j) := by
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp σ]
  simp [Finset.sum_const,show (3:ZMod 3)=0 by decide]

/-- Passing all three cells in a given row is equivalent to passing
one cell and the two contrasts within the horizontal axis. -/
theorem row_anchor (v h : I→ZMod 3) (i j₀ : I) :
    (∀ j, v i+h j=0) ↔ (v i+h j₀=0 ∧ ∀ j, h j=h j₀) := by
  constructor
  · intro p
    exact ⟨p j₀,fun j => add_left_cancel ((p j).trans (p j₀).symm)⟩
  · rintro ⟨p,hp⟩ j
    rw [hp]
    exact p

open WholeSquareFaceNormCofactor (cof diag anti faceNorm)
open WholeSquareFaceNormJoint (omitted)
open WholeSquareCubicSlopeDet (next_zero next_one next_two prev_zero prev_one prev_two)
open WholeSquareCanonicalPrimitive (transProd)

/-- The projective score comparison has the same cubic class as the
product of the two opposite physical gaps, with its cyclic sign. -/
theorem mixed_comparison {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    (oddScore g (j+i):ℚ)^3-(evenScore g (j-i):ℚ)^3 =
      ((g i j:ℚ)/(transversalContent g:ℚ))^3*(omitted g i j:ℚ) := by
  have pair : transProd g (evenPerm (j-i))=g i j*diag g i j ∧
      transProd g (oddPerm (j+i))=g i j*anti g i j := by
    rcases WholeSquareCubicSlopeDet.three_cases i with rfl|rfl|rfl <;>
      rcases WholeSquareCubicSlopeDet.three_cases j with rfl|rfl|rfl <;>
      simp only [diag,anti,next_zero,next_one,next_two,prev_zero,prev_one,prev_two]
    all_goals constructor
    all_goals first
      | change g 0 0*g 1 1*g 2 2 = _; ac_rfl
      | change g 0 1*g 1 2*g 2 0 = _; ac_rfl
      | change g 0 2*g 1 0*g 2 1 = _; ac_rfl
      | change g 0 0*g 1 2*g 2 1 = _; ac_rfl
      | change g 0 1*g 1 0*g 2 2 = _; ac_rfl
      | change g 0 2*g 1 1*g 2 0 = _; ac_rfl
  have scale (σ : WholeSquareProjectiveTransversalFiniteness.Perm) :
      (transversalContent g:ℤ)*WholeSquareProjectiveTransversalFiniteness.projectiveCoordinate g σ =
        transProd g σ := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (WholeSquareProjectiveTransversalFiniteness.content_dvd g σ)
  have e : (transversalContent g:ℤ)*evenScore g (j-i)=g i j*diag g i j :=
    (scale _).trans pair.1
  have o : (transversalContent g:ℤ)*oddScore g (j+i)=g i j*anti g i j :=
    (scale _).trans pair.2
  have face : (anti g i j)^3-(diag g i j)^3=omitted g i j := by
    have h := WholeSquareFaceNormCofactor.cof_norm hg.1 i j
    unfold omitted
    unfold cof faceNorm WholeSquareUncreditedGapNorm.quad at h
    linear_combination -h
  have scaled : (transversalContent g:ℤ)^3*((oddScore g (j+i))^3-(evenScore g (j-i))^3)=
      (g i j)^3*omitted g i j := by
    calc
      _ = ((transversalContent g:ℤ)*oddScore g (j+i))^3 -
          ((transversalContent g:ℤ)*evenScore g (j-i))^3 := by ring
      _ = _ := by
        rw [o,e,mul_pow,mul_pow,←mul_sub,face]
  have nz : (transversalContent g:ℚ)≠0 := by
    exact_mod_cast (WholeSquareProjectiveTransversalFiniteness.content_pos hg.1.2.1).ne'
  field_simp [nz]
  rw [mul_comm]
  exact_mod_cast scaled

#print axioms invariant_factor
#print axioms norm_dvd_pair_relation
#print axioms norm_dvd_pair_norm
#print axioms norm_dvd_invariant
#print axioms grid_substitution
#print axioms transversal_shift
#print axioms row_anchor
#print axioms mixed_comparison

end OMA.SemiMagicCubes.WholeSquareMixedPhaseInvariant
