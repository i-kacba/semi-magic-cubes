import WholeSquareSexticDivisorLog
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Common Kummer character of the two axes and the push-pull on their
rational Jacobian groups. The geometric covering statements are in the note. -/
namespace OMA.SemiMagicCubes.WholeSquareBiaxialCharacterFiber
open IntermediateField
open scoped IntermediateField BigOperators
abbrev I := Fin 3

/-- In a common translation coordinate, row weights are x_i c_j and
column weights are r_i y_j. Their intersection is the outer product line. -/
theorem character_intersection {F : Type*} [Field F] {r c x y : I → F}
    (r0 : r 0≠0) (c0 : c 0≠0) :
    (∀ i j, x i*c j=r i*y j) ↔ ∃ k, (∀ i, x i=k*r i) ∧ (∀ j, y j=k*c j) := by
  constructor
  · intro h
    let k := x 0/r 0
    have right (j : I) : y j=k*c j := by
      dsimp [k]; field_simp [r0]; linear_combination -(h 0 j)
    refine ⟨k,?_,right⟩
    intro i
    apply mul_right_cancel₀ c0
    rw [h,right]; ring
  · rintro ⟨k,L,R⟩ i j
    rw [L,R]; ring

/-- The multiplicative identity uses actual roots, including the missing cell. -/
theorem character_product {F : Type*} [CommGroup F] (x : I → I → F) (r c : I → ℤ) :
    (∏ i, (∏ j, (x i j)^(c j))^(r i))=(∏ j, (∏ i, (x i j)^(r i))^(c j)) := by
  simp only [Fin.prod_univ_three, mul_zpow, ← zpow_mul]
  simp only [Int.mul_comm (c _) (r _)]
  ac_rfl

/-- At the perimeter the common coordinate is a rational unit times
the missing root or its reciprocal. Its field of definition is exactly that root field. -/
theorem missing_field {q : ℚ} (qn : q≠0) (e : ℝ) (reverse : Bool) :
    ℚ⟮(q:ℝ)*(if reverse then e⁻¹ else e)⟯=ℚ⟮e⟯ := by
  let z := (q:ℝ)*(if reverse then e⁻¹ else e)
  have qc (L : IntermediateField ℚ ℝ) : (q:ℝ)∈L := L.algebraMap_mem q
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr
    apply mul_mem (qc _)
    split <;> first | exact inv_mem (mem_adjoin_simple_self ℚ _) | exact mem_adjoin_simple_self ℚ _
  · apply adjoin_simple_le_iff.mpr
    have zz : z∈ℚ⟮z⟯ := mem_adjoin_simple_self ℚ _
    have qr : (q:ℝ)≠0 := by exact_mod_cast qn
    have t : (if reverse then e⁻¹ else e)∈ℚ⟮z⟯ := by
      have := div_mem zz (qc ℚ⟮z⟯)
      simpa only [z,mul_div_cancel_left₀ _ qr] using this
    cases reverse <;> simpa [z] using t

/-- For distinct cubic characters the character-kernel of one translates
the other by its full cyclic deck group, whose norm on its Jacobian vanishes. -/
theorem cross_norm {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (m : A →+ B) (s : B →+ B) (fixed : ∀ x, s (m x)=m x)
    (traceZero : ∀ x, x+s x+s (s x)=0) (divide : ∀ x : A, ∃ y : A, (3:ℕ) • y=x) : ∀ x, m x=0 := by
  intro x
  obtain ⟨y,hy⟩ := divide x
  rw [←hy,map_nsmul,three_nsmul]
  simpa only [fixed,add_assoc] using traceZero (m y)

section Norm
variable {A : Type*} [AddCommGroup A] {ι : Type*} [Fintype ι]
variable {B : ι → Type*} [∀ i, AddCommGroup (B i)]

/-- Diagonal push-pull of degree N gives an integral section up to N on
all rational-point groups, without any rank or saturation hypothesis. -/
theorem simultaneous_norm (push : ∀ i, A →+ B i) (pull : ∀ i, B i →+ A)
    (N : ℕ) (diag : ∀ i z, push i (pull i z)=N • z)
    (off : ∀ i j, i≠j → ∀ z, push i (pull j z)=0) (z : ∀ i, B i) :
    ∃ D : A, ∀ i, push i D=N • z i := by
  refine ⟨∑ j, pull j (z j),fun i => ?_⟩
  rw [map_sum,Finset.sum_eq_single i,diag]
  · intro j _ ji
    exact off i j ji.symm _
  · simp

/-- Distinct character norms separate simultaneous marks modulo torsion.
The target can for instance be the free quotient of a Jacobian over a
splitting field. -/
theorem norm_independent (T : ι → A →+ A) (P : ι → A) (N : ℕ)
    (diag : ∀ i, T i (P i)=N • P i)
    (off : ∀ i j, i≠j → T i (P j)=0)
    (infOrder : ∀ i (a : ℤ), a • (N • P i)=0 → a=0)
    (v : ι → ℤ) (rel : ∑ j,v j • P j=0) : ∀ i, v i=0 := by
  intro i
  apply infOrder i
  have e := congrArg (T i) rel
  rw [map_sum,map_zero,Finset.sum_eq_single i,map_zsmul,diag] at e
  · exact e
  · intro j _ ji
    rw [map_zsmul,off i j ji.symm,zsmul_zero]
  · simp

end Norm

/-- The same global divisor pushes to the common character from either
tower. Conversely the matched ambient pair lifts after multiplication by n². -/
theorem matched_norm {D H V C : Type*} [AddCommGroup D] [AddCommGroup H]
    [AddCommGroup V] [AddCommGroup C]
    (p : D →+ H) (q : D →+ V) (a : H →+ C) (b : V →+ C)
    (P : H →+ D) (Q : V →+ D) (A : C →+ H) (B : C →+ V)
    (n : ℕ) (pp : ∀ x, p (P x)=n • x) (qq : ∀ y, q (Q y)=n • y)
    (pq : ∀ y, p (Q y)=A (b y)) (qp : ∀ x, q (P x)=B (a x))
    (base : ∀ z, P (A z)=Q (B z)) {x : H} {y : V} (matchBase : a x=b y) :
    ∃ d : D, p d=(n*n) • x ∧ q d=(n*n) • y := by
  refine ⟨n • (P x+Q y)-P (A (a x)),?_,?_⟩
  · simp only [map_sub,map_nsmul,map_add,pp,pq,←matchBase,nsmul_add,mul_nsmul]
    abel
  · rw [base]
    simp only [map_sub,map_nsmul,map_add,qp,qq,matchBase,nsmul_add,mul_nsmul]
    abel

#print axioms character_intersection
#print axioms character_product
#print axioms missing_field
#print axioms cross_norm
#print axioms simultaneous_norm
#print axioms matched_norm
#print axioms norm_independent

end OMA.SemiMagicCubes.WholeSquareBiaxialCharacterFiber
