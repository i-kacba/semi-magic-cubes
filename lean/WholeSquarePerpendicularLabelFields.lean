import WholeSquareLineDifference
import WholeSquarePellRectangle
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! The fields of the paired labels and the obstruction from four
independent gap valuations. -/
namespace OMA.SemiMagicCubes.WholeSquarePerpendicularLabel

open IntermediateField

/-- A nonzero rational factor on each abscissa and rational ordinates
leave the compositum exactly equal to the radical field. -/
theorem coordinate_fields {F I : Type*} [Field F] [Algebra ℚ F]
    (u : I → F) (a b : I → ℚ) (nz : ∀ i, a i ≠ 0) :
    adjoin ℚ (Set.range (fun i => algebraMap ℚ F (a i)*u i) ∪
      Set.range (fun i => algebraMap ℚ F (b i))) =
      adjoin ℚ (Set.range u) := by
  apply le_antisymm <;> apply adjoin_le_iff.mpr
  · rintro x (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact (adjoin ℚ (Set.range u)).mul_mem
        ((adjoin ℚ (Set.range u)).algebraMap_mem _) (mem_adjoin_of_mem ℚ ⟨i,rfl⟩)
    · exact (adjoin ℚ (Set.range u)).algebraMap_mem _
  · rintro x ⟨i,rfl⟩
    let L := adjoin ℚ (Set.range (fun i => algebraMap ℚ F (a i)*u i) ∪
      Set.range (fun i => algebraMap ℚ F (b i)))
    have ac : algebraMap ℚ F (a i) ≠ 0 := (map_ne_zero (algebraMap ℚ F)).mpr (nz i)
    have m : algebraMap ℚ F (a i)*u i ∈ L := mem_adjoin_of_mem ℚ (Or.inl ⟨i,rfl⟩)
    have w := L.div_mem m (L.algebraMap_mem (a i))
    change u i ∈ L
    simpa only [mul_comm (algebraMap ℚ F (a i)),mul_div_cancel_right₀ _ ac] using w

/-- A normalized Mordell abscissa of a rational affine gap label
generates its cube-root field. -/
theorem normalized_label_fields {F : Type*} [Field F] [Algebra ℚ F]
    (u : F) {x y : ℚ} (ne : y ≠ x) :
    adjoin ℚ (({algebraMap ℚ F (12/(y-x))*u} : Set F) ∪
      {algebraMap ℚ F (36*(y+x)/(y-x))}) = adjoin ℚ ({u} : Set F) := by
  let a : Unit → ℚ := fun _ => 12/(y-x)
  let b : Unit → ℚ := fun _ => 36*(y+x)/(y-x)
  have he := coordinate_fields (fun _ : Unit => u) a b
    (fun _ => div_ne_zero (by decide) (sub_ne_zero.mpr ne))
  simpa only [a,b,Set.range_const] using he

/-- The arithmetic consequence of the valuation matrix of four distinct
gap divisors. Written additively, the relation is a product being a cube. -/
theorem gap_valuations_independent {G : Type*} [AddCommGroup G]
    (v : Fin 4 → G →+ ℤ) (x : Fin 4 → G)
    (diag : ∀ i j, v i (x j)=if i=j then 1 else 0)
    {e : Fin 4 → ℤ} {c : G} (h : ∑ j, e j • x j = (3:ℤ) • c) :
    ∀ i, (3:ℤ) ∣ e i := by
  intro i
  have hh := congrArg (v i) h
  simp only [map_sum,map_zsmul,zsmul_eq_mul,diag,mul_ite,mul_one,mul_zero] at hh
  exact ⟨v i c,by simpa using hh⟩

/-- External effective integral-point bound for the fixed-shift cubic
arising from a horizontal step of nine. -/
abbrev PellCubicCap :=
  ∀ c : ℤ, 0 < c → ∃ B : ℤ, ∀ x w : ℤ,
    4*c*x^3=27*w^2+729 → c*x^3 ≤ B

theorem pell_gap_formula (n : ℕ) :
    4*WholeSquarePellRectangle.horizontal n=
      27*(2*WholeSquarePellRectangle.a n+9)^2+729 := by
  unfold WholeSquarePellRectangle.horizontal
  ring

/-- Genuine positive primitive cube rectangles escape any finite list of
integral representatives of the horizontal gap cube class. -/
theorem pell_gap_class_escape (cap : PellCubicCap) {S : Set ℤ} (fin : S.Finite) :
    ∃ n : ℕ, ¬ ∃ c ∈ S, ∃ u : ℤ, 0 < u ∧ WholeSquarePellRectangle.horizontal n=c*u^3 := by
  classical
  have each (c : ℤ) : ∃ B : ℤ, ∀ n : ℕ, ∀ u : ℤ, 0 < u →
      WholeSquarePellRectangle.horizontal n=c*u^3 → WholeSquarePellRectangle.horizontal n ≤ B := by
    by_cases cp : 0 < c
    · obtain ⟨B,hB⟩ := cap c cp
      refine ⟨B,?_⟩
      intro n u _ e
      rw [e]
      have eq := pell_gap_formula n
      rw [e] at eq
      exact hB u (2*WholeSquarePellRectangle.a n+9) (by simpa only [mul_assoc] using eq)
    · refine ⟨0,?_⟩
      intro n u up e
      rw [e]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt cp) (pow_nonneg up.le _)
  choose B hB using each
  obtain ⟨M,hM⟩ := (fin.image B).bddAbove
  obtain ⟨n,hn⟩ := WholeSquarePellRectangle.unbounded_gaps M
  refine ⟨n,?_⟩
  rintro ⟨c,hc,u,up,e⟩
  exact ((lt_min_iff.mp hn).1).not_ge ((hB c n u up e).trans (hM ⟨c,hc,rfl⟩))

#print axioms coordinate_fields
#print axioms normalized_label_fields
#print axioms gap_valuations_independent
#print axioms pell_gap_formula
#print axioms pell_gap_class_escape
end OMA.SemiMagicCubes.WholeSquarePerpendicularLabel
