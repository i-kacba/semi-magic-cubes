import WholeSquareMixedCubicBlockFourRatios

/-! Finiteness for four fixed mixed classes on a full complementary block.
The ordinate pairing cover is the written Mordell--Lang input. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicBlockFour

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalFibres
open WholeSquareProjectiveUniform (ShiftFiniteness)
open WholeSquareMixedCubicBlockRatios (I mixed ratio ratio_hit)
open WholeSquareMixedCubicBlockFourRatios

structure Incidence (d x y : Values) : Prop where
  ordinate_ne : ∀ p, y p≠0
  curve : ∀ p, defect x p=d p*(y p)^3
  rankOne : determinant (defect x)

def ordinateRatio (y : Values) : ℚ := y (0,0)*y (1,1)/(y (0,1)*y (1,0))

/-- The constant in the ordinate monomial is fixed by the four coefficients. -/
theorem ordinate_ratio_cube {d x y : Values} (dp : ∀ p, 0<d p) (h : Incidence d x y) :
    (ordinateRatio y)^3=d (0,1)*d (1,0)/(d (0,0)*d (1,1)) := by
  have det := h.rankOne
  unfold determinant at det
  rw [h.curve (0,0),h.curve (1,1),h.curve (0,1),h.curve (1,0)] at det
  unfold ordinateRatio
  rw [div_pow]
  apply (div_eq_div_iff (pow_ne_zero _ (mul_ne_zero (h.ordinate_ne (0,1)) (h.ordinate_ne (1,0))))
    (mul_ne_zero (dp (0,0)).ne' (dp (1,1)).ne')).mpr
  linear_combination det

theorem ordinate_ratio_constant {d x y u v : Values} (dp : ∀ p, 0<d p)
    (h : Incidence d x y) (g : Incidence d u v) : ordinateRatio y=ordinateRatio v := by
  apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  exact (ordinate_ratio_cube dp h).trans (ordinate_ratio_cube dp g).symm

/-- The finite counting step in the written maximal pole-fibre argument. -/
theorem three_quarters_cannot_cover {α : Type*} [DecidableEq α] {S A B C : Finset α}
    (Spos : 0 < S.card) (cover : S ⊆ A ∪ B ∪ C)
    (a : 4*(S ∩ A).card≤S.card) (b : 4*(S ∩ B).card≤S.card) (c : 4*(S ∩ C).card≤S.card) :
    False := by
  have sub : S ⊆ (S ∩ A) ∪ (S ∩ B) ∪ (S ∩ C) := by
    intro x hx
    rcases Finset.mem_union.mp (cover hx) with hxAB|hxC
    · rcases Finset.mem_union.mp hxAB with hxA|hxB
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,hxA⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,hxB⟩))
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,hxC⟩)
  have size := Finset.card_le_card sub
  have sum₁ := Finset.card_union_le ((S ∩ A) ∪ (S ∩ B)) (S ∩ C)
  have sum₂ := Finset.card_union_le (S ∩ A) (S ∩ B)
  omega

structure OrdinateChart where
  mate : Equiv.Perm Four
  fixedValue : Values

def OnChart (chart : OrdinateChart) (x : Values) : Prop :=
  (∀ p, chart.mate (chart.mate p)=p) ∧
  ∀ p, (chart.mate p=p → x p=chart.fixedValue p) ∧
    (chart.mate p≠p → sign (chart.mate p)= -sign p ∧ defect x (chart.mate p)=defect x p)

/-- The written Mordell--Lang, rational isogeny and divisor support argument.
The paired equality is on the oriented defects and the signs are the two
sides of the determinant. -/
def OrdinateCosetPairing : Prop :=
  ∀ d : Values, (∀ p, 0<d p ∧ ¬ ∃ t : ℚ, d p=t^3) →
    ∃ B : Set OrdinateChart, B.Finite ∧
      ∀ x y, Incidence d x y → ∃ chart ∈ B, OnChart chart x

theorem all_fixed {x : Values} {chart : OrdinateChart} (h : OnChart chart x)
    (ne : ∀ p q : Four, sign q= -sign p → defect x p≠defect x q) :
    ∀ p, x p=chart.fixedValue p := by
  intro p
  apply (h.2 p).1
  by_contra e
  obtain ⟨sg,eq⟩ := (h.2 p).2 e
  exact ne p (chart.mate p) sg eq.symm

theorem finite_ratio_menu (geometry : OrdinateCosetPairing) {d : Values}
    (dc : ∀ p, 0<d p ∧ ¬ ∃ t : ℚ, d p=t^3) :
    ∃ T : Set ℚ, T.Finite ∧ ∀ x y, Incidence d x y →
      (∀ p q : Four, sign q= -sign p → defect x p≠defect x q) →
        ∀ p, x p ∈ T := by
  obtain ⟨B,hB,cover⟩ := geometry d dc
  let T := ⋃ chart ∈ B, Set.range chart.fixedValue
  refine ⟨T,hB.biUnion (fun chart _ => Set.finite_range chart.fixedValue),?_⟩
  intro x y inc ne p
  obtain ⟨chart,b,on⟩ := cover x y inc
  exact Set.mem_iUnion₂.mpr ⟨chart,b,p,(all_fixed on ne p).symm⟩

private def fixedSlice (i j : I) (d : Values) : Set (Grid ℤ) :=
  {g ∈ candidates | ∀ p : Four, ∃ z : ℚ, 0<z ∧ mixed g (card i j p)=d p*z^3}

private theorem grid_incidence {i j : I} {d : Values} (dp : ∀ p, 0<d p)
    {g : Grid ℤ} (hg : g ∈ fixedSlice i j d) :
    (∀ p, 0<d p ∧ ¬ ∃ t : ℚ, d p=t^3) ∧ ∃ y, Incidence d (anchored g i j) y := by
  have h (p : Four) := hg.2 p
  have data (p : Four) : (¬ ∃ t : ℚ, d p=t^3) ∧
      ∃ y : ℚ, y≠0 ∧ defect (anchored g i j) p=d p*y^3 := by
    obtain ⟨z,zp,hz⟩ := h p
    exact oriented_defect hg.1.1 i j p (dp p) zp hz
  choose y yn ye using (fun p => (data p).2)
  exact ⟨fun p => ⟨dp p,(data p).1⟩,y,yn,ye,anchored_rank_one hg.1.1 i j⟩

theorem finite_fixed_four_classes (geometry : OrdinateCosetPairing) (curves : FibreFinite)
    (shift : ShiftFiniteness) (i j : I) {d : Values} (dp : ∀ p, 0<d p) :
    (fixedSlice i j d).Finite := by
  by_cases ex : (fixedSlice i j d).Nonempty
  · obtain ⟨g,hg⟩ := ex
    obtain ⟨T,ft,menu⟩ := finite_ratio_menu geometry (grid_incidence dp hg).1
    let V := T ∪ (fun z : ℚ => z⁻¹) '' T
    have fv : V.Finite := ft.union (ft.image _)
    apply (WholeSquareTwoRectangleLines.finite_two_distinct curves shift fv).subset
    intro x hx
    have h := hx.1.1
    obtain ⟨_,y,inc⟩ := grid_incidence dp hx
    have m (p : Four) := menu _ y inc (fun _ _ => anchored_opposite_ne h i j) p
    have hit (p : Four) : ratio x (card i j p) ∈ V := by
      rcases ratio_orientation h i j p with eq|eq
      · exact Or.inl (eq ▸ m p)
      · exact Or.inr ⟨anchored x i j p,m p,eq⟩
    exact ⟨hx.1,card i j (0,0),card i j (1,1),(card_inj i j).ne (by decide),
      ratio_hit h (hit (0,0)),ratio_hit h (hit (1,1))⟩
  · exact Set.finite_empty.subset (fun g hg => (ex ⟨g,hg⟩).elim)

/-- The four cards of any full block suffice. The complementary card is
absent from the hypotheses. -/
theorem finite_four_mixed_classes (geometry : OrdinateCosetPairing) (curves : FibreFinite)
    (shift : ShiftFiniteness) {M : Set ℚ} (fM : M.Finite) (positive : ∀ m ∈ M, 0 < m) :
    {g ∈ candidates | ∃ i j : I, ∃ d : Values, (∀ p, d p∈M) ∧
      ∀ p : Four, ∃ z : ℚ, 0<z ∧ mixed g (card i j p)=d p*z^3}.Finite := by
  let menu : Set Values := {d | ∀ p, d p∈M}
  have fm : menu.Finite := Set.Finite.pi' fun _ => fM
  let charts := ⋃ i : I, ⋃ j : I, ⋃ d ∈ menu, fixedSlice i j d
  have h : charts.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    fm.biUnion fun d hd => finite_fixed_four_classes geometry curves shift i j (fun p => positive _ (hd p))
  apply h.subset
  rintro g ⟨hg,i,j,d,hd,hm⟩
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion₂.mpr ⟨d,hd,hg,hm⟩⟩⟩

#print axioms ordinate_ratio_constant
#print axioms three_quarters_cannot_cover
#print axioms all_fixed
#print axioms finite_ratio_menu
#print axioms finite_four_mixed_classes
#print axioms WholeSquareTwoRectangleLines.finite_two_distinct
end OMA.SemiMagicCubes.WholeSquareMixedCubicBlockFour
