import WholeSquareInertDoubleLine
import WholeSquareRectangleContentResidual

/-! After the other inert supports are extracted, only the double lines can remain. -/
namespace OMA.SemiMagicCubes.WholeSquareInertDoubleLine

open ResearchClaims WholeSquareMixedVandermonde WholeSquareRectangleContent
open WholeSquareInertFourArms (remaining)
open WholeSquareNonunitPair (ColumnPair)

private theorem pair_witness {p : ℕ} {g : Grid ℤ} {r c l : Fin 3} {extra : Bool}
    (lc : l ≠ c) (mask : ∀ i j, (p : ℤ) ∣ g i j ↔
      (i ≠ r ∧ j = c) ∨ (i = r ∧ j = l ∧ extra = true)) :
    ∃ a b : Equiv.Perm (Fin 3), ColumnPair p g a b := by
  let a := Equiv.swap (2 : Fin 3) r
  let b := Equiv.swap (2 : Fin 3) c
  have ar : a 2 = r := Equiv.swap_apply_left _ _
  have bc : b 2 = c := Equiv.swap_apply_left _ _
  have cn (i : Fin 2) : i.castSucc ≠ (2 : Fin 3) := by fin_cases i <;> decide
  have an (i : Fin 2) : a i.castSucc ≠ r := fun e => cn i
    (a.injective (e.trans ar.symm))
  have bn (i : Fin 2) : b i.castSucc ≠ c := fun e => cn i
    (b.injective (e.trans bc.symm))
  refine ⟨a,b,⟨?_,?_,?_,?_,?_⟩⟩
  · exact (mask _ _).mpr (Or.inl ⟨an 0,bc⟩)
  · exact (mask _ _).mpr (Or.inl ⟨an 1,bc⟩)
  · simp [mask _ _, ar, bc, lc.symm]
  · intro i j
    simp [mask _ _, an i, bn j]
  · by_cases h : b 0 = l
    · have h' : b 1 ≠ l := fun e => (by decide : (0 : Fin 3) ≠ 1)
        (b.injective (h.trans e.symm))
      exact Or.inr (by simp [mask _ _, ar, h'])
    · exact Or.inl (by simp [mask _ _, ar, h])

private theorem axis_line_mem {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (hp : p.Prime) (hi : p % 3 = 2) {c : Fin 3}
    (h : ∀ i j, (p : ℤ) ∣ g i j ↔ j = c) :
    p ∈ WholeSquareLineResidual.axisPrimes g := by
  apply Finset.mem_biUnion.mpr
  refine ⟨c,Finset.mem_univ _,(WholeSquareLineContentHeight.mem_columnPrimes hg c p).mpr ?_⟩
  exact ⟨hp, hi, fun i => (h i c).mpr rfl, fun i j ne d => ne ((h i j).mp d)⟩

private theorem old_line_avoids {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (h : p ∈ WholeSquareLineResidual.linePrimes g) :
    ¬ (p : ℤ) ∣ remaining g :=
  WholeSquareInertFourArms.remaining_avoids hg
    (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h))))

private theorem old_pair_avoids {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (h : p ∈ WholeSquareCombinedPairResidual.pairSupport g) :
    ¬ (p : ℤ) ∣ remaining g :=
  WholeSquareInertFourArms.remaining_avoids hg
    (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h))))

theorem remaining_support {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} (hp : p.Prime) (hi : p % 3 = 2) (hd : (p : ℤ) ∣ remaining g) :
    (∃ q : Fin 3 × Fin 3, p ∈ blockPrimes g q) ∨
      (∃ c, DoubleColumn p g c) ∨ (∃ r, DoubleColumn p (SixGaps.transpose g) r) := by
  let T := SixGaps.transpose g
  have ht : SortedRootGrid T := AxialSearch.transpose_grid hg
  have rd : (p : ℤ) ∣ residual g := by
    rw [← WholeSquareInertFourArms.factor hg]
    exact dvd_mul_of_dvd_right hd _
  rcases support_classification hp hg prim with isolated | col | row | pairC | pairR | arms | rect | cols | rows
  · exact ((WholeSquareIsolatedNonunits.residual_not_dvd hp hi hg isolated).1 rd).elim
  · obtain ⟨c,h⟩ := col
    exact (old_line_avoids hg (Finset.mem_union.mpr (Or.inl (axis_line_mem hg hp hi h))) hd).elim
  · obtain ⟨r,h⟩ := row
    have e : ∀ i j, (p : ℤ) ∣ T i j ↔ j = r := fun i j => h j i
    exact (old_line_avoids hg (Finset.mem_union.mpr (Or.inr (axis_line_mem ht hp hi e))) hd).elim
  · obtain ⟨r,c,l,lc,e,h⟩ := pairC
    obtain ⟨a,b,pa⟩ := pair_witness lc h
    have mem := WholeSquareCombinedPairResidual.column_pair_mem hg hp hi pa
    exact (old_pair_avoids hg (Finset.mem_union.mpr (Or.inl mem)) hd).elim
  · obtain ⟨r,c,k,kr,e,h⟩ := pairR
    have trans (i j : Fin 3) : (p : ℤ) ∣ T i j ↔
        (i ≠ c ∧ j = r) ∨ (i = c ∧ j = k ∧ e = true) := by
      change (p : ℤ) ∣ g j i ↔ _
      have e' := h j i
      change (p : ℤ) ∣ g j i ↔ (j = r ∧ i ≠ c) ∨ (j = k ∧ i = c ∧ e = true) at e'
      rw [e']
      tauto
    obtain ⟨a,b,pa⟩ := pair_witness kr trans
    have mem := WholeSquareCombinedPairResidual.column_pair_mem ht hp hi pa
    exact (old_pair_avoids hg (Finset.mem_union.mpr (Or.inr mem)) hd).elim
  · obtain ⟨r,c,h⟩ := arms
    exact (WholeSquareInertFourArms.remaining_avoids_arms hg hp hi h hd).elim
  · obtain ⟨r,c,e,h⟩ := rect
    left
    refine ⟨(r,c),(mem_blockPrimes hg (r,c) p).mpr ⟨hp,hi,?_⟩⟩
    constructor
    · intro i j ir jc
      exact (h i j).mpr (Or.inl ⟨ir,jc⟩)
    · intro l hl
      simp [h r l, hl]
    · intro k hk
      simp [h k c, hk]
  · exact Or.inr (Or.inl cols)
  · exact Or.inr (Or.inr ⟨rows.choose, fun i j => rows.choose_spec j i⟩)

noncomputable def rectangleFactor (g : Grid ℤ) : ℤ :=
  Int.gcd (remaining g) (rectanglePart g (residual g))

noncomputable def beyondRectangles (g : Grid ℤ) : ℤ := remaining g / rectangleFactor g

theorem rectangle_factor (g : Grid ℤ) : rectangleFactor g * beyondRectangles g = remaining g := by
  rw [beyondRectangles,mul_comm]
  exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

private theorem remaining_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < remaining g := by
  have h := residual_pos hg
  rw [← WholeSquareInertFourArms.factor hg] at h
  exact pos_of_mul_pos_right h (WholeSquareInertFourArms.extracted_pos hg).le

theorem beyond_dvd_residual {g : Grid ℤ} (hg : SortedRootGrid g) : beyondRectangles g ∣ residual g := by
  rw [← WholeSquareInertFourArms.factor hg, ← rectangle_factor g]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem avoids_rectangle {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} {q : Fin 3 × Fin 3}
    (hp : p ∈ blockPrimes g q) : ¬ (p : ℤ) ∣ beyondRectangles g := by
  let : Fact p.Prime := ⟨((mem_blockPrimes hg q p).mp hp).1⟩
  let n := padicValInt p (remaining g)
  have dv : (p : ℤ)^n ∣ remaining g := padicValInt_dvd _
  have rd : remaining g ∣ residual g := by rw [← WholeSquareInertFourArms.factor hg]; exact dvd_mul_left _ _
  have le : n ≤ padicValInt p (residual g) :=
    ((padicValInt_dvd_iff _ _).mp (dv.trans rd)).resolve_left (residual_pos hg).ne'
  have dt : (p : ℤ)^padicValInt p (residual g) ∣ rectanglePart g (residual g) := by
    unfold rectanglePart blockProduct
    exact (Finset.dvd_prod_of_mem (fun r : ℕ => (r : ℤ)^padicValInt r (residual g)) hp).trans
      (Finset.dvd_prod_of_mem (fun s => ∏ r ∈ blockPrimes g s,
        (r : ℤ)^padicValInt r (residual g)) (Finset.mem_univ q))
  have da : (p : ℤ)^n ∣ rectangleFactor g :=
    Int.dvd_coe_gcd dv ((pow_dvd_pow _ le).trans dt)
  intro hd
  have too : (p : ℤ)^(n+1) ∣ remaining g := by
    rw [pow_succ, ← rectangle_factor g]
    exact mul_dvd_mul da hd
  have bad : n+1 ≤ n := ((padicValInt_dvd_iff _ _).mp too).resolve_left (remaining_pos hg).ne'
  omega

/-- Only the double-line class can support an inert prime after the exact
single-line, pair, arm and rectangle factors have been divided out. -/
theorem beyond_only_double {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {p : ℕ} (hp : p.Prime) (hi : p % 3 = 2) (hd : (p : ℤ) ∣ beyondRectangles g) :
    (∃ c, DoubleColumn p g c) ∨ (∃ r, DoubleColumn p (SixGaps.transpose g) r) := by
  have dR : (p : ℤ) ∣ remaining g := by
    rw [← rectangle_factor g]
    exact dvd_mul_of_dvd_right hd _
  rcases remaining_support hg prim hp hi dR with hex | rest
  · obtain ⟨q,hq⟩ := hex
    exact (avoids_rectangle hg hq hd).elim
  · exact rest

#print axioms remaining_support
#print axioms rectangle_factor
#print axioms beyond_dvd_residual
#print axioms avoids_rectangle
#print axioms beyond_only_double

end OMA.SemiMagicCubes.WholeSquareInertDoubleLine
