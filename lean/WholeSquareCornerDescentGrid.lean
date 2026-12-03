import WholeSquareCornerDescent

/-! Height, integrality, and the rectangle equations after simultaneous reduction. -/

namespace OMA.SemiMagicCubes.WholeSquareCornerDescent

open ResearchClaims WholeSquareBiaxialDescent WholeSquareIntegralTwist

def roots (g : Grid ℤ) (v : Cell) := (g v.1 v.2).natAbs

def Rect (z : Roots) : Prop := ∀ i k j l : Fin 3,
  z (i,j)^3+z (k,l)^3=z (k,j)^3+z (i,l)^3

theorem full_rect {g : Grid ℤ} (hg : SortedRootGrid g) : Rect (roots g) := by
  intro i k j l
  have e := AxialSearch.rectangle hg i k j l
  change (g i j).natAbs^3+(g k l).natAbs^3=(g k j).natAbs^3+(g i l).natAbs^3
  zify
  simpa only [abs_of_nonneg (hg.2.1 _ _).le] using e

private theorem abs_gap {g : Grid ℤ} (hg : SortedRootGrid g) {v w : Cell} (vw : Adj v w) :
    ∃ s, ((roots g v:ℤ)^3-(roots g w:ℤ)^3).natAbs=(axisGap g s).natAbs := by
  have pair : ∀ a b : Fin 3, a≠b → ∃ r, indexPair r=(a,b) ∨ indexPair r=(b,a) := by decide
  have vert {f : Grid ℤ} (hf : SortedRootGrid f) {i k : Fin 3} (ik : i≠k) (j : Fin 3) :
      ∃ r, (f i j^3-f k j^3).natAbs=(SixGaps.gap f r).natAbs := by
    obtain ⟨r,h|h⟩ := pair i k ik
    · refine ⟨r,?_⟩
      have e : f i j^3-f k j^3 = -(SixGaps.gap f r) := by
        unfold SixGaps.gap; rw [h]; dsimp; linarith only [AxialSearch.rectangle hf i k j 0]
      rw [e,Int.natAbs_neg]
    · refine ⟨r,?_⟩
      congr 1
      unfold SixGaps.gap; rw [h]; dsimp; linarith only [AxialSearch.rectangle hf i k j 0]
  obtain ⟨i,j⟩ := v
  obtain ⟨k,l⟩ := w
  change (i,j)≠(k,l) ∧ (i=k ∨ j=l) at vw
  simp only [roots,Int.natAbs_of_nonneg (hg.2.1 _ _).le]
  rcases vw with ⟨ne,rfl|rfl⟩
  · obtain ⟨r,h⟩ := vert (f:=SixGaps.transpose g) (AxialSearch.transpose_grid hg)
      (i:=j) (k:=l) (fun e => ne (by rw [e])) i
    exact ⟨.inr r,h⟩
  · obtain ⟨r,h⟩ := vert hg (i:=i) (k:=k) (fun e => ne (by rw [e])) j
    exact ⟨.inl r,h⟩

theorem integral_fixed {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (M : Models g) (hq : Q M=1) : reduce (roots g)=roots g := by
  apply (unchanged_iff (fun v => Int.natAbs_pos.mpr (hg.2.1 v.1 v.2).ne')).mpr
  intro v w vw
  obtain ⟨s,e⟩ := abs_gap hg vw
  have gap := M.gap s
  rw [(integral_iff hg prim M).mp hq s] at gap
  simp at gap
  rw [gap,Int.natAbs_natCast] at e
  have c := WholeSquareIntegralTwistNinth.pair_content (m:=1) (by decide)
    (M.dp s) (M.free s) (by simpa using e)
  change (roots g v).Coprime (roots g w)
  exact (show (roots g w).Coprime (roots g v) by simpa only [Nat.gcd_one_left] using c.symm).symm

/-- Two unchanged opposite entries force both cross entries to be unchanged
if the simultaneous residuals satisfy the cube rectangles. -/
theorem closure_rectangle {z : Roots} (h : Rect z) (hr : Rect (reduce z))
    {i k j l : Fin 3} (a : reduce z (i,j)=z (i,j)) (b : reduce z (k,l)=z (k,l)) :
    reduce z (k,j)=z (k,j) ∧ reduce z (i,l)=z (i,l) := by
  have lower (v : Cell) : reduce z v^3≤z v^3 := Nat.pow_le_pow_left (Nat.div_le_self _ _) _
  have e := hr i k j l
  rw [a,b,h i k j l] at e
  have eq (x y : ℕ) (e : x^3=y^3) : x=y := (Nat.pow_left_inj (by decide : 3≠0)).mp e
  exact ⟨eq _ _ (by have := lower (i,l); have := lower (k,j); omega),
    eq _ _ (by have := lower (i,l); have := lower (k,j); omega)⟩

/-- Any unchanged transversal rules out a strict grid-preserving reduction. -/
theorem unchanged_transversal {z : Roots} (h : Rect z) (hr : Rect (reduce z))
    (σ : Equiv.Perm (Fin 3)) (same : ∀ i, reduce z (i,σ i)=z (i,σ i)) : reduce z=z := by
  funext v
  obtain ⟨i,j⟩ := v
  obtain ⟨k,rfl⟩ := σ.surjective j
  exact (closure_rectangle h hr (same i) (same k)).2

#print axioms full_rect
#print axioms integral_fixed
#print axioms closure_rectangle
#print axioms unchanged_transversal

end OMA.SemiMagicCubes.WholeSquareCornerDescent
