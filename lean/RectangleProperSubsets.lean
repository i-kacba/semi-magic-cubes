import TripleUniversal
import SuppliedShapeExclusion

/-! Every proper subset of a four-corner offset rectangle is realizable
exactly when its longer gap differs from twice its shorter gap. -/

namespace OMA.SemiMagicCubes.RectangleProperSubsets

open ShapeTranslate RectangleQuotient

def corners (o h k : ℚ) : Set ℚ := {o,o+h,o+k,o+h+k}

private theorem restrict {s t : Set ℚ} (ht : Realizable t) (hst : s ⊆ t) : Realizable s := by
  obtain ⟨b,L,hb,hL,cells⟩ := ht
  exact ⟨b,L,hb,hL,fun x hx => cells x (hst hx)⟩

private theorem smaller {a b c d : ℚ}
    (abc : Realizable {a,b,c}) (abd : Realizable {a,b,d})
    (acd : Realizable {a,c,d}) (bcd : Realizable {b,c,d})
    {s : Set ℚ} (hs : s ⊂ ({a,b,c,d} : Set ℚ)) : Realizable s := by
  obtain ⟨z,hz,hout⟩ := Set.exists_of_ssubset hs
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  have member (x : ℚ) (hx : x ∈ s) : x=a ∨ x=b ∨ x=c ∨ x=d := hs.1 hx
  rcases hz with rfl|rfl|rfl|rfl
  · apply restrict bcd; intro x hx; rcases member x hx with rfl|h; exact (hout hx).elim; exact h
  · apply restrict acd; intro x hx; rcases member x hx with h|rfl|h
    · exact Or.inl h
    · exact (hout hx).elim
    · exact Or.inr h
  · apply restrict abd; intro x hx; rcases member x hx with h|h|rfl|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact (hout hx).elim
    · exact Or.inr (Or.inr h)
  · apply restrict abc; intro x hx; rcases member x hx with h|h|h|rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (hout hx).elim

theorem proper_iff {o h k : ℚ} (hh : 0<h) (hk : h<k) :
    (∀ s ⊂ corners o h k, Realizable s) ↔ k ≠ 2*h := by
  constructor
  · intro proper eq
    have triple : ({o,o+h,o+k} : Set ℚ) ⊂ corners o h k := by
      apply Set.ssubset_iff_subset_ne.mpr
      constructor
      · intro x hx; simp only [corners,Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢; tauto
      · intro same
        have last : o+h+k ∈ ({o,o+h,o+k} : Set ℚ) := same ▸ (by simp [corners])
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at last
        rcases last with z|z|z <;> linarith
    exact (TripleUniversal.realizable_iff (d1:=o) (d2:=o+h) (d3:=o+k) (by linarith)
      (by linarith)).mp (proper _ triple) (by linarith)
  · intro ne s hs
    apply smaller (s:=s) (a:=o) (b:=o+h) (c:=o+k) (d:=o+h+k) _ _ _ _ hs
    all_goals apply (TripleUniversal.realizable_iff (by linarith) (by linarith)).mpr
    all_goals intro eq; apply ne; linarith

/-- An excluded quotient in either orientation supplies a minimal obstruction
at every positive rescaling and every rational offset. -/
theorem minimal {o m n L : ℚ} (hm : 0 < m) (hmn : m < n) (hL : 0 < L) (noAP : n ≠ 2*m)
    (noPoint : (¬ PositivePoint m n) ∨ (¬ PositivePoint n m)) :
    ¬Realizable (corners o (m*L) (n*L)) ∧ ∀ s ⊂ corners o (m*L) (n*L), Realizable s := by
  have hn := hm.trans hmn
  refine ⟨fun h => ?_, (proper_iff (mul_pos hm hL) (mul_lt_mul_of_pos_right hmn hL)).mpr ?_⟩
  · rcases noPoint with no|no
    · obtain ⟨r,mark⟩ := SuppliedShapeExclusion.offset_mark h (o:=o) (k:=L) hm hn hL
        (by simp [corners]) (by simp [corners]) (by simp [corners]) (by simp [corners,add_assoc,add_comm,add_left_comm])
      exact no (SuppliedShapeExclusion.mark_point hm mark)
    · obtain ⟨r,mark⟩ := SuppliedShapeExclusion.offset_mark h (o:=o) (k:=L) hn hm hL
        (by simp [corners]) (by simp [corners]) (by simp [corners]) (by simp [corners,add_assoc,add_comm,add_left_comm])
      exact no (SuppliedShapeExclusion.mark_point hn mark)
  · intro eq; apply noAP; apply mul_right_cancel₀ hL.ne'; linear_combination eq

#print axioms proper_iff
#print axioms minimal

end OMA.SemiMagicCubes.RectangleProperSubsets

