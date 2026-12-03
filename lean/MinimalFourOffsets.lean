import SuppliedShapeTriples
import ControlGlobalObstruction

/-! A four-cell realization problem in which every proper subset is realizable. -/

namespace OMA.SemiMagicCubes.MinimalFourOffsets

open ShapeTranslate SuppliedShapeTriples ControlGlobalObstruction

def four : Set ℚ := {39,86,92,139}

private theorem restrict {s t : Set ℚ} (h : Realizable t) (hst : s ⊆ t) : Realizable s := by
  obtain ⟨a,L,ha,hL,cells⟩ := h
  exact ⟨a,L,ha,hL,fun x hx => cells x (hst hx)⟩

/-- All smaller subsets admit positive base and positive scale at the original origin. -/
theorem proper_realizable {s : Set ℚ} (hs : s ⊂ four) : Realizable s := by
  have missing : (39:ℚ) ∉ s ∨ (86:ℚ) ∉ s ∨ (92:ℚ) ∉ s ∨ (139:ℚ) ∉ s := by
    by_contra! all
    exact hs.not_ge (by simpa only [four,Set.insert_subset_iff,Set.singleton_subset_iff] using all)
  have triple {a b c : ℕ} (a0 : a ∈ controlCells) (b0 : b ∈ controlCells) (c0 : c ∈ controlCells)
      (ab : a < b) (bc : b < c) : Realizable {(a:ℚ),(b:ℚ),(c:ℚ)} :=
    control_triples a0 b0 c0 ab bc
  rcases missing with m | m | m | m
  · apply restrict (triple (a := 86) (b := 92) (c := 139) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro x hx
    have e := hs.1 hx
    simp only [four,Set.mem_insert_iff,Set.mem_singleton_iff] at e
    rcases e with rfl|rfl|rfl|rfl <;> first | contradiction | norm_num
  · apply restrict (triple (a := 39) (b := 92) (c := 139) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro x hx
    have e := hs.1 hx
    simp only [four,Set.mem_insert_iff,Set.mem_singleton_iff] at e
    rcases e with rfl|rfl|rfl|rfl <;> first | contradiction | norm_num
  · apply restrict (triple (a := 39) (b := 86) (c := 139) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro x hx
    have e := hs.1 hx
    simp only [four,Set.mem_insert_iff,Set.mem_singleton_iff] at e
    rcases e with rfl|rfl|rfl|rfl <;> first | contradiction | norm_num
  · apply restrict (triple (a := 39) (b := 86) (c := 92) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro x hx
    have e := hs.1 hx
    simp only [four,Set.mem_insert_iff,Set.mem_singleton_iff] at e
    rcases e with rfl|rfl|rfl|rfl <;> first | contradiction | norm_num

/-- The arithmetic hypothesis is the sole external input for minimality. -/
theorem minimal_of_curve (hE : ∀ x y : ℚ, 7500 < x → ¬ OnMordellWeilCurve x y) :
    ¬ Realizable four ∧ ∀ s ⊂ four, Realizable s := by
  refine ⟨fun h => ?_,fun _ hs => proper_realizable hs⟩
  obtain ⟨x,y,hx,he⟩ := pattern_forces_point h (o := 39) (k := 1) (by norm_num) (by
    rintro _ ⟨d,hd,rfl⟩
    simp [cornerOffsets] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> norm_num [four])
  exact hE x y hx he

#print axioms proper_realizable
#print axioms minimal_of_curve

end OMA.SemiMagicCubes.MinimalFourOffsets
