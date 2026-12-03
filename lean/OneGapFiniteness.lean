import ResearchClaims

/-! Recovering a finite set of grids from finite lists of rational cube pairs. -/

namespace OMA.SemiMagicCubes.OneGapFiniteness

open ResearchClaims

/-- Possible cell cubes from two applications of a lower-endpoint search. -/
def candidateCubes (starts : ℚ → Finset ℚ) (h : ℚ) : Finset ℚ :=
  (starts h).biUnion fun a =>
    (starts h).biUnion fun b =>
      if a < b then
        (starts (b^3 - a^3)).biUnion fun d =>
          (starts h).image fun c => d^3 + c^3 - a^3
      else ∅

theorem cells_mem {P : ℚ → Prop} {starts : ℚ → Finset ℚ}
    (hs : ∀ {u v : ℚ}, 0 < u → u < v → P u → P v → u ∈ starts (v^3-u^3))
    {g : Grid ℚ} (hg : SortedRootGrid g) (hp : ∀ i j, P (g i j))
    {j k : Fin 3} (hjk : j < k) {h : ℚ} (hh : g 0 k ^ 3 - g 0 j ^ 3 = h)
    (i l : Fin 3) : g i l ^ 3 ∈ candidateCubes starts h := by
  have row (r : Fin 3) : g r j ∈ starts h := by
    have e : g r k ^ 3 - g r j ^ 3 = h := by
      linarith only [hg.2.2.2.2 r k, hg.2.2.2.2 r j, hh]
    rw [← e]
    exact hs (hg.2.1 r j) (hg.2.2.1 r hjk) (hp r j) (hp r k)
  have ord (l : Fin 3) : g 0 l < g 1 l := hg.2.2.2.1 l (by decide : (0 : Fin 3) < 1)
  have column := hs (hg.2.1 0 l) (ord l) (hp 0 l) (hp 1 l)
  have v : g 1 l ^ 3 - g 0 l ^ 3 = g 1 j ^ 3 - g 0 j ^ 3 := by
    linarith only [hg.2.2.2.2 1 l, hg.2.2.2.2 1 j]
  rw [v] at column
  unfold candidateCubes
  refine Finset.mem_biUnion.mpr ⟨g 0 j, row 0, Finset.mem_biUnion.mpr ⟨g 1 j,row 1,?_⟩⟩
  rw [if_pos (ord j)]
  refine Finset.mem_biUnion.mpr ⟨g 0 l,column,Finset.mem_image.mpr ⟨g i j,row i,?_⟩⟩
  linarith only [hg.2.2.2.2 i l, hg.2.2.2.2 i j]

/-- One fixed horizontal gap suffices when the allowed rational cube pairs at every gap
have finitely many positive lower endpoints. -/
theorem finite_grids_of_finite_starts {P : ℚ → Prop}
    (hs : ∀ h : ℚ, 0 < h → {u : ℚ | 0 < u ∧ P u ∧
      ∃ v : ℚ, u < v ∧ P v ∧ v^3-u^3 = h}.Finite)
    (h : ℚ) {j k : Fin 3} (hjk : j < k) :
    {g : Grid ℚ | SortedRootGrid g ∧ (∀ i l, P (g i l)) ∧ g 0 k^3 - g 0 j^3 = h}.Finite := by
  classical
  let starts := fun h : ℚ => if pos : 0 < h then (hs h pos).toFinset else ∅
  have mem {u v : ℚ} (hu : 0 < u) (huv : u < v) (pu : P u) (pv : P v) :
      u ∈ starts (v^3-u^3) := by
    have pos := sub_pos.mpr ((Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)) huv)
    simp only [starts, dif_pos pos, Set.Finite.mem_toFinset]
    exact ⟨hu,pu,v,huv,pv,rfl⟩
  let S := candidateCubes starts h
  have finite : {f : Grid ℚ | ∀ i l, f i l ∈ S}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => S.finite_toSet
  apply Set.Finite.of_injOn (f := fun g : Grid ℚ => fun i l => g i l ^ 3) (ht := finite)
  · rintro g ⟨hg,hp,hh⟩ i l
    exact cells_mem mem hg hp hjk hh i l
  · intro a _ b _ e
    funext i l
    exact (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective (congrFun (congrFun e i) l)

#print axioms cells_mem
#print axioms finite_grids_of_finite_starts

end OMA.SemiMagicCubes.OneGapFiniteness
