import WitnessTwoMovingRows

/-! Exact column choices through either original hole row. -/

namespace OMA.WitnessForcedHoleColumns

open OMA.WitnessMovingEdgeTwists (Pair Word Grid IsMixed words words_exact arm)
open OMA.WitnessTwoMovingRows
  (Rectangle isAnchor orient Before pairs pairs_exact rowPair SixSums validTrial)
open OMA.WitnessFixedDiagonalGapRatio (passes passes_cube)

def anchors : List Rectangle := [
  (384551,669348,1244844,1295065), (330101,844613,1197609,1316985),
  (226815,679648,1287968,1346049), (267690,985929,1190063,1379396),
  (603324,1002817,1236671,1389060), (236840,535641,1384359,1408360)]

/-- After imposing the old hole on the twist, the other entry is the new target. -/
theorem projected_column {r g k v w u : ℚ} (hu : u^3-v^3=k^3-r^3) :
    w^3-v^3=g^3-r^3 ↔ w^3-g^3=u^3-k^3 := by
  constructor <;> intro he
  · linear_combination he-hu
  · linear_combination he+hu

theorem distinct_gaps {r g k : ℚ} (h : r≠g ∧ r≠k ∧ g≠k) :
    g^3-r^3≠0 ∧ k^3-r^3≠0 ∧ g^3-r^3≠k^3-r^3 := by
  have inj := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective
  refine ⟨?_,?_,?_⟩
  · exact sub_ne_zero.mpr (fun e => h.1 (inj e).symm)
  · exact sub_ne_zero.mpr (fun e => h.2.1 (inj e).symm)
  · intro e
    exact h.2.2 (inj (show g^3=k^3 by linarith only [e]))

def force (marks rows : Pair × Pair) (pivot hole : Bool) (z : Word) : Option Grid := do
  let ((r,s),(g,h)) := if pivot then (rows.2,rows.1) else rows
  let (k,l) := if hole then marks.2 else marks.1
  let (v,u) ← arm (r,k) (s,l) z
  return ⟨r,s,v,g,h,k,l,u⟩

def chart (a : Rectangle) (axis pivot hole : Bool) (x y z : Word) : Option Grid :=
  let marks := orient axis a
  (rowPair marks x y).bind fun rows => force marks rows pivot hole z

def trials (a : Rectangle) : List Grid :=
  [false,true].flatMap fun axis =>
    pairs.flatMap fun (x,y) =>
      let marks := orient axis a
      match rowPair marks x y with
      | none => []
      | some rs =>
        [false,true].flatMap fun pivot =>
          [false,true].flatMap fun hole => words.filterMap (force marks rs pivot hole)

theorem in_trials (a : Rectangle) (axis pivot hole : Bool) (x y z : Word)
    (hx : IsMixed x) (hy : IsMixed y) (hz : IsMixed z) (hxy : Before x y)
    (G : Grid) (hg : chart a axis pivot hole x y z=some G) : G∈trials a := by
  unfold trials
  apply List.mem_flatMap.mpr
  refine ⟨axis,by cases axis <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(x,y),(pairs_exact x y).mpr ⟨hx,hy,hxy⟩,?_⟩
  unfold chart at hg
  dsimp only
  cases h : rowPair (orient axis a) x y with
  | none => simp [h] at hg
  | some rs =>
    simp [h] at hg
    apply List.mem_flatMap.mpr
    refine ⟨pivot,by cases pivot <;> simp,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨hole,by cases hole <;> simp,?_⟩
    rcases z with ⟨i,j⟩
    exact List.mem_filterMap.mpr ⟨(i,j),(words_exact i j).mpr hz,hg⟩

def labelsPerAnchor : ℕ := 2*pairs.length*2*2*words.length

def positiveTrials (a : Rectangle) : List Grid := (trials a).filter Grid.positive

/-- The completed root list has length nine, and its displayed cubes have six equal sums. -/
def FullWitness (G : Grid) : Prop :=
  ∃ w : ℚ, w^3=G.ninth ∧ (w::G.eight).Nodup ∧ (∀ r∈w::G.eight, 0<r) ∧ SixSums G

theorem full_witness_iff (G : Grid) :
    FullWitness G ↔ G.positive=true ∧ SixSums G ∧ ∃ w : ℚ, w^3=G.ninth := by
  have cube := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  simp only [Grid.positive,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨w,hw,hn,hp,hs⟩
    obtain ⟨hn₁,hn₂⟩ := List.nodup_cons.mp hn
    have hw₀ := hp w (by simp)
    have hW : 0<G.ninth := by rw [←hw]; positivity
    have hne : G.ninth∉G.eight.map (·^3) := by
      intro hm
      obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
      have ex : x=w := cube.injective (he.trans hw.symm)
      exact hn₁ (ex ▸ hx)
    exact ⟨⟨fun x hx => hp x (List.mem_cons_of_mem _ hx),hW,hn₂,hne⟩,
      hs,w,hw⟩
  · rintro ⟨⟨hp,hW,hn,hne⟩,hs,w,hw⟩
    have hw₀ : 0<w := cube.lt_iff_lt.mp (by simpa [hw] using hW)
    have hnot : w∉G.eight := by
      intro hm
      exact hne (List.mem_map.mpr ⟨w,hm,hw⟩)
    refine ⟨w,hw,List.nodup_cons.mpr ⟨hnot,hn⟩,?_,hs⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hw₀
    · exact hp x hx

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem anchor_domain : anchors.Nodup ∧ anchors.all isAnchor=true ∧
    anchors.all (fun a => decide (a∉OMA.WitnessTwoMovingRows.anchors))=true ∧
    anchors.length=6 ∧ labelsPerAnchor=6336 := by decide +kernel

theorem counts : anchors.length*labelsPerAnchor=38016 ∧
    (anchors.map fun a => (positiveTrials a).length)=[170,93,100,128,84,121] := by
  decide +kernel

theorem all_valid : anchors.all (fun a => (positiveTrials a).all validTrial)=true := by
  decide +kernel

theorem no_completion (a : Rectangle) (ha : a∈anchors) (axis pivot hole : Bool)
    (x y z : Word) (hx : IsMixed x) (hy : IsMixed y) (hz : IsMixed z)
    (hxy : Before x y) (G : Grid) (hg : chart a axis pivot hole x y z=some G) :
    ¬ FullWitness G := by
  intro hf
  obtain ⟨hp,_,w,hw⟩ := (full_witness_iff G).mp hf
  have ht := in_trials a axis pivot hole x y z hx hy hz hxy G hg
  have hv := List.all_eq_true.mp (List.all_eq_true.mp all_valid a ha) G
    (List.mem_filter.mpr ⟨ht,hp⟩)
  have he : passes G.ninth=false ∧ SixSums G := by simpa [validTrial] using hv
  have h := passes_cube w
  rw [hw,he.1] at h
  cases h

end OMA.WitnessForcedHoleColumns

#print axioms OMA.WitnessForcedHoleColumns.projected_column
#print axioms OMA.WitnessForcedHoleColumns.distinct_gaps
#print axioms OMA.WitnessForcedHoleColumns.in_trials
#print axioms OMA.WitnessForcedHoleColumns.full_witness_iff
#print axioms OMA.WitnessForcedHoleColumns.anchor_domain
#print axioms OMA.WitnessForcedHoleColumns.counts
#print axioms OMA.WitnessForcedHoleColumns.all_valid
#print axioms OMA.WitnessForcedHoleColumns.no_completion
