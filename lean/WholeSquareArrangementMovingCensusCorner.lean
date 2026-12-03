import WholeSquareArrangementMovingCensusMiddle

/-! Join the local mixed tables before completing the single pure corner. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

open WholeSquareArrangementConics (Cell Box boxes bit)
open WholeSquareArrangementCubicStationary (pack nibble pack_positions localPatterns)

def mixedBoxes : List ℕ := localPatterns.filter fun p =>
  ([0,1,2,3] : List Cell).all fun k => mixedLabels.contains (nibble p k)

def cornerSeed (a b c : ℕ) : State :=
  (.mixed (nibble a 0),.mixed (nibble a 1),.mixed (nibble b 1),
   .mixed (nibble a 2),.mixed (nibble a 3),.mixed (nibble b 3),
   .mixed (nibble c 2),.mixed (nibble c 3),.blank)

def cornerSeedsFor (n : ℕ) : List State := (mixedBoxes.filter fun a => nibble a 0 == n).flatMap fun a =>
  (mixedBoxes.filter fun b => nibble a 0 == nibble b 0 && nibble a 2 == nibble b 2).flatMap fun b =>
    (mixedBoxes.filter fun c => nibble a 0 == nibble c 0 && nibble a 1 == nibble c 1).map fun c =>
      cornerSeed a b c

def partialCorner (p : State) : Bool :=
  (guards 255).all fun g =>
    if g.indices.all (fun j => view p j != .blank) then g.test (view p) else true

def eliminatesCorner (p : State) : Bool :=
  if partialCorner p then
    match lookup records (stepKey (view p) (8,0,2,6)) with
    | none => false
    | some r => r.options.all fun x =>
      !((guards 255).all fun g => g.test (view (setState p 8 x)))
  else true

def CornerReplay : Prop :=
  ∀ n ∈ mixedLabels, (cornerSeedsFor n).all eliminatesCorner

theorem agrees_guard {p u : Profile} (ag : Agrees p u) {g : Guard}
    (ready : g.indices.all (fun i => p i != .blank)) : g.test p = g.test u := by
  have he (i) (hi : i ∈ g.indices) : p i = u i :=
    ag i (by simpa using List.all_eq_true.mp ready i hi)
  cases g with
  | pair i j flag =>
    have e1 := he i (by simp [Guard.indices])
    have e2 := he j (by simp [Guard.indices])
    simp [Guard.test,e1,e2]
  | mixedTriple i j k =>
    have e1 := he i (by simp [Guard.indices])
    have e2 := he j (by simp [Guard.indices])
    have e3 := he k (by simp [Guard.indices])
    simp [Guard.test,e1,e2,e3]
  | rectangle b =>
    have e1 := he b.1 (by simp [Guard.indices,corners])
    have e2 := he b.2.1 (by simp [Guard.indices,corners])
    have e3 := he b.2.2.1 (by simp [Guard.indices,corners])
    have e4 := he b.2.2.2 (by simp [Guard.indices,corners])
    simp [Guard.test,corners,e1,e2,e3,e4]

theorem mixed_member {n : ℕ} (h : n ∈ mixedLabels) : n<16 ∧ n≠0 := by
  simp [mixedLabels] at h
  omega

theorem pack_membership {a b c d : ℕ}
    (aM : a ∈ mixedLabels) (bM : b ∈ mixedLabels) (cM : c ∈ mixedLabels) (dM : d ∈ mixedLabels)
    (h : pack a b c d ∈ localPatterns) :
    pack a b c d ∈ mixedBoxes := by
  have t := pack_positions a b c d (mixed_member aM).1 (mixed_member bM).1
    (mixed_member cM).1 (mixed_member dM).1
  apply List.mem_filter.mpr
  refine ⟨h,?_⟩
  simp [t.1,t.2.1,t.2.2.1,t.2.2.2,aM,bM,cM,dM]

theorem local_holds {m : ℕ} {u : Profile} (ok : RespectsTests m u)
    {b : Box} (hb : Guard.rectangle b ∈ guards m)
    (nz : ∀ i ∈ corners b, label (u i) ≠ 0) :
    pack (label (u b.1)) (label (u b.2.1)) (label (u b.2.2.1))
      (label (u b.2.2.2)) ∈ localPatterns := by
  have a : (corners b).all (fun i => label (u i) != 0) :=
    List.all_eq_true.mpr (fun i hi => by simpa using nz i hi)
  simpa [Guard.test,a,List.contains_iff_mem] using ok _ hb

theorem found_check {key : Triple} {r : MenuRecord}
    (found : lookup records key = some r) : menuCheck r ∧ r.key = key := by
  unfold lookup at found
  cases h : records[keyHash key]? with
  | none => simp [h] at found
  | some l =>
    simp only [h,Option.getD_some] at found
    have hc := List.all_eq_true.mp records_checked _ (List.mem_of_getElem? h)
    exact ⟨List.all_eq_true.mp hc _ (List.mem_of_find?_eq_some found),
      eq_of_beq (List.find?_some (p:=fun (r : MenuRecord) => r.key == key) found)⟩

private theorem anchor_avoids : ∀ i : Cell,
    (i ∈ corners (0,1,3,4) ∨ i ∈ corners (0,2,3,5) ∨ i ∈ corners (0,1,6,7)) →
    i ≠ 8 := by decide +kernel

theorem single_corner_mask_excluded (replay : CornerReplay) {u : Profile} {am : Cell → ℚ}
    (an : ∀ i, am i ≠ 0) (rels : FourRelations u am)
    (shape : Shape 255 u) (ok : RespectsTests 255 u) : False := by
  let l (i : Cell) := label (u i)
  have read (i : Cell) (h : i ≠ 8) : l i ∈ mixedLabels ∧ u i = .mixed (l i) := by
    have bitAt : bit 255 i := by
      fin_cases i <;> first | decide | contradiction
    obtain ⟨n,hn,eq⟩ : ∃ n ∈ mixedLabels, u i = .mixed n := by simpa [bitAt] using shape i
    simpa [l,eq,label] using hn
  let a := pack (l 0) (l 1) (l 3) (l 4)
  let b := pack (l 0) (l 2) (l 3) (l 5)
  let c := pack (l 0) (l 1) (l 6) (l 7)
  have m (i : Cell) (h : i ≠ 8) := (read i h).1
  have z (i : Cell) (h : i ≠ 8) := (mixed_member (m i h)).2
  have amem : a ∈ mixedBoxes := pack_membership (m 0 (by decide)) (m 1 (by decide))
    (m 3 (by decide)) (m 4 (by decide)) (local_holds ok (b:=(0,1,3,4)) (by decide) (by
      intro i hi
      exact z i (anchor_avoids i (Or.inl hi))))
  have bmem : b ∈ mixedBoxes := pack_membership (m 0 (by decide)) (m 2 (by decide))
    (m 3 (by decide)) (m 5 (by decide)) (local_holds ok (b:=(0,2,3,5)) (by decide) (by
      intro i hi
      exact z i (anchor_avoids i (Or.inr (Or.inl hi)))))
  have cmem : c ∈ mixedBoxes := pack_membership (m 0 (by decide)) (m 1 (by decide))
    (m 6 (by decide)) (m 7 (by decide)) (local_holds ok (b:=(0,1,6,7)) (by decide) (by
      intro i hi
      exact z i (anchor_avoids i (Or.inr (Or.inr hi)))))
  have bnd (i : Cell) (h : i ≠ 8) := (mixed_member (m i h)).1
  have na := pack_positions (l 0) (l 1) (l 3) (l 4) (bnd 0 (by decide))
    (bnd 1 (by decide)) (bnd 3 (by decide)) (bnd 4 (by decide))
  have nb := pack_positions (l 0) (l 2) (l 3) (l 5) (bnd 0 (by decide))
    (bnd 2 (by decide)) (bnd 3 (by decide)) (bnd 5 (by decide))
  have nc := pack_positions (l 0) (l 1) (l 6) (l 7) (bnd 0 (by decide))
    (bnd 1 (by decide)) (bnd 6 (by decide)) (bnd 7 (by decide))
  change nibble a 0=l 0 ∧ nibble a 1=l 1 ∧ nibble a 2=l 3 ∧ nibble a 3=l 4 at na
  change nibble b 0=l 0 ∧ nibble b 1=l 2 ∧ nibble b 2=l 3 ∧ nibble b 3=l 5 at nb
  change nibble c 0=l 0 ∧ nibble c 1=l 1 ∧ nibble c 2=l 6 ∧ nibble c 3=l 7 at nc
  let p := cornerSeed a b c
  have pmem : p ∈ cornerSeedsFor (l 0) := by
    refine List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨amem,by simp [na.1]⟩,
      List.mem_flatMap.mpr ⟨b,?_,?_⟩⟩
    · exact List.mem_filter.mpr ⟨bmem,by simp [na.1,nb.1,na.2.2.1,nb.2.2.1]⟩
    · exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨cmem,by simp [na.1,nc.1,na.2.1,nc.2.1]⟩,rfl⟩
  have hnorm (i : Cell) (hi : i ≠ 8) : view p i = u i := by
    fin_cases i
    all_goals
      first
      | exact (hi rfl).elim
      | rw [(read _ (by decide)).2]
        simp [p,cornerSeed,view,na.1,na.2.1,na.2.2.1,na.2.2.2,
          nb.2.1,nb.2.2.2,nc.2.2.1,nc.2.2.2]
  have ag : Agrees (view p) u := by
    intro i hi
    by_cases e : i=8
    · subst i
      exact False.elim (hi rfl)
    · exact hnorm i e
  have pc : partialCorner p := by
    apply List.all_eq_true.mpr
    intro g hg
    split
    next ready => exact (agrees_guard ag ready).trans (ok _ hg)
    next => rfl
  have checked := List.all_eq_true.mp (replay (l 0) (m 0 (by decide))) p pmem
  simp only [eliminatesCorner,pc,if_true] at checked
  cases found : lookup records (stepKey (view p) (8,0,2,6)) with
  | none => simp [found] at checked
  | some r =>
    obtain ⟨auth,key⟩ := found_check found
    have eq : stepKey (view p) (8,0,2,6) = stepKey u (8,0,2,6) := by
      simp [stepKey,hnorm 0 (by decide),hnorm 2 (by decide),hnorm 6 (by decide)]
    obtain ⟨x,y,norm,ray⟩ : ∃ x y : ℤ, normalised x y ∧ u 8 = .pure x y := by
      simpa [show bit 255 8=false by decide] using shape 8
    have mem : u 8 ∈ r.options := by
      rw [ray]
      apply menu_complete auth norm
      intro n hn
      have h := menu_annihilates auth hn
      rw [key,eq] at h
      rw [← ray]
      exact step_annihilator an rels (s:=(8,0,2,6)) (by decide) n h.1 h.2.1 h.2.2
    have vu : view (setState p 8 (u 8)) = u := by
      funext i
      fin_cases i
      · exact hnorm 0 (by decide)
      · exact hnorm 1 (by decide)
      · exact hnorm 2 (by decide)
      · exact hnorm 3 (by decide)
      · exact hnorm 4 (by decide)
      · exact hnorm 5 (by decide)
      · exact hnorm 6 (by decide)
      · exact hnorm 7 (by decide)
      · rfl
    simp only [found] at checked
    have fails := List.all_eq_true.mp checked (u 8) mem
    rw [vu] at fails
    have pass : (guards 255).all (fun g => g.test u) := List.all_eq_true.mpr ok
    simp [pass] at fails

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
