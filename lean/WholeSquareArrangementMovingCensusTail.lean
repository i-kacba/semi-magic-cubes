import WholeSquareArrangementMovingCensusCorner

/-! Join the local mixed tables on the seven-mixed-cell mask. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

open WholeSquareArrangementConics (Cell bit)
open WholeSquareArrangementCubicStationary (pack nibble pack_positions)
open WholeSquareArrangementMovingCubics (sumPair)

def tailSeed (a b : ℕ) : State :=
  (.mixed (nibble a 0),.mixed (nibble b 1),.mixed (nibble a 1),
   .mixed (nibble a 2),.blank,.mixed (nibble a 3),
   .mixed (nibble b 2),.mixed (nibble b 3),.blank)

def tailSeedsFor (n : ℕ) : List State :=
  (mixedBoxes.filter fun a => nibble a 0 == n).flatMap fun a =>
    (mixedBoxes.filter fun b => nibble a 0 == nibble b 0 && sumPair (nibble a 3) (nibble b 3)).map
      (tailSeed a)

def partialTail (p : State) : Bool :=
  (guards 239).all fun g =>
    if g.indices.all (fun j => view p j != .blank) then g.test (view p) else true

def tailReject : List Step → State → Bool
  | [], p => !(partialTail p)
  | s::ss, p =>
    if partialTail p then
      let k := stepKey (view p) s
      if k.1 == .blank || k.2.1 == .blank || k.2.2 == .blank then false
      else match lookup records k with
        | none => false
        | some r => r.options.all fun x => tailReject ss (setState p s.1 x)
    else true

def tailSteps : List Step := [(4,0,1,3),(8,0,2,6)]
def TailReplay : Prop :=
  ∀ n ∈ mixedLabels, (tailSeedsFor n).all (tailReject tailSteps)

private theorem view_set_tail (p : State) (i j : Cell) (v : Ray) :
    view (setState p i v) j = if j=i then v else view p j := by
  rcases p with ⟨α0,α1,α2,α3,α4,α5,α6,α7,α8⟩
  fin_cases i <;> fin_cases j <;> rfl

private theorem update_agree {p : State} {u : Profile} (ag : Agrees (view p) u)
    (i : Cell) : Agrees (view (setState p i (u i))) u := by
  intro j hj
  by_cases e : j = i
  · subst j
    simp [view_set_tail]
  · simp only [view_set_tail, if_neg e] at hj ⊢
    exact ag j hj

private theorem partial_pass {p : State} {u : Profile} (ag : Agrees (view p) u)
    (ok : RespectsTests 239 u) : partialTail p := by
  apply List.all_eq_true.mpr
  intro g hg
  split
  next ready => exact (agrees_guard ag ready).trans (ok _ hg)
  next => rfl

private theorem tailReject_sound {u : Profile} {am : Cell → ℚ}
    (an : ∀ i, am i ≠ 0) (rels : FourRelations u am)
    (shape : Shape 239 u) (ok : RespectsTests 239 u)
    (steps : List Step) (valid : ∀ s ∈ steps, s ∈ allSteps ∧ bit 239 s.1=false)
    (p : State) (ag : Agrees (view p) u) : tailReject steps p = false := by
  induction steps generalizing p with
  | nil => simp [tailReject,partial_pass ag ok]
  | cons s ss ih =>
    simp only [tailReject,partial_pass ag ok,if_true]
    split
    · rfl
    next known =>
      have h1 : view p s.2.1 ≠ .blank := by
        intro e; apply known; simp [stepKey,e]
      have h2 : view p s.2.2.1 ≠ .blank := by
        intro e; apply known; simp [stepKey,e]
      have h3 : view p s.2.2.2 ≠ .blank := by
        intro e; apply known; simp [stepKey,e]
      have eq : stepKey (view p) s = stepKey u s := by
        simp [stepKey,ag _ h1,ag _ h2,ag _ h3]
      split
      · rfl
      next r found =>
        obtain ⟨auth,key⟩ := found_check found
        obtain ⟨stepsOK,isPure⟩ := valid s (by simp)
        obtain ⟨a,b,norm,ray⟩ : ∃ a b : ℤ, normalised a b ∧ u s.1 = .pure a b := by
          simpa [isPure] using shape s.1
        have mem : u s.1 ∈ r.options := by
          rw [ray]
          apply menu_complete auth norm
          intro n hn
          have h := menu_annihilates auth hn
          rw [key,eq] at h
          rw [← ray]
          exact step_annihilator an rels stepsOK n h.1 h.2.1 h.2.2
        by_cases yes : r.options.all (fun x => tailReject ss (setState p s.1 x)) = true
        · have e := List.all_eq_true.mp yes _ mem
          rw [ih (fun s hs => valid s (by simp [hs])) _ (update_agree ag _)] at e
          contradiction
        · simpa using yes

private theorem tail_anchor_avoids : ∀ i : Cell,
    (i ∈ corners (0,2,3,5) ∨ i ∈ corners (0,1,6,7)) → bit 239 i := by decide +kernel

set_option maxRecDepth 8192 in
theorem seven_mixed_mask_excluded (replay : TailReplay) {u : Profile} {am : Cell → ℚ}
    (an : ∀ i, am i ≠ 0) (rels : FourRelations u am)
    (shape : Shape 239 u) (ok : RespectsTests 239 u) : False := by
  let l (i : Cell) := label (u i)
  have read (i : Cell) (h : bit 239 i) : l i ∈ mixedLabels ∧ u i = .mixed (l i) := by
    obtain ⟨n,hn,eq⟩ : ∃ n ∈ mixedLabels, u i = .mixed n := by simpa [h] using shape i
    simpa [l,eq,label] using hn
  let a := pack (l 0) (l 2) (l 3) (l 5)
  let b := pack (l 0) (l 1) (l 6) (l 7)
  have m (i : Cell) (h : bit 239 i) := (read i h).1
  have z (i : Cell) (h : bit 239 i) := (mixed_member (m i h)).2
  have amem : a ∈ mixedBoxes := pack_membership (m 0 (by decide)) (m 2 (by decide))
    (m 3 (by decide)) (m 5 (by decide)) (local_holds ok (b:=(0,2,3,5)) (by decide) (by
      intro i hi
      exact z i (tail_anchor_avoids i (Or.inl hi))))
  have bmem : b ∈ mixedBoxes := pack_membership (m 0 (by decide)) (m 1 (by decide))
    (m 6 (by decide)) (m 7 (by decide)) (local_holds ok (b:=(0,1,6,7)) (by decide) (by
      intro i hi
      exact z i (tail_anchor_avoids i (Or.inr hi))))
  have bnd (i : Cell) (h : bit 239 i) := (mixed_member (m i h)).1
  have na := pack_positions (l 0) (l 2) (l 3) (l 5) (bnd 0 (by decide))
    (bnd 2 (by decide)) (bnd 3 (by decide)) (bnd 5 (by decide))
  have nb := pack_positions (l 0) (l 1) (l 6) (l 7) (bnd 0 (by decide))
    (bnd 1 (by decide)) (bnd 6 (by decide)) (bnd 7 (by decide))
  change nibble a 0=l 0 ∧ nibble a 1=l 2 ∧ nibble a 2=l 3 ∧ nibble a 3=l 5 at na
  change nibble b 0=l 0 ∧ nibble b 1=l 1 ∧ nibble b 2=l 6 ∧ nibble b 3=l 7 at nb
  have ab : sumPair (l 5) (l 7) := by simpa [Guard.test,l] using ok (.pair 5 7 true) (by decide)
  let p := tailSeed a b
  have pmem : p ∈ tailSeedsFor (l 0) := by
    refine List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨amem,by simp [na.1]⟩,?_⟩
    exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨bmem,by simp [na.1,nb.1,na.2.2.2,nb.2.2.2,ab]⟩,rfl⟩
  have ag : Agrees (view p) u := by
    intro i hi
    fin_cases i
    all_goals
      first
      | exact (hi rfl).elim
      | rw [(read _ (by decide)).2]
        simp [p,tailSeed,view,na.1,na.2.1,na.2.2.1,na.2.2.2,nb.2.1,nb.2.2.1,nb.2.2.2]
  have yes := List.all_eq_true.mp (replay (l 0) (m 0 (by decide))) p pmem
  have valid : ∀ s ∈ tailSteps, s ∈ allSteps ∧ bit 239 s.1=false := by decide +kernel
  rw [tailReject_sound an rels shape ok tailSteps valid p ag] at yes
  contradiction

end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
