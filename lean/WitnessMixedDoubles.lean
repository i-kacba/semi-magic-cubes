import WitnessCubeClassJoinCertified

/-! Distinct-mark mixed doubles on the ten selected cube-difference curves. -/

namespace OMA.WitnessMixedDoubles

open OMA.WitnessCubeClassJoin (Group Point points outputs profiles existing offset cubeRat cubeRat_of_cube)
open OMA.WitnessAnchoredOrbit (flip)

def selected : List ℕ :=
  [6095719,170548651,336080323,3667829977,6555383497,7090993819,
    10184069161,10446785713,17192494459,23349002131]

def scope : List Group := OMA.WitnessCubeClassJoin.Certified.groups.filter fun g => selected.contains g.gap

theorem scope_exact {g : Group} : g ∈ scope ↔
    g ∈ OMA.WitnessCubeClassJoin.Certified.groups ∧ g.gap ∈ selected := by
  simp [scope]

def signed (p : Point) : List Point := [p,flip p]

def add (p q : Point) : Option Point := (OMA.WitnessRankTwoGap.third (1,1) p q).map flip

def mix (p q : Point) (minus : Bool) : Option Point :=
  let r := if minus then flip q else q
  match add p p with
  | none => some r
  | some d => add d r

def previous (g : Group) : List Point := (points g).flatMap signed ++ outputs g

def generated (g : Group) : List Point :=
  let P := points g
  (P.flatMap fun p => P.flatMap fun q => if p=q then [] else
    [false,true].flatMap fun b => (mix p q b).toList.flatMap signed).eraseDups

def fresh (g : Group) : List Point :=
  let old := previous g
  (generated g).filter fun r => !(old.contains r)

theorem mix_enumerated {g : Group} {p q r w : Point} (hp : p ∈ points g) (hq : q ∈ points g)
    (hn : p≠q) (b : Bool) (e : mix p q b=some r) (hw : w ∈ signed r) : w ∈ generated g := by
  simp only [generated,List.mem_eraseDups,List.mem_flatMap]
  refine ⟨p,hp,q,hq,?_⟩
  simp only [if_neg hn,List.mem_flatMap]
  exact ⟨b,by cases b <;> simp,by simpa [e] using hw⟩

theorem fresh_exact {g : Group} {p : Point} : p ∈ fresh g ↔ p ∈ generated g ∧ p ∉ previous g := by
  simp [fresh]

def tests (g : Group) : Bool :=
  let offsets := ((existing g).map Prod.snd).eraseDups
  (fresh g).all fun p => offsets.all fun e =>
    decide (p.1 ≤ 0 ∨ p.2 ≤ 0 ∨ p.2^3+e ≤ 0) || !(cubeRat (p.2^3+e))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked : scope.all tests = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem selected_marks : scope.length=10 ∧
    scope.all (fun g => decide ((points g).length=3) &&
      g.members.all (fun u => decide (289≤u.index)))=true := by decide +kernel

theorem no_completion {g : Group} (hg : g ∈ scope) {p q r w : Point}
    (hp : p ∈ points g) (hq : q ∈ points g) (hn : p≠q)
    (b : Bool) (e : mix p q b=some r) (hw : w ∈ signed r) (old : w ∉ previous g)
    (hx : 0<w.2) (hy : 0<w.1) {u : Point} {z : ℚ} (hu : (u,z) ∈ profiles g)
    (hf : 0<w.2^3+offset u z) : ¬ ∃ t : ℚ, t^3=w.2^3+offset u z := by
  have hnew := fresh_exact.mpr ⟨mix_enumerated hp hq hn b e hw,old⟩
  have he : offset u z ∈ ((existing g).map Prod.snd).eraseDups := by
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(u,offset u z),List.mem_map.mpr ⟨(u,z),hu,rfl⟩,rfl⟩)
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked _ hg) _ hnew) _ he
  intro ⟨t,ht⟩
  have hc : cubeRat (w.2^3+offset u z)=true := ht ▸ cubeRat_of_cube t
  simp [not_le.mpr hx,not_le.mpr hy,not_le.mpr hf,hc] at h

end OMA.WitnessMixedDoubles

#print axioms OMA.WitnessMixedDoubles.scope_exact
#print axioms OMA.WitnessMixedDoubles.mix_enumerated
#print axioms OMA.WitnessMixedDoubles.fresh_exact
#print axioms OMA.WitnessMixedDoubles.checked
#print axioms OMA.WitnessMixedDoubles.selected_marks
#print axioms OMA.WitnessMixedDoubles.no_completion
