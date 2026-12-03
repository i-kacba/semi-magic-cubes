import WitnessMovingHalfBands
import WitnessQuotientSection

/-! Translate all three marks before forming the transverse twist. -/

namespace OMA.WitnessTranslatedHalfSecants

open OMA.WitnessMovingEdgeTwists (Pair encode decode words words_exact IsMixed)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)
open OMA.WitnessScoreFibres (mordellAdd)
open OMA.WitnessMovingHalfBands (Half gap marks)
open OMA.WitnessMovingWeight (cubeResidue)

def signed (p q r : Pair) : Prop :=
  (q.2-p.2)*(r.2+p.1)=(q.1-p.1)*(r.1+p.2)

instance (p q r : Pair) : Decidable (signed p q r) := by
  unfold signed
  infer_instance

theorem signed_chord (p q : Pair) (s : ℚ) :
    signed p q (-(p.2+s*(q.2-p.2)), -(p.1+s*(q.1-p.1))) := by
  unfold signed
  dsimp only
  ring

theorem translate_half {G : Type*} [AddCommGroup G] (P Q R T : G)
    (e : (2:ℕ) • R=P+Q) : (2:ℕ) • (R+T)=(P+T)+(Q+T) := by
  calc
    (2:ℕ) • (R+T) = (2:ℕ) • R + (2:ℕ) • T := by abel
    _ = (P+T)+(Q+T) := by rw [e]; abel

def inverse (p : Pair) : Pair := (-p.2,-p.1)

def secant (D : ℚ) (p q : Pair) : Option Pair := do
  let a ← mordellAdd (some (encode D p)) (some (encode D q))
  if a.1=0 then none else some (decode D a)

abbrev Shift := Fin 3 × Fin 3 × Bool
abbrev Column := Fin 3 × Bool × Bool
abbrev Rows := Fin 3 → Pair
abbrev Frame := Fin 3 × Fin 4

def frame (k : Fin 4) (f : Frame) : Option Half :=
  if words.any (fun w => (OMA.WitnessMovingHalfBands.trial k (f.1,f.2,w)).isSome) then
    OMA.WitnessMovingHalfBands.half k f.1 f.2
  else none

def frames : List Frame :=
  (List.finRange 3).flatMap (fun i => (List.finRange 4).map (i,·))

theorem frame_mem (f : Frame) : f∈frames := by
  exact List.mem_flatMap.mpr ⟨f.1,by simp,List.mem_map.mpr ⟨f.2,by simp,by cases f; rfl⟩⟩

theorem frame_from_saved (k : Fin 4) (f : Frame) {w : ℤ × ℤ} (hw : IsMixed w)
    {t : OMA.WitnessMovingHalfBands.Trial}
    (ht : OMA.WitnessMovingHalfBands.trial k (f.1,f.2,w)=some t) :
    frame k f=some t.h := by
  have he : words.any (fun w => (OMA.WitnessMovingHalfBands.trial k (f.1,f.2,w)).isSome)=true :=
    List.any_eq_true.mpr ⟨w,(words_exact _ _).mpr hw,by simp [ht]⟩
  simp only [frame,he,if_true]
  unfold OMA.WitnessMovingHalfBands.trial at ht
  cases h : OMA.WitnessMovingHalfBands.half k f.1 f.2 with
  | none => simp [h] at ht
  | some g =>
    cases hc : OMA.WitnessMovingEdgeTwists.arm (g.p.1,g.q.1) (g.p.2,g.q.2) w with
    | none => simp [h,hc] at ht
    | some col =>
      let out : OMA.WitnessMovingHalfBands.Trial := ⟨g,col⟩
      by_cases good : out.eligible=true
      · have e : out=t := by simpa [h,hc,out,good] using ht
        exact congrArg (fun t : OMA.WitnessMovingHalfBands.Trial => some t.h) e
      · simp [h,hc,out,good] at ht

def shifts : List Shift :=
  (List.finRange 3).flatMap fun i => (List.finRange 3).flatMap fun j =>
    if i=j then [] else [(i,j,false),(i,j,true)]

theorem shifts_exact (i j : Fin 3) (b : Bool) : (i,j,b)∈shifts ↔ i≠j := by
  fin_cases i <;> fin_cases j <;> cases b <;> decide +kernel

def columns : List Column :=
  (List.finRange 3).flatMap fun i => [(i,false,false),(i,false,true),(i,true,false),(i,true,true)]

theorem columns_complete (c : Column) : c∈columns := by
  rcases c with ⟨i,a,b⟩
  fin_cases i <;> cases a <;> cases b <;> decide +kernel

theorem label_counts : shifts.length=12 ∧ columns.length=12 := by decide +kernel

def move (k : Fin 4) (s : Shift) : Option Pair := do
  let t ← secant (gap k) (marks k s.1) (inverse (marks k s.2.1))
  if s.2.2 then secant (gap k) t t else some t

def translate (k : Fin 4) (h : Half) (s : Shift) : Option Rows := do
  let t ← move k s
  let p ← secant (gap k) h.p t
  let q ← secant (gap k) h.q t
  let r ← secant (gap k) h.r t
  let old := [h.p,h.q,h.r]
  let roots := [p.1,p.2,q.1,q.2,r.1,r.2]
  if roots.all (fun a => decide (0 < a)) && decide roots.Nodup &&
      ([p,q,r].all fun a => decide (a∉old)) then some ![p,q,r] else none

def order : Fin 3 → Fin 3 × Fin 3 × Fin 3 := ![(0,1,2),(0,2,1),(1,2,0)]

def signedInput (b : Bool) (p : Pair) : Pair := if b then inverse p else p

def transverse (rs : Rows) (c : Column) : Option Pair :=
  let (i,j,_) := order c.1
  let p := rs i
  let q := rs j
  secant (q.1^3-p.1^3) (signedInput c.2.1 (p.1,q.1)) (signedInput c.2.2 (p.2,q.2))

structure Trial where
  p : Pair
  q : Pair
  r : Pair
  col : Pair

def Trial.ninth (t : Trial) : ℚ := t.col.1^3+t.r.1^3-t.p.1^3

def Trial.roots (t : Trial) : List ℚ :=
  [t.p.1,t.p.2,t.col.1,t.q.1,t.q.2,t.col.2,t.r.1,t.r.2]

def Trial.eligible (t : Trial) : Bool :=
  t.roots.all (fun a => decide (0 < a)) &&
    decide (0 < t.ninth ∧ t.roots.Nodup ∧ t.ninth∉t.roots.map (·^3))

def Trial.square (t : Trial) : Fin 3 → Fin 3 → ℚ :=
  ![![t.col.2^3,t.p.2^3,t.r.1^3],
    ![t.p.1^3,t.ninth,t.q.2^3],
    ![t.r.2^3,t.q.1^3,t.col.1^3]]

def Trial.sixEqual (t : Trial) : Bool :=
  let total := ∑ j : Fin 3, t.square 0 j
  (List.finRange 3).all fun i => decide ((∑ j : Fin 3, t.square i j)=total ∧
    (∑ j : Fin 3, t.square j i)=total)

def candidate (rs : Rows) (c : Column) : Option Trial := do
  let col ← transverse rs c
  let (i,j,k) := order c.1
  let t : Trial := ⟨rs i,rs j,rs k,col⟩
  if t.eligible then some t else none

def frameChecks (k : Fin 4) (f : Frame) : Bool :=
  ((frame k f).map fun h =>
    shifts.all fun s => ((translate k h s).map fun rs =>
      columns.all fun c => ((candidate rs c).map fun t =>
        t.sixEqual && !cubeRat t.ninth).getD true).getD true).getD true

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked (k : Fin 4) :
    (frames.filter (fun f => (frame k f).isSome)).length=(![2,3,4,3] : Fin 4 → ℕ) k ∧
    frames.all (frameChecks k)=true := by
  fin_cases k <;> decide +kernel

theorem no_completion (k : Fin 4) (f : Frame) (i j : Fin 3) (b : Bool) (c : Column)
    (hs : i≠j) {h : Half} {rs : Rows} {t : Trial}
    (hf : frame k f=some h) (hr : translate k h (i,j,b)=some rs)
    (ht : candidate rs c=some t) : ¬ ∃ z : ℚ, z^3=t.ninth := by
  have h₀ := List.all_eq_true.mp (checked k).2 f (frame_mem f)
  have hc : shifts.all (fun s => ((translate k h s).map fun rs =>
      columns.all fun c => ((candidate rs c).map fun t =>
        t.sixEqual && !cubeRat t.ninth).getD true).getD true)=true := by
    simpa [frameChecks,hf] using h₀
  have h₁ := List.all_eq_true.mp hc (i,j,b) ((shifts_exact i j b).mpr hs)
  have hd : columns.all (fun c => ((candidate rs c).map fun t =>
      t.sixEqual && !cubeRat t.ninth).getD true)=true := by simpa [hr] using h₁
  have h₂ := List.all_eq_true.mp hd c (columns_complete c)
  rintro ⟨z,hz⟩
  have hcub := cubeRat_of_cube z
  rw [hz] at hcub
  simp [ht,hcub] at h₂

def control : Option Trial := do
  let h ← frame 2 (0,2)
  let r ← translate 2 h (2,0,false)
  candidate r (1,false,true)

theorem control_verified :
    (control.map fun t => t.sixEqual &&
      !(cubeResidue 37 t.ninth.num && cubeResidue 37 t.ninth.den))=some true := by
  decide +kernel

theorem control_cells :
    (control.map Trial.roots) = some [2354,2946,10703283/409,3812,4080,10711707/409,
      55743215206157448304936/7284059260988485841,56257673618272474495932/7284059260988485841] := by
  decide +kernel

def controlTrace : Option Bool := do
  let h ← frame 2 (0,2)
  let t ← move 2 (2,0,false)
  let rs ← translate 2 h (2,0,false)
  let z ← transverse rs (1,false,true)
  return decide (signed (marks 2 2) (inverse (marks 2 0)) t ∧
    signed h.p t (rs 0) ∧ signed h.q t (rs 1) ∧ signed h.r t (rs 2) ∧
    signed ((rs 0).1,(rs 2).1) (inverse ((rs 0).2,(rs 2).2)) z)

theorem signed_control : controlTrace=some true := by decide +kernel

end OMA.WitnessTranslatedHalfSecants

#print axioms OMA.WitnessTranslatedHalfSecants.signed_chord
#print axioms OMA.WitnessTranslatedHalfSecants.translate_half
#print axioms OMA.WitnessTranslatedHalfSecants.frame_from_saved
#print axioms OMA.WitnessTranslatedHalfSecants.shifts_exact
#print axioms OMA.WitnessTranslatedHalfSecants.label_counts
#print axioms OMA.WitnessTranslatedHalfSecants.checked
#print axioms OMA.WitnessTranslatedHalfSecants.no_completion
#print axioms OMA.WitnessTranslatedHalfSecants.control_verified
#print axioms OMA.WitnessTranslatedHalfSecants.control_cells
#print axioms OMA.WitnessTranslatedHalfSecants.signed_control
