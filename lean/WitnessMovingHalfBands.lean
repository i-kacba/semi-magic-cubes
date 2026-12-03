import WitnessBandCosetArithmetic
import AdditiveGrid

/-! Symmetric construction of a moving pair of rows with a rational half point. -/

namespace OMA.WitnessMovingHalfBands

open OMA.WitnessDriftMordellSearch (Pt Word)
open OMA.WitnessMovingEdgeTwists (encode decode arm words words_exact IsMixed)
open OMA.WitnessScoreFibres (mordellAdd)
open OMA.WitnessBandCosetJoin (signedCalc)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)

def marks : Fin 4 → Fin 3 → Pt :=
  ![![(564,1080),(792,1164),(5472,5484)],
    ![(564,792),(1080,1164),(107,683)],
    ![(708,2344),(2354,2946),(3812,4080)],
    ![(708,2354),(2344,2946),(5199,5351)]]

def gap (k : Fin 4) : ℚ := (marks k 0).2^3-(marks k 0).1^3

def oldShift : Fin 4 → ℚ := ![-178181101,163667507904,140172000687,55038588416]

def ordering (c : Fin 3) : Fin 3 → Fin 3 :=
  ![![0,1,2],![1,0,2],![2,0,1]] c

def offsets : Fin 4 → ℤ × ℤ × ℤ :=
  ![(-1,1,0),(-1,0,1),(0,1,-1),(0,2,-2)]

def markPoint (k : Fin 4) (i : Fin 3) : Pt := encode (gap k) (marks k i)

theorem marked_gaps (k : Fin 4) :
    0 < gap k ∧ ∀ i : Fin 3, (marks k i).2^3-(marks k i).1^3=gap k := by
  fin_cases k <;> decide +kernel

theorem symmetric_relation {G : Type*} [AddCommGroup G] (R T : G) :
    (2:ℕ) • R=(R+T)+(R-T) := by abel

structure Half where
  p : Pt
  q : Pt
  r : Pt
  deriving DecidableEq

def half (k : Fin 4) (c : Fin 3) (i : Fin 4) : Option Half := do
  let idx := ordering c
  let (a,b,f) := offsets i
  let R := markPoint k (idx 0)
  let T := mordellAdd (signedCalc R a)
    (mordellAdd (signedCalc (markPoint k (idx 1)) b) (signedCalc (markPoint k (idx 2)) f))
  let p ← mordellAdd (some R) T
  let q ← mordellAdd (some R) (T.map (fun v => (v.1,-v.2)))
  if p.1=0 ∨ q.1=0 then none else
    let P := decode (gap k) p
    let Q := decode (gap k) q
    let M := (List.finRange 3).map (marks k)
    let r := marks k c
    let values := [P.1,P.2,Q.1,Q.2,r.1,r.2]
    if (P∈M ∧ Q∈M) ∨ ¬values.Nodup ∨ !(values.all (fun a => decide (0<a))) then none
    else if P.1<Q.1 then some ⟨P,Q,r⟩ else some ⟨Q,P,r⟩

structure Trial where
  h : Half
  col : Pt
  deriving DecidableEq

def Trial.shift (t : Trial) : ℚ := t.col.1^3-t.h.p.1^3
def Trial.ninth (t : Trial) : ℚ := t.h.r.1^3+t.shift
def Trial.roots (t : Trial) : List ℚ :=
  [t.h.p.1,t.h.p.2,t.col.1,t.h.q.1,t.h.q.2,t.col.2,t.h.r.1,t.h.r.2]

def Trial.eligible (t : Trial) : Bool :=
  t.roots.all (fun a => decide (0<a)) &&
    decide (0<t.ninth ∧ t.roots.Nodup ∧ t.ninth∉t.roots.map (·^3))

def Trial.atCell (t : Trial) (i j : Fin 3) : ℚ :=
  let g : Fin 3 → Fin 3 → ℚ :=
    ![![t.h.p.1^3,t.h.p.2^3,t.col.1^3],
      ![t.h.q.1^3,t.h.q.2^3,t.col.2^3], ![t.h.r.1^3,t.h.r.2^3,t.ninth]]
  let (a,b) := OMA.SemiMagicCubes.cell (i,j)
  g a b

def Trial.sixEqual (t : Trial) : Bool :=
  let total := ∑ j : Fin 3, t.atCell 0 j
  (List.finRange 3).all fun i =>
    decide ((∑ j : Fin 3, t.atCell i j)=total ∧ (∑ j : Fin 3, t.atCell j i)=total)

abbrev Label := Fin 3 × Fin 4 × Word

def labels : List Label := (List.finRange 3).flatMap fun c =>
  (List.finRange 4).flatMap fun i => words.map (fun w => (c,i,w))

theorem labels_exact (c : Fin 3) (i : Fin 4) (w : Word) :
    (c,i,w)∈labels ↔ IsMixed w := by
  constructor
  · intro hm
    obtain ⟨_,_,hi⟩ := List.mem_flatMap.mp hm
    obtain ⟨_,_,hw⟩ := List.mem_flatMap.mp hi
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hw
    cases he
    exact (words_exact _ _).mp hv
  · intro hw
    exact List.mem_flatMap.mpr ⟨c,by simp,List.mem_flatMap.mpr
      ⟨i,by simp,List.mem_map.mpr ⟨w,(words_exact _ _).mpr hw,rfl⟩⟩⟩

def trial (k : Fin 4) (l : Label) : Option Trial := do
  let h ← half k l.1 l.2.1
  let col ← arm (h.p.1,h.q.1) (h.p.2,h.q.2) l.2.2
  let t : Trial := ⟨h,col⟩
  if t.eligible then some t else none

def localChecks (k : Fin 4) : Bool :=
  labels.all fun l => ((trial k l).map fun t =>
    t.sixEqual && decide (t.shift ≠ oldShift k) && !cubeRat t.ninth).getD true

def halfCount (k : Fin 4) : ℕ :=
  (List.finRange 3).foldl (fun n c =>
    n+(List.finRange 4).countP (fun i => (half k c i).isSome)) 0

def trialCount (k : Fin 4) : ℕ := labels.countP (fun l => (trial k l).isSome)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked (k : Fin 4) :
    labels.length=144 ∧ halfCount k=(![2,3,4,3] : Fin 4 → ℕ) k ∧
    trialCount k=(![5,13,17,13] : Fin 4 → ℕ) k ∧ localChecks k=true := by
  fin_cases k <;> decide +kernel

theorem no_completion (k : Fin 4) (c : Fin 3) (i : Fin 4) (w : Word)
    (hw : IsMixed w) {t : Trial} (h : trial k (c,i,w)=some t) :
    ¬ ∃ z : ℚ, z^3=t.ninth := by
  rintro ⟨z,hz⟩
  have check := List.all_eq_true.mp (checked k).2.2.2 _ ((labels_exact c i w).mpr hw)
  have hc := cubeRat_of_cube z
  rw [hz] at hc
  simp [h,hc] at check

def control : Trial :=
  ⟨⟨(107,683),(803232/469,819804/469),(564,792)⟩,
    (256905940723/50151108,260066318515/50151108)⟩

def controlRoots : Fin 3 → Pt := ![control.h.p,control.h.q,control.h.r]
def controlMark (i : Fin 3) : Pt := encode (gap 1) (controlRoots i)

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem control_checked :
    trial 1 (0,1,(1,-1))=some control ∧ control.sixEqual=true ∧
    control.ninth.den % 13 ≠ 0 ∧
    ∀ q : ZMod 13, q^3 ≠ (control.ninth : ZMod 13) := by decide +kernel

end OMA.WitnessMovingHalfBands

#print axioms OMA.WitnessMovingHalfBands.symmetric_relation
#print axioms OMA.WitnessMovingHalfBands.labels_exact
#print axioms OMA.WitnessMovingHalfBands.checked
#print axioms OMA.WitnessMovingHalfBands.no_completion
#print axioms OMA.WitnessMovingHalfBands.control_checked
