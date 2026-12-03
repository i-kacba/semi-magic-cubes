import WitnessMovingHalfBands
import WitnessFixedDiagonalGapRatioCertified

/-! Two independent rectangle switches whose common cell is the original hole. -/

namespace OMA.WitnessPairedSwitches

open OMA.WitnessMovingEdgeTwists (Pair Word arm words words_exact IsMixed)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)
open OMA.WitnessFixedDiagonalGapRatio (passes passes_cube)

structure Seed where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ
  g : ℚ
  h : ℚ
  hole : ℚ

def orient (t : OMA.WitnessMovingHalfBands.Trial) : Bool → Seed
  | false => ⟨t.h.p.1,t.h.p.2,t.col.1,t.h.q.1,t.h.q.2,t.col.2,t.h.r.1,t.h.r.2,t.ninth⟩
  | true => ⟨t.h.p.1,t.h.q.1,t.h.r.1,t.h.p.2,t.h.q.2,t.h.r.2,t.col.1,t.col.2,t.ninth⟩

def Seed.start (s : Seed) (right : Bool) : Pair :=
  if right then (s.d,s.e) else (s.a,s.b)

def Seed.opposite (s : Seed) (right : Bool) : ℚ :=
  if right then s.c else s.f

def delta (s : Seed) (right : Bool) (p : Pair) : ℚ := (s.start right).1^3-p.1^3

def sideValue (s : Seed) (right : Bool) (p : Pair) : ℚ :=
  (s.opposite right)^3+delta s right p

def validSide (s : Seed) (right : Bool) (p : Pair) : Prop :=
  delta s right p ≠ 0 ∧ 0 < p.1 ∧ 0 < p.2 ∧ 0 < sideValue s right p

instance (s : Seed) (right : Bool) (p : Pair) : Decidable (validSide s right p) := by
  unfold validSide
  infer_instance

def move (s : Seed) (right : Bool) (w : Word) : Option ℚ := do
  let p ← arm (s.start right) (s.g,s.h) w
  if decide (validSide s right p) && passes (sideValue s right p) && cubeRat (sideValue s right p)
  then some (delta s right p) else none

theorem side_test_complete (s : Seed) (right : Bool) (w : Word) {p : Pair}
    (h : arm (s.start right) (s.g,s.h) w=some p) (hp : validSide s right p)
    {z : ℚ} (hz : z^3=sideValue s right p) :
    move s right w=some (delta s right p) := by
  have hm := passes_cube z
  have hc := cubeRat_of_cube z
  rw [hz] at hm hc
  simp [move,h,hp,hm,hc]

def moves (s : Seed) (right : Bool) : List ℚ := words.filterMap (move s right)

def joint (s : Seed) : Bool :=
  let left := moves s false
  let right := moves s true
  left.all (fun a => right.all (fun b => decide (a+b=0)))

def seeds (k : Fin 4) : List OMA.WitnessMovingHalfBands.Trial :=
  OMA.WitnessMovingHalfBands.labels.filterMap (OMA.WitnessMovingHalfBands.trial k)

def tests (t : OMA.WitnessMovingHalfBands.Trial) : Bool :=
  joint (orient t false) && joint (orient t true)

def Seed.values (s : Seed) (a b : ℚ) : Fin 3 → Fin 3 → ℚ :=
  ![![s.a^3-a,s.b^3-a,s.c^3+b],
    ![s.d^3-b,s.e^3-b,s.f^3+a],![s.g^3,s.h^3,s.hole+a+b]]

def Seed.square (s : Seed) (a b : ℚ) : Fin 3 → Fin 3 → ℚ :=
  let g := s.values a b
  ![![g 1 2,g 0 1,g 2 0],![g 0 0,g 2 2,g 1 1],![g 2 1,g 1 0,g 0 2]]

theorem preserves_sums (s : Seed) (a b : ℚ) :
    (∀ i, ∑ j, s.square a b i j=∑ j, s.square 0 0 i j) ∧
    (∀ j, ∑ i, s.square a b i j=∑ i, s.square 0 0 i j) := by
  constructor <;> intro i <;> fin_cases i <;>
    simp [Seed.square,Seed.values,Fin.sum_univ_three] <;> ring

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked (k : Fin 4) :
    (seeds k).length=(![5,13,17,13] : Fin 4 → ℕ) k ∧ (seeds k).all tests=true := by
  fin_cases k <;> decide +kernel

theorem zero_shift (k : Fin 4) (l : OMA.WitnessMovingHalfBands.Label) (tr : Bool)
    {t : OMA.WitnessMovingHalfBands.Trial}
    (hL : l∈OMA.WitnessMovingHalfBands.labels)
    (ht : OMA.WitnessMovingHalfBands.trial k l=some t)
    {w v : Word} (hw : IsMixed w) (hv : IsMixed v)
    {a b : ℚ} (ha : move (orient t tr) false w=some a)
    (hb : move (orient t tr) true v=some b) : a+b=0 := by
  have hs : t∈seeds k := List.mem_filterMap.mpr ⟨l,hL,ht⟩
  have h := List.all_eq_true.mp (checked k).2 t hs
  have hh : joint (orient t tr)=true := by
    cases tr
    · exact (Bool.and_eq_true_iff.mp h).1
    · exact (Bool.and_eq_true_iff.mp h).2
  have hm : a∈moves (orient t tr) false :=
    List.mem_filterMap.mpr ⟨w,(words_exact _ _).mpr hw,ha⟩
  have hn : b∈moves (orient t tr) true :=
    List.mem_filterMap.mpr ⟨v,(words_exact _ _).mpr hv,hb⟩
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hh a hm) b hn)

theorem no_completion (k : Fin 4) (l : OMA.WitnessMovingHalfBands.Label) (tr : Bool)
    {t : OMA.WitnessMovingHalfBands.Trial}
    (hL : l∈OMA.WitnessMovingHalfBands.labels)
    (ht : OMA.WitnessMovingHalfBands.trial k l=some t)
    {w v : Word} (hw : IsMixed w) (hv : IsMixed v)
    {a b : ℚ} (ha : move (orient t tr) false w=some a)
    (hb : move (orient t tr) true v=some b) :
    ¬ ∃ z : ℚ, z^3=t.ninth+a+b := by
  have e := zero_shift k l tr hL ht hw hv ha hb
  rw [add_assoc,e,add_zero]
  rcases l with ⟨c,i,w⟩
  exact OMA.WitnessMovingHalfBands.no_completion k c i w
    ((OMA.WitnessMovingHalfBands.labels_exact c i w).mp hL) ht

def control : Option (Option ℚ × Option ℚ) :=
  (OMA.WitnessMovingHalfBands.trial 1 (0,0,(1,-1))).map fun t =>
    (move (orient t true) false (1,-1),move (orient t true) true (1,1))

theorem control_checked : control=some (some (-317386944),some 317386944) := by
  decide +kernel

end OMA.WitnessPairedSwitches

#print axioms OMA.WitnessPairedSwitches.side_test_complete
#print axioms OMA.WitnessPairedSwitches.preserves_sums
#print axioms OMA.WitnessPairedSwitches.checked
#print axioms OMA.WitnessPairedSwitches.zero_shift
#print axioms OMA.WitnessPairedSwitches.no_completion
#print axioms OMA.WitnessPairedSwitches.control_checked
