import WitnessDriftMordellBridge

/-! Joining two adjacent-gap coefficient diamonds by their middle residue signatures. -/

namespace OMA.WitnessAdjacentMordellJoin

open OMA.WitnessDriftMordellSearch (Word Pt RP base H M radius table localMultiple)
open OMA.WitnessMovingEdgeTwists (encode decode multiple)
open OMA.WitnessScoreFibres (mordellAdd)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW (addN)

-- The side flag is false for the left gap and true for the right gap.
def gap (k : Fin 4) (s : Bool) : ℤ := if s then H k-M k else M k
def root (k : Fin 4) (second : Bool) (i : Fin 3) : ℤ :=
  if second then (base k i).2 else (base k i).1

def markedPair (k : Fin 4) (s second : Bool) : Pt :=
  if s then (root k second 1,root k second 2)
  else (root k second 0,root k second 1)

def mark (k : Fin 4) (s second : Bool) : Pt := encode (gap k s) (markedPair k s second)

def places (k : Fin 4) : List ℕ :=
  ![[5,11,13,17,19,23],[17,19,23,29],[5,17,23,29,41],[13,17,19,23,29]] k

def modRat (p : ℕ) (q : ℚ) : ZMod p := (q.num : ZMod p)*(q.den : ZMod p)⁻¹
def ratKey (p : ℕ) (q : ℚ) : ℕ :=
  if q.den%p=0 then p else (modRat p q).val

def redMark (k : Fin 4) (p : ℕ) (s second : Bool) : RP :=
  let (x,y) := mark k s second
  some ((modRat p x).val,(modRat p y).val)

def redWord (k : Fin 4) (p : ℕ) (s : Bool) : Word → RP :=
  let A := table p (redMark k p s false)
  let B := table p (redMark k p s true)
  fun w => addN p (localMultiple p A w.1) (localMultiple p B w.2)

def signedGap (k : Fin 4) (s : Bool) : ℤ := if s then -36*gap k s else 36*gap k s

def projectKey (k : Fin 4) (p : ℕ) (s : Bool) : RP → ℕ
  | none => p
  | some (x,y) =>
    if x=0 then p else
      (((signedGap k s : ZMod p)-(y:ZMod p))*(6*(x:ZMod p))⁻¹).val

def localKey (k : Fin 4) (p : ℕ) (s : Bool) : Word → ℕ :=
  let R := redWord k p s
  fun w => projectKey k p s (R w)

def memRange : List ℤ := (List.range 25).map fun (i : ℕ) => (i:ℤ)-12
def labels : List Word := memRange.flatMap fun i =>
  (memRange.map fun j => (i,j)).filter (fun w => decide (radius w ≤ 12))

theorem mem_coord (i : ℤ) (h : i.natAbs ≤ 12) : i∈memRange := by
  have hi : (i+12).toNat < 25 := by omega
  unfold memRange
  refine List.mem_map.mpr ⟨(i+12).toNat,List.mem_range.mpr hi,?_⟩
  omega

theorem words_exact (w : Word) : w∈labels ↔ radius w ≤ 12 := by
  constructor
  · intro hm
    obtain ⟨_,_,hh⟩ := List.mem_flatMap.mp hm
    exact of_decide_eq_true (List.mem_filter.mp hh).2
  · rcases w with ⟨i,j⟩
    intro h
    have hi := mem_coord i (by unfold radius at h; omega)
    have hj := mem_coord j (by unfold radius at h; omega)
    exact List.mem_flatMap.mpr ⟨i,hi,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨j,hj,rfl⟩,decide_eq_true h⟩⟩

def signature (k : Fin 4) (s : Bool) (w : Word) : List ℕ :=
  (places k).map fun p => localKey k p s w

def keyed (k : Fin 4) (s : Bool) : List (Word × List ℕ) :=
  labels.map fun w => (w,signature k s w)

def pairOutput (a b : Word × List ℕ) : Option (Word × Word) :=
  if a.2=b.2 then some (a.1,b.1) else none

theorem pair_output_exact (a b : Word × List ℕ) (w v : Word) :
    pairOutput a b=some (w,v) ↔ a.1=w ∧ b.1=v ∧ a.2=b.2 := by
  by_cases h : a.2=b.2 <;> simp [pairOutput,h,Prod.mk.injEq]

def joined (k : Fin 4) : List (Word × Word) :=
  let L := keyed k false
  let R := keyed k true
  L.flatMap fun r => R.filterMap (pairOutput r)

theorem join_exact (k : Fin 4) (w v : Word) :
    (w,v)∈joined k ↔ radius w ≤ 12 ∧ radius v ≤ 12 ∧ signature k false w=signature k true v := by
  constructor
  · intro hm
    obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hm
    obtain ⟨b,hbt,h⟩ := List.mem_filterMap.mp hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hbt
    rcases (pair_output_exact _ _ _ _).mp h with ⟨rfl,rfl,e⟩
    exact ⟨(words_exact _).mp hi,(words_exact _).mp hj,e⟩
  · rintro ⟨hw,hv,he⟩
    refine List.mem_flatMap.mpr ⟨(w,signature k false w),?_,?_⟩
    · exact List.mem_map.mpr ⟨w,(words_exact _).mpr hw,rfl⟩
    · refine List.mem_filterMap.mpr ⟨(v,signature k true v),?_,(pair_output_exact _ _ _ _).mpr ?_⟩
      · exact List.mem_map.mpr ⟨v,(words_exact _).mpr hv,rfl⟩
      · exact ⟨rfl,rfl,he⟩

def goodPlace (k : Fin 4) (p : ℕ) : Prop :=
  Nat.Prime p ∧ 3 < p ∧ ∀ s : Bool, gap k s%(p:ℤ) ≠ 0 ∧
    ∀ second : Bool, (mark k s second).1.den%p ≠ 0

instance (k : Fin 4) (p : ℕ) : Decidable (goodPlace k p) := by
  unfold goodPlace
  infer_instance

def oldWords : List (Word × Word) :=
  [((0,0),(0,0)),((0,1),(0,1)),((1,0),(1,0))]

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem gap_verified (k : Fin 4) (s : Bool) (r : Bool) :
    0 < gap k s ∧ (markedPair k s r).2^3-(markedPair k s r).1^3=(gap k s:ℚ) := by
  fin_cases k <;> cases s <;> cases r <;> decide +kernel

theorem good_places : (List.finRange 4).all (fun k =>
    (places k).all (fun p => decide (goodPlace k p)))=true := by
  decide +kernel

theorem valid (k : Fin 4) (p : ℕ) (h : p∈places k) : goodPlace k p :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp good_places k (by simp)) p h)

theorem word_count : labels.length=313 := by decide +kernel
theorem joined_0 : joined 0=oldWords := by decide +kernel
theorem joined_1 : joined 1=oldWords := by decide +kernel
theorem joined_2 : joined 2=oldWords := by decide +kernel
theorem joined_3 : joined 3=oldWords := by decide +kernel

theorem joined_known (k : Fin 4) : joined k=oldWords := by
  fin_cases k
  · exact joined_0
  · exact joined_1
  · exact joined_2
  · exact joined_3

def rationalPair (k : Fin 4) (s : Bool) (w : Word) : Option Pt := do
  let R ← mordellAdd (multiple (mark k s false) w.1) (multiple (mark k s true) w.2)
  if R.1=0 then none else some (decode (gap k s) R)

def controlLeft : Pt := (rationalPair 0 false (1,-2)).getD (0,0)
def controlRight : Pt := (rationalPair 0 true (1,1)).getD (0,0)

theorem control : 0 < controlLeft.1 ∧ controlLeft.1 < controlLeft.2 ∧
    0 < controlRight.1 ∧ controlRight.1 < controlRight.2 ∧
    controlLeft.2^3-controlLeft.1^3=(gap 0 false:ℚ) ∧
    controlRight.2^3-controlRight.1^3=(gap 0 true:ℚ) ∧
    ratKey 5 controlLeft.2=ratKey 5 controlRight.1 ∧
    ratKey 11 controlLeft.2=ratKey 11 controlRight.1 ∧
    ratKey 13 controlLeft.2=9 ∧ ratKey 13 controlRight.1=13 ∧
    controlLeft.2 ≠ controlRight.1 := by
  decide +kernel

end OMA.WitnessAdjacentMordellJoin

#print axioms OMA.WitnessAdjacentMordellJoin.words_exact
#print axioms OMA.WitnessAdjacentMordellJoin.join_exact
#print axioms OMA.WitnessAdjacentMordellJoin.valid
#print axioms OMA.WitnessAdjacentMordellJoin.word_count
#print axioms OMA.WitnessAdjacentMordellJoin.joined_known
#print axioms OMA.WitnessAdjacentMordellJoin.control
