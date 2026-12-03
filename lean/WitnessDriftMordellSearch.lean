import WitnessSynchronizedBandShiftData
import WitnessMovingEdgeTwists
import WitnessDiagonalGapMWLattice
import ExclusiveDiagonalReduction

/-! A finite signed Mordell–Weil sieve on the outer gap of the four R79 bands. -/

namespace OMA.WitnessDriftMordellSearch

open OMA.WitnessSynchronizedBandShift (Roster reports)
open OMA.SemiMagicCubes.ExclusiveDiagonalMW (addN negN mulN)
open OMA.WitnessDiagonalGapMWLattice (cubeMask cubeMask_eq)
open OMA.WitnessMovingEdgeTwists (encode decode multiple)
open OMA.WitnessScoreFibres (mordellAdd)
open OMA.WitnessCubeClassJoin (cubeRat cubeRat_of_cube)

abbrev Word := ℤ × ℤ
abbrev Pt := ℚ × ℚ
abbrev RP := Option (ℕ × ℕ)

def band (k : Fin 4) : Roster := reports[k.val]!
def base (k : Fin 4) (i : Fin 3) : ℤ × ℤ :=
  let (a,b) := (band k).2.2.1 i
  (a,b)

def H (k : Fin 4) : ℤ := (base k 2).1^3-(base k 0).1^3
def M (k : Fin 4) : ℤ := (base k 1).1^3-(base k 0).1^3

def pairAt (k : Fin 4) (second : Bool) : ℤ × ℤ :=
  if second then ((base k 0).2,(base k 2).2) else ((base k 0).1,(base k 2).1)

def mark (k : Fin 4) (second : Bool) : Pt :=
  let (a,b) := pairAt k second
  encode (H k) (a,b)

def places (k : Fin 4) : List ℕ :=
  ![[19,37,61,67,73,103,127,139,151],
    [37,43,61,73,79,97,103,109,157],
    [43,67,73,97,103,109,127,139,151,157],
    [13,19,79,97,103,109,151,157,163,181,193]] k

def redMark (k : Fin 4) (p : ℕ) (second : Bool) : RP :=
  let (x,y) := mark k second
  let res := fun q : ℚ => ((q.num : ZMod p) * (q.den : ZMod p)⁻¹).val
  some (res x,res y)

def orbitTable (p : ℕ) (R : RP) (B : ℕ) : List RP :=
  (List.replicate B ()).scanl (fun Q _ => addN p Q R) none

def table (p : ℕ) (R : RP) : List RP := orbitTable p R 32

theorem fold_multiples (p : ℕ) (R : RP) (n : ℕ) :
    (List.replicate n ()).foldl (fun Q _ => addN p Q R) none=mulN p R n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (List.replicate (n+1) ()).foldl (fun Q _ => addN p Q R) none=mulN p R (n+1)
    rw [List.replicate_add,List.foldl_append,ih]
    rfl

theorem orbit_lookup (p : ℕ) (R : RP) (n B : ℕ) (h : n ≤ B) :
    ((orbitTable p R B)[n]?).getD none=mulN p R n := by
  simp [orbitTable,h,fold_multiples]

theorem table_lookup (p : ℕ) (R : RP) (n : ℕ) (h : n ≤ 32) :
    ((table p R)[n]?).getD none=mulN p R n := orbit_lookup p R n 32 h

def localMultiple (p : ℕ) (L : List RP) (n : ℤ) : RP :=
  let Q := L[n.natAbs]?.getD none
  if n < 0 then negN p Q else Q

def redWord (k : Fin 4) (p : ℕ) : Word → RP :=
  let A := table p (redMark k p false)
  let B := table p (redMark k p true)
  fun w => addN p (localMultiple p A w.1) (localMultiple p B w.2)

/-- The numerator after multiplying the midpoint value by the cube of 6X. -/
def midPoly {R : Type*} [CommRing R] (h m x y : R) : R :=
  (-y-36*h)^3+216*m*x^3

def passes (k : Fin 4) (p : ℕ) : Word → Bool :=
  let reduce := redWord k p
  let mask := cubeMask p
  fun w =>
    match reduce w with
    | none => true
    | some (x,y) => mask.testBit (midPoly (H k) (M k) x y%(p:ℤ)).toNat

def coordinates : List ℤ := (List.range 65).map fun (n : ℕ) => (n:ℤ)-32
def radius (w : Word) : ℕ := w.1.natAbs+w.2.natAbs
def labels : List Word := coordinates.flatMap fun n =>
  (coordinates.map fun j => (n,j)).filter (fun w => decide (radius w ≤ 32))

theorem coordinate_mem (n : ℤ) (h : n.natAbs ≤ 32) : n∈coordinates := by
  have hi : (n+32).toNat < 65 := by omega
  unfold coordinates
  refine List.mem_map.mpr ⟨(n+32).toNat,List.mem_range.mpr hi,?_⟩
  omega

theorem labels_exact (w : Word) : w∈labels ↔ radius w ≤ 32 := by
  constructor
  · intro hm
    obtain ⟨_,_,hh⟩ := List.mem_flatMap.mp hm
    exact of_decide_eq_true (List.mem_filter.mp hh).2
  · rcases w with ⟨n,j⟩
    intro h
    have hn := coordinate_mem n (by unfold radius at h; omega)
    have hj := coordinate_mem j (by unfold radius at h; omega)
    exact List.mem_flatMap.mpr ⟨n,hn,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨j,hj,rfl⟩,decide_eq_true h⟩⟩

def sieve (k : Fin 4) (P : List ℕ) (L : List Word) : List Word :=
  P.foldl (fun xs p => xs.filter (passes k p)) L

theorem sieve_exact (k : Fin 4) (P : List ℕ) (L : List Word) (w : Word) :
    w∈sieve k P L ↔ w∈L ∧ ∀ p∈P, passes k p w=true := by
  induction P generalizing L with
  | nil => simp [sieve]
  | cons p P ih =>
    change w∈sieve k P (L.filter (passes k p)) ↔ w∈L ∧ ∀ q∈p::P, passes k q w=true
    rw [ih,List.mem_filter]
    simp only [List.forall_mem_cons]
    tauto

def known : List Word := [(0,0),(0,1),(1,0)]

def valid (k : Fin 4) (p : ℕ) : Prop :=
  Nat.Prime p ∧ 3 < p ∧ H k%(p:ℤ) ≠ 0 ∧
  ∀ second : Bool, (mark k second).1.den%p ≠ 0

instance (k : Fin 4) (p : ℕ) : Decidable (valid k p) := by
  unfold valid
  infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem band_data (k : Fin 4) :
    0 < M k ∧ M k < H k ∧
      (base k 2).2^3-(base k 0).2^3=H k ∧
      (base k 1).2^3-(base k 0).2^3=M k := by
  fin_cases k <;> decide +kernel

theorem valid_table : (List.finRange 4).all (fun k =>
    (places k).all (fun p => decide (valid k p)))=true := by
  decide +kernel

theorem valid_place {k : Fin 4} {p : ℕ} (h : p∈places k) : valid k p :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp valid_table k (by simp)) p h)

theorem label_count : labels.length=2113 := by decide +kernel

theorem closed_0 : sieve 0 (places 0) labels=known := by decide +kernel
theorem closed_1 : sieve 1 (places 1) labels=known := by decide +kernel
theorem closed_2 : sieve 2 (places 2) labels=known := by decide +kernel
theorem closed_3 : sieve 3 (places 3) labels=known := by decide +kernel

theorem closed (k : Fin 4) : sieve k (places k) labels=known := by
  fin_cases k
  · exact closed_0
  · exact closed_1
  · exact closed_2
  · exact closed_3

theorem surviving_words (k : Fin 4) (w : Word) (h : radius w ≤ 32)
    (hp : ∀ p∈places k, passes k p w=true) : w∈known := by
  rw [← closed k]
  exact (sieve_exact k _ _ w).mpr ⟨(labels_exact w).mpr h,hp⟩

def rationalPoint (k : Fin 4) (w : Word) : Option Pt :=
  mordellAdd (multiple (mark k false) w.1) (multiple (mark k true) w.2)

def candidate (k : Fin 4) (w : Word) : Option Pt := do
  let R ← rationalPoint k w
  if R.1=0 then none else some (decode (H k) R)

theorem exact_replay (k : Fin 4) :
    candidate k (0,0)=none ∧
      candidate k (1,0)=some (((base k 0).1:ℚ),((base k 2).1:ℚ)) ∧
      candidate k (0,1)=some (((base k 0).2:ℚ),((base k 2).2:ℚ)) := by
  fin_cases k <;> decide +kernel

theorem no_distinct_candidate (k : Fin 4) (w : Word) (h : radius w ≤ 32)
    (hp : ∀ p∈places k, passes k p w=true)
    {r : Pt} (hre : candidate k w=some r) :
    r.1=(base k 0).1 ∨ r.1=(base k 0).2 := by
  have hw := surviving_words k w h hp
  rcases exact_replay k with ⟨h0,h1,h2⟩
  simp only [known,List.mem_cons,List.mem_nil_iff,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · rw [h0] at hre
    contradiction
  · rw [h2] at hre
    cases hre
    exact Or.inr rfl
  · rw [h1] at hre
    cases hre
    exact Or.inl rfl

end OMA.WitnessDriftMordellSearch

#print axioms OMA.WitnessDriftMordellSearch.labels_exact
#print axioms OMA.WitnessDriftMordellSearch.valid_place
#print axioms OMA.WitnessDriftMordellSearch.closed
#print axioms OMA.WitnessDriftMordellSearch.no_distinct_candidate
