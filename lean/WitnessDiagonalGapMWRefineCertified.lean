import WitnessDiagonalGapMWRefine

/-! Complete refinements on the two R66 lattices. -/

namespace OMA.WitnessDiagonalGapMWRefine

open OMA.WitnessDiagonalGapMWLattice

def highTail : List Row := ([
  (1759,450,300,1,1),(1627,135,135,1,1),(1447,40,360,1,1),
  (1123,192,144,1,1),(331,160,160,1,2)] : List Spec).map (row second)

def lowTail : List Row := ([(2281,128,6,1,1),(1951,6,144,1,2)] : List Spec).map (row first)

def rowsHigh : List Row := secondRows++highTail
def rowsLow : List Row := firstRows++lowTail
def lowExtra : List Row := [row first (1459,24,720,1,1),row first (1033,48,44,1,1)]

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem periods : highTail.all (verified second)=true ∧
    (lowTail++lowExtra).all (verified first)=true := by decide +kernel

theorem valid_refined : Valid 1 1 rowsHigh ∧ Valid 1 1 rowsLow := by decide +kernel

theorem profiles_refined (tr : Bool) : Profile tr rowsHigh ∧ Profile tr rowsLow := by
  unfold Profile
  cases tr <;> decide +kernel

def atMost (s : State) (tr : Bool) (bound : ℕ) : List Word :=
  (representatives s tr).filter fun w => decide (height w≤bound)

theorem nearest_high_old :
    let a := atMost (scan false secondRows) false 1107
    let b := atMost (scan true secondRows) true 1034
    a.length=2 ∧ (1107,-665,false)∈a ∧ (1107,775,false)∈a ∧ b=[(-118,1034,true)] := by
  decide +kernel

theorem high_result (tr : Bool) :
    let s := scan tr rowsHigh
    s.m=43200 ∧ s.n=21600 ∧ s.classes=[] := by
  cases tr <;> decide +kernel

theorem high_exclusion (n j : ℤ) (tr : Bool) :
    passesBox rowsHigh (n,j,tr)≠true := by
  intro h
  have p := (profiles_refined tr).1
  have hm := (scan_signed tr rowsHigh valid_refined.1 p.1 p.2.1 p.2.2 n j).mpr
    (List.all_eq_true.mp h)
  have he : (scan tr rowsHigh).classes=[] := (high_result tr).2.2
  simp only [he,List.not_mem_nil] at hm

def Scope (w : Word) : Prop :=
  8<height w ∧ height w≤36 ∧ 3≤w.2.1.natAbs

instance (w : Word) : Decidable (Scope w) := by unfold Scope; infer_instance

def newWords (tr : Bool) : List Word :=
  (representatives (scan tr rowsLow) tr).filter fun w => decide (Scope w)

def smallRoster : List Word :=
  [(-35,29,true),(-23,-31,false),(-23,29,true),(-14,-22,true),
   (-12,8,true),(-3,-16,false),(-3,20,false),(1,-23,false),(10,-16,false),
   (12,6,true),(33,-32,false),(33,-31,true),(33,-19,false),(33,-13,false),
   (33,17,true),(34,13,false)]

theorem low_periods (tr : Bool) : (scan tr rowsLow).m=384 ∧ (scan tr rowsLow).n=144 := by
  cases tr <;> decide +kernel

theorem bounded_hit (n j : ℤ) (tr : Bool) (hs : Scope (n,j,tr))
    (h : passesBox rowsLow (n,j,tr)=true) :
    (n,j,tr)∈newWords tr := by
  have hb : max n.natAbs j.natAbs≤36 := hs.2.1
  have hx : 2*n.natAbs<(scan tr rowsLow).m := by rw [(low_periods tr).1]; omega
  have hy : 2*j.natAbs<(scan tr rowsLow).n := by rw [(low_periods tr).2]; omega
  have hm := (small_word tr rowsLow valid_refined.2 (profiles_refined tr).2 n j hx hy).mp h
  exact List.mem_filter.mpr ⟨hm,decide_eq_true hs⟩

set_option maxRecDepth 32768 in
theorem low_counts :
    (scan false rowsLow).classes.length=118 ∧ (scan true rowsLow).classes.length=97 := by
  constructor <;> decide +kernel

set_option maxRecDepth 32768 in
theorem low_roster (tr : Bool) :
    (newWords tr).all (fun w => smallRoster.contains w)=true := by
  cases tr <;> decide +kernel

theorem roster_exact :
    smallRoster.length=16 ∧
      smallRoster.all (fun w => decide (Scope w) && passesBox rowsLow w)=true := by
  decide +kernel

theorem bounded_refinement :
    (restrictBox smallRoster (lowExtra.take 1)).length=4 ∧
    restrictBox smallRoster lowExtra=[] := by decide +kernel

theorem low_exclusion (n j : ℤ) (tr : Bool) (hs : Scope (n,j,tr)) :
    ¬ (passesBox rowsLow (n,j,tr)=true ∧ passesBox lowExtra (n,j,tr)=true) := by
  rintro ⟨h,he⟩
  have hm := bounded_hit n j tr hs h
  have hr : (n,j,tr)∈smallRoster := List.contains_iff_mem.mp
    (List.all_eq_true.mp (low_roster tr) _ hm)
  have hh := (mem_restrictBox smallRoster lowExtra _).mpr ⟨hr,he⟩
  simp only [bounded_refinement.2,List.not_mem_nil] at hh

end OMA.WitnessDiagonalGapMWRefine

#print axioms OMA.WitnessDiagonalGapMWRefine.periods
#print axioms OMA.WitnessDiagonalGapMWRefine.profiles_refined
#print axioms OMA.WitnessDiagonalGapMWRefine.nearest_high_old
#print axioms OMA.WitnessDiagonalGapMWRefine.high_result
#print axioms OMA.WitnessDiagonalGapMWRefine.high_exclusion
#print axioms OMA.WitnessDiagonalGapMWRefine.bounded_hit
#print axioms OMA.WitnessDiagonalGapMWRefine.low_counts
#print axioms OMA.WitnessDiagonalGapMWRefine.low_roster
#print axioms OMA.WitnessDiagonalGapMWRefine.roster_exact
#print axioms OMA.WitnessDiagonalGapMWRefine.bounded_refinement
#print axioms OMA.WitnessDiagonalGapMWRefine.low_exclusion

