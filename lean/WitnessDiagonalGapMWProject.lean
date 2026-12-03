import WitnessDiagonalGapMWRefineControls

/-! The exact full CRT exclusion on the marked h=9/11 subgroup. -/

namespace OMA.WitnessDiagonalGapMWProject

open OMA.WitnessDiagonalGapMWLattice
open OMA.WitnessDiagonalGapMWRefine (rowsLow)

def closingTail : List Row := ([
  (367,96,192,1,4),(271,128,128,1,2),(277,18,144,3,1),(2539,72,432,1,3),
  (487,240,48,5,1),(139,80,16,1,1),(1459,24,720,1,5),(67,40,10,1,1),
  (313,160,40,1,1),(61,30,10,1,1),(13,10,10,1,1),(3187,12,28,1,7),
  (331,6,56,1,1),(307,42,42,7,1),(151,42,42,1,1)
  ] : List Spec).map (row first)

def closure : List Row := rowsLow++closingTail

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem closing_orders : closingTail.all (verified first)=true := by decide +kernel

theorem closure_valid : Valid 1 1 closure := by decide +kernel

theorem closure_profile (tr : Bool) : Profile tr closure := by
  unfold Profile
  cases tr <;> decide +kernel

theorem closure_empty (tr : Bool) :
    let s := scan tr closure
    s.m=40320 ∧ s.n=120960 ∧ s.classes=[] := by
  cases tr <;> decide +kernel

theorem marked_subgroup_excluded (n j : ℤ) (tr : Bool) :
    passesBox closure (n,j,tr)≠true := by
  intro h
  have p := closure_profile tr
  have hm := (scan_signed tr closure closure_valid p.1 p.2.1 p.2.2 n j).mpr
    (List.all_eq_true.mp h)
  have he : (scan tr closure).classes=[] := (closure_empty tr).2.2
  simp only [he,List.not_mem_nil] at hm

end OMA.WitnessDiagonalGapMWProject

#print axioms OMA.WitnessDiagonalGapMWProject.closing_orders
#print axioms OMA.WitnessDiagonalGapMWProject.closure_valid
#print axioms OMA.WitnessDiagonalGapMWProject.closure_profile
#print axioms OMA.WitnessDiagonalGapMWProject.closure_empty
#print axioms OMA.WitnessDiagonalGapMWProject.marked_subgroup_excluded

