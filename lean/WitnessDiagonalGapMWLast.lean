import WitnessDiagonalGapMWProjectNew

/-! Full CRT closure of the marked h=35/79 subgroup. -/

namespace OMA.WitnessDiagonalGapMWLast

open OMA.WitnessDiagonalGapMWLattice
open OMA.WitnessDiagonalGapMWProject (newFiber)

def places : List Row := ([
  (7,6,6,6,6),(331,24,2,4,1),(211,96,6,4,1),(751,96,16,1,8),
  (31,16,16,1,1),(277,144,16,3,1),(61,16,32,1,2),(1399,240,24,5,1),
  (1429,40,120,1,5),(997,24,80,1,1),(349,10,10,1,1),(67,10,40,1,1),
  (43,20,5,1,1),(397,6,35,1,7),(757,100,50,5,5)
  ] : List Spec).map (row newFiber)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem orders : places.all (verified newFiber)=true := by decide +kernel

theorem valid_places : Valid 1 1 places := by decide +kernel

theorem profile (tr : Bool) : Profile tr places := by
  unfold Profile
  cases tr <;> decide +kernel

theorem empty (tr : Bool) :
    let s := scan tr places
    s.m=7200 ∧ s.n=16800 ∧ s.classes=[] := by
  cases tr <;> decide +kernel

theorem no_marked_word (n j : ℤ) (tr : Bool) :
    passesBox places (n,j,tr)≠true := by
  intro h
  have p := profile tr
  have hm := (scan_signed tr places valid_places p.1 p.2.1 p.2.2 n j).mpr
    (List.all_eq_true.mp h)
  have he : (scan tr places).classes=[] := (empty tr).2.2
  simp only [he,List.not_mem_nil] at hm

end OMA.WitnessDiagonalGapMWLast

#print axioms OMA.WitnessDiagonalGapMWLast.orders
#print axioms OMA.WitnessDiagonalGapMWLast.valid_places
#print axioms OMA.WitnessDiagonalGapMWLast.profile
#print axioms OMA.WitnessDiagonalGapMWLast.empty
#print axioms OMA.WitnessDiagonalGapMWLast.no_marked_word

