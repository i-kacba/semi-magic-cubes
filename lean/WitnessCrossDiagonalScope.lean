import WitnessCrossDiagonal

/-! Coverage of the four core crossings and exact rejection of an open pair. -/

namespace OMA.WitnessCrossDiagonal

open OMA.WitnessVaryingTrades (Grid)
open OMA.WitnessRankTwo (Point)

def crossOK (C : Cross) : Bool :=
  decide (C.a^3 + C.b^3 = C.c^3 + C.d^3 ∧ (fixedRoots C).Nodup) &&
    (fixedRoots C).all (fun x => decide (0 < x))

theorem block_coverage {g : Grid} {L : List Cross} (h : L ∈ blocks g) :
    ∃ i : Fin 4, L = block g i.val := by
  simp [blocks] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

theorem block_four (g : Grid) (i : Fin 4) : (block g i.val).length=4 := by
  fin_cases i <;> rfl

theorem valid_cross_of_check {C : Cross} (h : crossOK C = true) :
    balanced C ∧ (fixedRoots C).Nodup ∧ ∀ x ∈ fixedRoots C, 0<x := by
  simp only [crossOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,fun x hx => of_decide_eq_true (List.all_eq_true.mp h.2 x hx)⟩

theorem no_possible_of_count {L : List Cross} (h : (metrics L).2.2.2=0)
    {C : Cross} {q : Point} (hC : C ∈ L) (hq : q ∈ diagonals C) :
    possible C q ≠ true := by
  have hm : (C,q) ∈ trials L := List.mem_flatMap.mpr ⟨C,hC,List.mem_map.mpr ⟨q,hq,rfl⟩⟩
  intro hp
  have hmem : (C,q) ∈ (trials L).filter (fun t => possible t.1 t.2) := List.mem_filter.mpr ⟨hm,hp⟩
  have he : (trials L).filter (fun t => possible t.1 t.2) = [] :=
    List.length_eq_zero_iff.mp h
  simp [he] at hmem

end OMA.WitnessCrossDiagonal

#print axioms OMA.WitnessCrossDiagonal.block_coverage
#print axioms OMA.WitnessCrossDiagonal.block_four
#print axioms OMA.WitnessCrossDiagonal.valid_cross_of_check
#print axioms OMA.WitnessCrossDiagonal.no_possible_of_count
