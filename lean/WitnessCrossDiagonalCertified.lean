import WitnessCrossDiagonalFresh0
import WitnessCrossDiagonalFresh1
import WitnessCrossDiagonalFresh2
import WitnessCrossDiagonalFresh3
import WitnessCrossDiagonalP1930
import WitnessCrossDiagonalP1931
import WitnessCrossDiagonalP1932
import WitnessCrossDiagonalP1933
import WitnessCrossDiagonalR120
import WitnessCrossDiagonalR121
import WitnessCrossDiagonalR122
import WitnessCrossDiagonalR123

/-! Complete exclusion for the declared mixed words on the three R24 controls. -/

namespace OMA.WitnessCrossDiagonal

open OMA.WitnessRankTwo (Point)
open OMA.WitnessVaryingTrades (Grid allCandidates freshControl_mem p193Control_mem r12Control_mem)

theorem inputs_mem {g : Grid} (h : g ∈ inputs) : g ∈ allCandidates := by
  simp [inputs] at h
  rcases h with rfl | rfl | rfl
  · exact freshControl_mem
  · exact p193Control_mem
  · exact r12Control_mem

private theorem unpack {L : List Cross} {n p o : ℕ}
    (h : metrics L=(n,p,o,0) ∧ L.all crossOK=true) :
    (metrics L).2.2.2=0 ∧ L.all crossOK=true := by
  exact ⟨congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) h.1,h.2⟩

theorem checked_at {g : Grid} (hg : g ∈ inputs) (i : Fin 4) :
    (metrics (block g i.val)).2.2.2=0 ∧ (block g i.val).all crossOK=true := by
  simp [inputs] at hg
  rcases hg with rfl | rfl | rfl
  · fin_cases i
    · exact unpack fresh0_checked
    · exact unpack fresh1_checked
    · exact unpack fresh2_checked
    · exact unpack fresh3_checked
  · fin_cases i
    · exact unpack p1930_checked
    · exact unpack p1931_checked
    · exact unpack p1932_checked
    · exact unpack p1933_checked
  · fin_cases i
    · exact unpack r120_checked
    · exact unpack r121_checked
    · exact unpack r122_checked
    · exact unpack r123_checked

theorem cross_valid {g : Grid} (hg : g ∈ inputs) {L : List Cross} (hL : L ∈ blocks g)
    {C : Cross} (hC : C ∈ L) :
    balanced C ∧ (fixedRoots C).Nodup ∧ ∀ x ∈ fixedRoots C, 0<x := by
  obtain ⟨i,rfl⟩ := block_coverage hL
  exact valid_cross_of_check (List.all_eq_true.mp (checked_at hg i).2 C hC)

theorem no_open_cube {g : Grid} (hg : g ∈ inputs) {L : List Cross} (hL : L ∈ blocks g)
    {C : Cross} (hC : C ∈ L) {q : Point} (hq : q ∈ diagonals C)
    (hx : 0 < q.1) (ht : 0 < q.2) (hd : (known C q).Nodup)
    (hy : 0 < yValue C q) (hz : 0 < zValue C q) :
    ¬ ((∃ y : ℚ, y^3=yValue C q) ∨ ∃ z : ℚ, z^3=zValue C q) := by
  obtain ⟨i,rfl⟩ := block_coverage hL
  exact fun hc => no_possible_of_count (checked_at hg i).1 hC hq
    (possible_of_one_cube hx ht hd hy hz hc)

theorem no_complete {g : Grid} (hg : g ∈ inputs) {L : List Cross} (hL : L ∈ blocks g)
    {C : Cross} (hC : C ∈ L) {q : Point} (hq : q ∈ diagonals C)
    {y z : ℚ} (hx : 0 < q.1) (ht : 0 < q.2) (hy : 0 < y) (hz : 0 < z)
    (hd : (known C q ++ [y,z]).Nodup) (hY : y^3=yValue C q) (hZ : z^3=zValue C q) :
    False :=
  no_open_cube hg hL hC hq hx ht (List.nodup_append.mp hd).1
    (hY ▸ pow_pos hy _) (hZ ▸ pow_pos hz _) (Or.inl ⟨y,hY⟩)

end OMA.WitnessCrossDiagonal

#print axioms OMA.WitnessCrossDiagonal.inputs_mem
#print axioms OMA.WitnessCrossDiagonal.checked_at
#print axioms OMA.WitnessCrossDiagonal.cross_valid
#print axioms OMA.WitnessCrossDiagonal.no_open_cube
#print axioms OMA.WitnessCrossDiagonal.no_complete
