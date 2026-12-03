import WholeSquareRarityMaskedSparseA
import WholeSquareRarityMaskedSparseB1
import WholeSquareRarityMaskedSparseB2
import WholeSquareRarityMaskedSparseB3
import WholeSquareRarityMaskedSparseC1
import WholeSquareRarityMaskedSparseC2
import WholeSquareRarityMaskedSparseC3
import WholeSquareRarityMaskedSparseRoster

namespace OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus.Sparse
open OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus

def entries : List Entry :=
  partA ++ partB1 ++ partB2 ++ partB3 ++ partC1 ++ partC2 ++ partC3

theorem entries_checked : entries.all Entry.checked = true := by
  simp [entries, partA_checked, partB1_checked, partB2_checked, partB3_checked,
    partC1_checked, partC2_checked, partC3_checked]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem entries_roster : checkedRoster.Perm (entries.map Entry.core) := by
  have hn : checkedRoster.Nodup := roster_exact ▸ core_no_duplicates 180
  have h : (entries.map Entry.core).Nodup := by decide +kernel
  have hset : checkedRoster.toFinset = (entries.map Entry.core).toFinset := by decide +kernel
  apply (List.perm_ext_iff_of_nodup hn h).mpr
  intro k
  simpa only [List.mem_toFinset] using
    (congrArg (fun s : Finset Core => k ∈ s) hset).to_iff

private theorem roster_union (s : Region) :
    (scanList 700 (cores 180) s).anyHit = unionList 700 entries s := by
  rw [← count_exact (by decide : 700 ≤ 700), roster_exact]
  have p := entries_roster.map (fun k => countCore 700 k s)
  unfold countList
  rw [tally_perm p]
  exact (union_list_exact (by decide : 700 ≤ 700) entries_checked s).symm

theorem union_append (B : ℕ) (xs ys : List Entry) (s : Region) :
    unionList B (xs ++ ys) s = unionList B xs s + unionList B ys s := by
  simp [unionList]

theorem row_union_803 : (scanList 700 (cores 180) .row).anyHit = 803 := by
  rw [roster_union]
  simp only [entries, union_append, partA_row, partB1_row, partB2_row, partB3_row,
    partC1_row, partC2_row, partC3_row]

theorem column_union_2024 : (scanList 700 (cores 180) .column).anyHit = 2024 := by
  rw [roster_union]
  simp only [entries, union_append, partA_column, partB1_column, partB2_column, partB3_column,
    partC1_column, partC2_column, partC3_column]

#print axioms entries_roster
#print axioms row_union_803
#print axioms column_union_2024

end OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus.Sparse
