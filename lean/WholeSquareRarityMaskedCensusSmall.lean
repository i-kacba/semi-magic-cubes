import WholeSquareRarityMaskedCensus

/-! Kernel arithmetic checks for the fixed cap. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def b0 : List Core := [⟨1,9,10,12⟩, ⟨2,9,15,16⟩, ⟨2,15,33,34⟩, ⟨2,18,20,24⟩]
private theorem b0_row : countList 200 b0 .row = ⟨7,0,0⟩ := by decide +kernel
private theorem b0_column : countList 200 b0 .column = ⟨45,0,0⟩ := by decide +kernel
private theorem b0_interior : countList 200 b0 .interior = ⟨350,0,0⟩ := by decide +kernel

private def b1 : List Core := [⟨3,22,59,60⟩, ⟨3,27,30,36⟩, ⟨4,18,30,32⟩, ⟨4,36,40,48⟩]
private theorem b1_row : countList 200 b1 .row = ⟨882,0,0⟩ := by decide +kernel
private theorem b1_column : countList 200 b1 .column = ⟨2052,5,0⟩ := by decide +kernel
private theorem b1_interior : countList 200 b1 .interior = ⟨6303,1,0⟩ := by decide +kernel

private def b2 : List Core := [⟨5,45,50,60⟩, ⟨6,27,45,48⟩, ⟨8,29,50,53⟩, ⟨9,16,33,34⟩]
private theorem b2_row : countList 200 b2 .row = ⟨2355,0,0⟩ := by decide +kernel
private theorem b2_column : countList 200 b2 .column = ⟨9028,11,0⟩ := by decide +kernel
private theorem b2_interior : countList 200 b2 .interior = ⟨14995,12,0⟩ := by decide +kernel

private def b3 : List Core := [⟨9,22,57,58⟩, ⟨10,19,24,27⟩, ⟨12,31,33,40⟩, ⟨12,38,43,51⟩]
private theorem b3_row : countList 200 b3 .row = ⟨1451,0,0⟩ := by decide +kernel
private theorem b3_column : countList 200 b3 .column = ⟨3068,0,0⟩ := by decide +kernel
private theorem b3_interior : countList 200 b3 .interior = ⟨9897,0,0⟩ := by decide +kernel

private def b4 : List Core := [⟨17,24,54,55⟩, ⟨17,26,36,39⟩, ⟨20,38,48,54⟩]
private theorem b4_row : countList 200 b4 .row = ⟨500,0,0⟩ := by decide +kernel
private theorem b4_column : countList 200 b4 .column = ⟨3408,0,0⟩ := by decide +kernel
private theorem b4_interior : countList 200 b4 .interior = ⟨5734,0,0⟩ := by decide +kernel

private def roster : List Core := b0 ++ b1 ++ b2 ++ b3 ++ b4

private theorem roster_nodup : roster.Nodup := by decide +kernel

private theorem roster_same_set : (cores 60).toFinset = roster.toFinset := by
  decide +kernel

private theorem roster_perm : (cores 60).Perm roster := by
  apply (List.perm_ext_iff_of_nodup (core_no_duplicates 60) roster_nodup).mpr
  intro k
  simpa only [List.mem_toFinset] using
    (congrArg (fun s : Finset Core => k ∈ s) roster_same_set).to_iff

private theorem transfer (B : ℕ) (s : Region) :
    countList B (cores 60) s = countList B roster s :=
  tally_perm (roster_perm.map _)

theorem small_exact_row : scanList 200 (cores 60) .row = ⟨5195,0,0⟩ := by
  rw [← count_exact (by decide : 200 ≤ 700), transfer]
  simp only [roster, count_append, b0_row, b1_row, b2_row, b3_row, b4_row] <;> decide +kernel

#print axioms small_exact_row

theorem small_exact_column : scanList 200 (cores 60) .column = ⟨17601,16,0⟩ := by
  rw [← count_exact (by decide : 200 ≤ 700), transfer]
  simp only [roster, count_append, b0_column, b1_column, b2_column, b3_column, b4_column] <;> decide +kernel

#print axioms small_exact_column

theorem small_exact_interior : scanList 200 (cores 60) .interior = ⟨37279,13,0⟩ := by
  rw [← count_exact (by decide : 200 ≤ 700), transfer]
  simp only [roster, count_append, b0_interior, b1_interior, b2_interior, b3_interior, b4_interior] <;> decide +kernel

#print axioms small_exact_interior

end OMA.SemiMagicCubes.WholeSquareRarityMaskedCensus
