import WitnessPairClosureFresh0
import WitnessPairClosureFresh1
import WitnessPairClosureFresh2
import WitnessPairClosureFresh3
import WitnessPairClosureP1930
import WitnessPairClosureP1931
import WitnessPairClosureP1932
import WitnessPairClosureP1933
import WitnessPairClosureP1934
import WitnessPairClosureP1935
import WitnessPairClosureR120
import WitnessPairClosureR121
import WitnessPairClosureR122
import WitnessPairClosureR123
import WitnessPairClosureR124
import WitnessPairClosureR125

/-! Complete checks assembled from the finite two-roster certificates. -/

namespace OMA.WitnessPairClosure

open OMA.WitnessVaryingTrades
open OMA.WitnessRationalSupport (line no_grid_on_peels)

private theorem totals_perm {L M : List Grid} (h : L.Perm M) : totals L = totals M := by
  dsimp only [totals]
  have hp := h.map count
  rw [(hp.map Prod.fst).sum_eq,(hp.map (fun q => q.2.1)).sum_eq,(hp.map (fun q => q.2.2)).sum_eq]

private theorem totals_append (L M : List Grid) : totals (L++M) =
    ((totals L).1+(totals M).1,(totals L).2.1+(totals M).2.1,(totals L).2.2+(totals M).2.2) := by
  simp [totals,List.sum_append]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem fresh_cover : block fresh 0 ++ block fresh 1 ++ block fresh 2 ++ block fresh 3 = sortedGrids fresh := by
  have hl := (sortedGrids_perm fresh).length_eq.trans search_counts.1
  calc
    _ = (sortedGrids fresh).take 8 := by
      simp only [block,Nat.reduceMul,List.drop_zero,← List.append_assoc,← List.take_add,Nat.reduceAdd]
    _ = _ := List.take_of_length_le hl.le

theorem fresh_counts : totals (candidates fresh) = (2520,2140,0) := by
  rw [← totals_perm (sortedGrids_perm fresh),← fresh_cover]
  simp only [totals_append,fresh0_counts,fresh1_counts,fresh2_counts,fresh3_counts]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem p193_cover : block p193 0 ++ block p193 1 ++ block p193 2 ++ block p193 3 ++ block p193 4 ++ block p193 5 = sortedGrids p193 := by
  have hl := (sortedGrids_perm p193).length_eq.trans search_counts.2.1
  calc
    _ = (sortedGrids p193).take 12 := by
      simp only [block,Nat.reduceMul,List.drop_zero,← List.append_assoc,← List.take_add,Nat.reduceAdd]
    _ = _ := List.take_of_length_le hl.le

theorem p193_counts : totals (candidates p193) = (1472,1243,0) := by
  rw [← totals_perm (sortedGrids_perm p193),← p193_cover]
  simp only [totals_append,p1930_counts,p1931_counts,p1932_counts,p1933_counts,p1934_counts,p1935_counts]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem r12_cover : block r12 0 ++ block r12 1 ++ block r12 2 ++ block r12 3 ++ block r12 4 ++ block r12 5 = sortedGrids r12 := by
  have hl := (sortedGrids_perm r12).length_eq.trans search_counts.2.2.1
  calc
    _ = (sortedGrids r12).take 12 := by
      simp only [block,Nat.reduceMul,List.drop_zero,← List.append_assoc,← List.take_add,Nat.reduceAdd]
    _ = _ := List.take_of_length_le hl.le

theorem r12_counts : totals (candidates r12) = (1786,1557,0) := by
  rw [← totals_perm (sortedGrids_perm r12),← r12_cover]
  simp only [totals_append,r120_counts,r121_counts,r122_counts,r123_counts,r124_counts,r125_counts]

private theorem each_zero {α : Type} {L : List α} {f : α → ℕ} (h : (L.map f).sum=0)
    {a : α} (ha : a ∈ L) : f a=0 := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    have hsum : f b+(L.map f).sum=0 := h
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact ih (by omega) ha

theorem hits_empty {g : Grid} (hg : g ∈ allCandidates) : hits (total g) (rosterOf g) = ∅ := by
  obtain ⟨b,hb,hg⟩ := List.mem_flatMap.mp hg
  have hcount : (totals (candidates b)).2.2=0 := by
    simp [bases] at hb
    rcases hb with rfl | rfl | rfl
    · rw [fresh_counts]
    · rw [p193_counts]
    · rw [r12_counts]
  have hsum : (((candidates b).map count).map (fun q => q.2.2)).sum=0 := hcount
  rw [List.map_map] at hsum
  exact Finset.card_eq_zero.mp (each_zero hsum hg)

theorem no_completion {g : Grid} (hg : g ∈ allCandidates) {u v w : ℚ}
    (hp : (u,v) ∈ unjoined (rosterOf g)) (hw : 0<w) (hwu : w≠u) (hwv : w≠v)
    (hS : u^3+v^3+w^3=total g) : False := by
  have h := completion_in_hits hp hw hwu hwv hS
  rw [hits_empty hg] at h
  simp at h

private theorem line_of_joined {g : Grid} (hg : g ∈ allCandidates) {u v w : ℚ}
    (huv : u≠v) (hS : u^3+v^3+w^3=total g)
    (hjoin : ∃ E ∈ rosterOf g, u∈E ∧ v∈E) :
    ({u,v,w} : Finset ℚ) ∈ rosterOf g := by
  obtain ⟨E,hE,hu,hv⟩ := hjoin
  have hvalid := List.all_eq_true.mp (List.all_eq_true.mp line_sums_checked g hg) E hE
  simp only [testLine,Bool.and_eq_true,decide_eq_true_eq] at hvalid
  have hv' : v ∈ E.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv,hv⟩
  have card : ((E.erase u).erase v).card=1 := by
    rw [Finset.card_erase_of_mem hv',Finset.card_erase_of_mem hu,hvalid.1.1]
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp card
  have hm : q ∈ (E.erase u).erase v := by rw [hq]; simp
  have hqu := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
  have hqv := (Finset.mem_erase.mp hm).1
  have eqE : E = {u,v,q} := calc
    E = insert u (E.erase u) := (Finset.insert_erase hu).symm
    _ = insert u (insert v ((E.erase u).erase v)) := congrArg (insert u) (Finset.insert_erase hv').symm
    _ = _ := by rw [hq]
  have hu' : u ∉ ({v,q} : Finset ℚ) := by simp [huv,Ne.symm hqu]
  have hv'' : v ∉ ({q} : Finset ℚ) := by simp [Ne.symm hqv]
  have hsum := hvalid.2
  rw [eqE,Finset.sum_insert hu',Finset.sum_insert hv'',Finset.sum_singleton] at hsum
  have hqw : q^3=w^3 := by linarith only [hsum,hS]
  have eq := (Odd.strictMono_pow (R := ℚ) (show Odd 3 by decide)).injective hqw
  simpa only [eqE,eq] using hE

private theorem line_of_known_lt {g : Grid} (hg : g ∈ allCandidates) {u v w : ℚ}
    (hu : u∈knownRoots (rosterOf g)) (hv : v∈knownRoots (rosterOf g)) (h : u<v)
    (hw : 0<w) (hwu : w≠u) (hwv : w≠v) (hS : u^3+v^3+w^3=total g) :
    ({u,v,w} : Finset ℚ) ∈ rosterOf g := by
  by_cases hj : ∃ E ∈ rosterOf g, u∈E ∧ v∈E
  · exact line_of_joined hg h.ne hS hj
  · exact (no_completion hg (mem_unjoined.mpr ⟨hu,hv,h,hj⟩) hw hwu hwv hS).elim

/-- Every valid line at a searched sum with two roots in its roster is already present. -/
theorem line_of_known_pair {g : Grid} (hg : g ∈ allCandidates) {u v w : ℚ}
    (hu : u∈knownRoots (rosterOf g)) (hv : v∈knownRoots (rosterOf g)) (huv : u≠v)
    (hw : 0<w) (hwu : w≠u) (hwv : w≠v) (hS : u^3+v^3+w^3=total g) :
    ({u,v,w} : Finset ℚ) ∈ rosterOf g := by
  rcases lt_or_gt_of_ne huv with h | h
  · exact line_of_known_lt hg hu hv h hw hwu hwv hS
  · rw [Finset.insert_comm]
    exact line_of_known_lt hg hv hu h hw hwv hwu (by linarith only [hS])

/-- A square with at least two known roots in each row and column would yield six old lines. -/
theorem no_grid_with_known_pairs {g : Grid} (hg : g ∈ allCandidates)
    {m : Fin 3 → Fin 3 → ℚ} (hinj : m.Injective2) (hpos : ∀ i j, 0 < m i j)
    (hrK : ∀ i, ∃ j k, j≠k ∧ m i j ∈ knownRoots (rosterOf g) ∧ m i k ∈ knownRoots (rosterOf g))
    (hcK : ∀ j, ∃ i k, i≠k ∧ m i j ∈ knownRoots (rosterOf g) ∧ m k j ∈ knownRoots (rosterOf g))
    (hrS : ∀ i, ∑ j, (m i j)^3=total g) (hcS : ∀ j, ∑ i, (m i j)^3=total g) : False := by
  have member (f : Fin 3 → ℚ) (hf : Function.Injective f) (hp : ∀ i, 0<f i)
      (hs : ∑ i, (f i)^3=total g)
      (hk : ∃ j k, j≠k ∧ f j ∈ knownRoots (rosterOf g) ∧ f k ∈ knownRoots (rosterOf g)) :
      line f ∈ rosterOf g := by
    obtain ⟨j,k,hjk,hj,hk⟩ := hk
    have opposite : ∀ j k : Fin 3, j≠k → ∃ l, l≠j ∧ l≠k ∧
        ({j,k,l} : Finset (Fin 3)) = Finset.univ := by decide +kernel
    obtain ⟨l,hlj,hlk,he⟩ := opposite j k hjk
    have hline : line f = {f j,f k,f l} := by
      unfold line
      rw [← he]
      simp
    have hj' : j ∉ ({k,l} : Finset (Fin 3)) := by simp [hjk,Ne.symm hlj]
    have hk' : k ∉ ({l} : Finset (Fin 3)) := by simp [Ne.symm hlk]
    have hsum : (f j)^3+(f k)^3+(f l)^3=total g := by
      rw [← he] at hs
      rw [Finset.sum_insert hj',Finset.sum_insert hk',Finset.sum_singleton] at hs
      simpa only [add_assoc] using hs
    rw [hline]
    exact line_of_known_pair hg hj hk (fun h => hjk (hf h)) (hp l)
      (fun h => hlj (hf h)) (fun h => hlk (hf h)) hsum
  have rowInj (i : Fin 3) : Function.Injective (m i) := by
    intro j k h
    exact (hinj h).2
  have colInj (j : Fin 3) : Function.Injective (fun i => m i j) := by
    intro i k h
    exact (hinj h).1
  exact no_grid_on_peels hinj (of_decide_eq_true (List.all_eq_true.mp roster_peels g hg))
    (fun i => member (m i) (rowInj i) (hpos i) (hrS i) (hrK i))
    (fun j => member (fun i => m i j) (colInj j) (fun i => hpos i j) (hcS j) (hcK j))

end OMA.WitnessPairClosure

#print axioms OMA.WitnessPairClosure.fresh_counts
#print axioms OMA.WitnessPairClosure.p193_counts
#print axioms OMA.WitnessPairClosure.r12_counts
#print axioms OMA.WitnessPairClosure.hits_empty
#print axioms OMA.WitnessPairClosure.no_completion
#print axioms OMA.WitnessPairClosure.line_of_known_pair
#print axioms OMA.WitnessPairClosure.no_grid_with_known_pairs
