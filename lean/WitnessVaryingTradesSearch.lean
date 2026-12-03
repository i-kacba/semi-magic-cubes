import WitnessVaryingTrades

/-! Complete checks of the named varying-sum rosters and their four-cycle corners. -/

namespace OMA.WitnessVaryingTrades

open OMA.WitnessRankTwoGap (cubeRat cubeRat_pow)
open OMA.WitnessRationalSupport (Peels line no_grid_on_peels)

def rosterOf (g : Grid) : List (Finset ℚ) := (extraLines g ++ baseLines g).eraseDups

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem distinct_totals : (allCandidates.map total).Nodup := by decide +kernel

private theorem unique_total {L : List Grid} (h : (L.map total).Nodup) {g q : Grid}
    (hg : g ∈ L) (hq : q ∈ L) (hs : total g=total q) : g=q := by
  induction L generalizing g q with
  | nil => simp at hg
  | cons a L ih =>
    have hn := List.nodup_cons.mp (show (total a :: L.map total).Nodup from h)
    rcases List.mem_cons.mp hg with rfl | hgt
    · rcases List.mem_cons.mp hq with rfl | hqt
      · rfl
      · exact (hn.1 (List.mem_map.mpr ⟨q,hqt,hs.symm⟩)).elim
    · rcases List.mem_cons.mp hq with rfl | hqt
      · exact (hn.1 (List.mem_map.mpr ⟨g,hgt,hs⟩)).elim
      · exact ih hn.2 hgt hqt hs

theorem roster_at_total {S : ℚ} {g : Grid} (hg : g ∈ allCandidates) (hs : total g=S)
    {E : Finset ℚ} (hE : E ∈ roster S) : E ∈ rosterOf g := by
  have hub (q : Grid) (hq : q ∈ atSum S) : q=g := by
    have h := List.mem_filter.mp hq
    exact unique_total distinct_totals h.1 hg ((beq_iff_eq.mp h.2).trans hs.symm)
  apply List.mem_eraseDups.mpr
  have h := List.mem_append.mp (List.mem_eraseDups.mp hE)
  rcases h with h | h
  · obtain ⟨q,hq,hE⟩ := List.mem_flatMap.mp h
    exact List.mem_append.mpr (Or.inl (hub q hq ▸ hE))
  · obtain ⟨q,hq,hE⟩ := List.mem_flatMap.mp h
    exact List.mem_append.mpr (Or.inr (hub q hq ▸ hE))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem corners_ok : allCandidates.all (fun g => !cubeRat (corner g)) = true := by decide +kernel

theorem no_corner_cube {g : Grid} (hg : g ∈ allCandidates) :
    ¬ ∃ x : ℚ, x^3=corner g := by
  rintro ⟨x,hx⟩
  have h := List.all_eq_true.mp corners_ok g hg
  simp [← hx,cubeRat_pow] at h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem roster_peels : allCandidates.all (fun g => decide (Peels (rosterOf g))) = true := by decide +kernel

theorem no_trade_at_sum {S : ℚ} (hs : S ∈ sums) {m : Fin 3 → Fin 3 → ℚ} (hinj : m.Injective2)
    (hr : ∀ i, line (m i) ∈ roster S) (hc : ∀ j, line (fun i => m i j) ∈ roster S) : False := by
  obtain ⟨g,hg,hS⟩ := List.mem_map.mp (List.mem_eraseDups.mp hs)
  have h := of_decide_eq_true (List.all_eq_true.mp roster_peels g hg)
  exact no_grid_on_peels hinj h
    (fun i => roster_at_total hg hS (hr i)) (fun j => roster_at_total hg hS (hc j))

def testLine (S : ℚ) (E : Finset ℚ) : Bool :=
    decide (E.card=3) && decide (∀ r ∈ E, 0<r) && decide (∑ x ∈ E, x^3=S)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem line_sums_checked : allCandidates.all (fun g => (rosterOf g).all (testLine (total g))) = true := by
  decide +kernel

def testContacts (g : Grid) (E : Finset ℚ) : Bool :=
  (baseLines g).contains E || decide ((contacts E (rosterOf g)).card ≤ 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem contacts_checked : allCandidates.all (fun g => (rosterOf g).all (testContacts g)) = true := by
  decide +kernel

/-- Every generated line in a cycle with distinct contacts must be one of the four marked lines. -/
theorem marked_of_two_contacts {g : Grid} {E F G : Finset ℚ} {x y : ℚ}
    (hg : g ∈ allCandidates) (hE : E ∈ rosterOf g) (hF : F ∈ rosterOf g) (hG : G ∈ rosterOf g)
    (hf : F ≠ E) (hh : G ≠ E) (hx : x∈E ∩ F) (hy : y∈E ∩ G) (hne : x ≠ y) :
    E ∈ baseLines g := by
  by_contra hb
  have he := List.all_eq_true.mp (List.all_eq_true.mp contacts_checked g hg) E hE
  have card : (contacts E (rosterOf g)).card ≤ 1 := by
    simpa [testContacts,List.contains_iff_mem,hb] using he
  have hx' := mem_contacts (Finset.mem_inter.mp hx).1 hF hf (Finset.mem_inter.mp hx).2
  have hy' := mem_contacts (Finset.mem_inter.mp hy).1 hG hh (Finset.mem_inter.mp hy).2
  have hsub : ({x,y} : Finset ℚ) ⊆ contacts E (rosterOf g) := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> assumption
  have hc := Finset.card_le_card hsub
  simp [hne] at hc
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem search_counts : (candidates fresh).length=8 ∧ (candidates p193).length=12 ∧ (candidates r12).length=12 ∧
    sums.length=32 ∧ ((candidates fresh).map (fun g => (rosterOf g).length)).sum=108 ∧
    ((candidates p193).map (fun g => (rosterOf g).length)).sum=106 ∧
    ((candidates r12).map (fun g => (rosterOf g).length)).sum=115 ∧
    (allCandidates.filter (fun g => !(bases.map total).contains (total g))).length=29 := by
  decide +kernel

end OMA.WitnessVaryingTrades

#print axioms OMA.WitnessVaryingTrades.distinct_totals
#print axioms OMA.WitnessVaryingTrades.roster_at_total
#print axioms OMA.WitnessVaryingTrades.corners_ok
#print axioms OMA.WitnessVaryingTrades.no_corner_cube
#print axioms OMA.WitnessVaryingTrades.roster_peels
#print axioms OMA.WitnessVaryingTrades.no_trade_at_sum
#print axioms OMA.WitnessVaryingTrades.line_sums_checked
#print axioms OMA.WitnessVaryingTrades.contacts_checked
#print axioms OMA.WitnessVaryingTrades.marked_of_two_contacts
#print axioms OMA.WitnessVaryingTrades.search_counts
