import AxialGapSearch
import SmallGapCertificate

/-! The first difference with three representations cannot occur on either axis of a grid. -/

namespace OMA.SemiMagicCubes.FirstAxialGap

open AxialSearch ResearchClaims SmallGapCertificate

theorem pairs_3367 {a b : ℕ} (ha : 0 < a) (hab : a < b) (he : b^3 = a^3 + 3367) :
    (a = 2 ∧ b = 15) ∨ (a = 9 ∧ b = 16) ∨ (a = 33 ∧ b = 34) := by
  have step : (a+1)^3 ≤ b^3 := Nat.pow_le_pow_left hab 3
  have aBound : a < 34 := by nlinarith
  have aCube : a^3 ≤ 33^3 := Nat.pow_le_pow_left (by omega) 3
  have bCube : b^3 < 35^3 := by omega
  have bBound : b < 35 := lt_of_pow_lt_pow_left₀ 3 (by positivity) bCube
  have cert : ∀ i : Fin 34, ∀ j : Fin 35, 0 < i.val → j.val^3 = i.val^3 + 3367 →
      (i.val = 2 ∧ j.val = 15) ∨ (i.val = 9 ∧ j.val = 16) ∨ (i.val = 33 ∧ j.val = 34) := by
    decide +kernel
  exact cert ⟨a, aBound⟩ ⟨b, bBound⟩ ha he

/-- The perpendicular difference between the first two lower roots would be 721. -/
theorem no_horizontal_3367 {g : Grid ℤ} (hg : SortedRootGrid g)
    (i j k : Fin 3) (hjk : j < k) : (g i k)^3 - (g i j)^3 ≠ 3367 := by
  intro he
  obtain ⟨x, y, mono, pairs, perpendicular⟩ := perpendicular_starts_of_grid hg i j k hjk
  rw [he] at pairs
  have starts (t : Fin 3) : x t = 2 ∨ x t = 9 ∨ x t = 33 := by
    obtain ⟨hp, hs, hc⟩ := pairs t
    rcases pairs_3367 hp hs hc with h | h | h <;> omega
  have h01 : x 0 < x 1 := mono (by decide)
  have h12 : x 1 < x 2 := mono (by decide)
  have h0 := starts 0
  have h1 := starts 1
  have h2 := starts 2
  have low : x 0 = 2 := by omega
  have middle : x 1 = 9 := by omega
  have impossible := perpendicular 0 1 (by decide)
  rw [low, middle] at impossible
  exact no_three_starts_below 721 (by decide) impossible

theorem axial_gaps_gt_3367 {g : Grid ℤ} (hg : SortedRootGrid g)
    (i j k : Fin 3) (hjk : j < k) :
    3367 < (g i k)^3 - (g i j)^3 ∧ 3367 < (g k i)^3 - (g j i)^3 := by
  obtain ⟨hl, vl⟩ := axial_gap_lower_bound (L := 3367) (fun _ h => least_three_starts.2 h) hg i j k hjk
  exact ⟨lt_of_le_of_ne hl (Ne.symm (no_horizontal_3367 hg i j k hjk)),
    lt_of_le_of_ne vl (Ne.symm (no_horizontal_3367 (transpose_grid hg) i j k hjk))⟩

#print axioms pairs_3367
#print axioms axial_gaps_gt_3367

end OMA.SemiMagicCubes.FirstAxialGap
