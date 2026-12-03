import WholeSquareTrades
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Positive and negative controls for the equal-sum trade reduction. -/

namespace OMA.SemiMagicCubes.WholeSquareTrades

open scoped BigOperators

private def loShu : Fin 3 → Fin 3 → ℕ :=
  ![![8, 1, 6], ![3, 5, 7], ![4, 9, 2]]

theorem loShu_trade : ∃ rows cols, Trade id 15 rows cols := by
  have inj : loShu.Injective2 := by
    unfold Function.Injective2
    decide +kernel
  exact ⟨_, _, grid_to_trade (weight := id) inj (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

private def sixEdges : Finset (Finset ℕ) :=
  {{9, 51, 174}, {15, 117, 156}, {21, 32, 175},
   {57, 60, 171}, {71, 82, 165}, {78, 91, 161}}

set_option maxHeartbeats 0 in
private theorem pair_check (a b : Fin 176) :
    let c := Nat.nthRoot 3 (5401404 - a.val ^ 3 - b.val ^ 3)
    0 < a.val → a.val < b.val → b.val < c → a.val ^ 3 + b.val ^ 3 + c ^ 3 = 5401404 →
      {a.val, b.val, c} ∈ sixEdges := by
  have certificate : ∀ x y : Fin 176,
      let c := Nat.nthRoot 3 (5401404 - x.val ^ 3 - y.val ^ 3)
      0 < x.val → x.val < y.val → y.val < c → x.val ^ 3 + y.val ^ 3 + c ^ 3 = 5401404 →
        {x.val, y.val, c} ∈ sixEdges := by
    decide +kernel
  exact certificate a b

private theorem triple_mem (a b c : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h : a ^ 3 + b ^ 3 + c ^ 3 = 5401404) : {a, b, c} ∈ sixEdges := by
  have hb : b < 176 := by
    by_contra! hle
    have hp : (176 : ℕ) ^ 3 ≤ b ^ 3 := by gcongr
    omega
  have hc : Nat.nthRoot 3 (5401404 - a ^ 3 - b ^ 3) = c := by
    rw [show 5401404 - a ^ 3 - b ^ 3 = c ^ 3 by omega, Nat.nthRoot_pow (by decide : 3 ≠ 0)]
  have result := pair_check ⟨a, hab.trans hb⟩ ⟨b, hb⟩
  dsimp only at result
  rw [hc] at result
  exact result ha hab hbc h

private theorem sorted_three (s : Finset ℕ) (hcard : s.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ s = {a, b, c} := by
  let f := s.orderEmbOfFin hcard
  have hImage : Finset.univ.image f = s := Finset.image_orderEmbOfFin_univ s hcard
  refine ⟨f 0, f 1, f 2, f.strictMono (by decide), f.strictMono (by decide), ?_⟩
  rw [← hImage]
  ext n
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

set_option maxHeartbeats 0 in
theorem exactly_six_disjoint_edges (s : Finset ℕ) :
    (s.card = 3 ∧ (∀ n ∈ s, 0 < n) ∧ ∑ n ∈ s, n^3 = 5401404) ↔ s ∈ sixEdges := by
  constructor
  · rintro ⟨hcard, hpos, hsum⟩
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := sorted_three s hcard
    have ha := hpos a (by simp)
    have hac := hab.trans hbc
    simp [Finset.sum_insert, hab.ne, hac.ne, hbc.ne] at hsum
    exact triple_mem a b c ha hab hbc (by omega)
  · intro hs
    have certificate : ∀ t ∈ sixEdges,
        t.card = 3 ∧ (∀ n ∈ t, 0 < n) ∧ ∑ n ∈ t, n^3 = 5401404 := by
      decide +kernel
    exact certificate s hs

theorem no_trade_at_5401404 : ¬ ∃ rows cols, Trade (fun n => n^3) 5401404 rows cols := by
  rintro ⟨rows, cols, h⟩
  have disjoint : ∀ s ∈ sixEdges, ∀ t ∈ sixEdges, s ≠ t → Disjoint s t := by
    decide +kernel
  have hr : rows 0 ∈ sixEdges :=
    (exactly_six_disjoint_edges _).mp ⟨h.rowCard 0, h.positive 0, h.rowSum 0⟩
  have hc : cols 0 ∈ sixEdges := (exactly_six_disjoint_edges _).mp
    ⟨h.colCard 0, fun n hn => by
      obtain ⟨i, hi⟩ := (h.sameSupport n).mpr ⟨0, hn⟩
      exact h.positive i n hi, h.colSum 0⟩
  have hinj : Function.Injective (fun n : ℕ => n^3) := pow_left_injective (by decide : 3 ≠ 0)
  have hcard := intersection_card_one hinj h 0 0
  rw [Finset.disjoint_iff_inter_eq_empty.mp (disjoint _ hr _ hc (h.noShared 0 0))] at hcard
  simp at hcard

/-- The published Boyer ninth value is strictly between consecutive integral cubes. -/
theorem boyer_missing_not_cube : ¬ ∃ n : ℕ, n^3 = 235788435 := by
  rw [Nat.exists_pow_eq_iff' (by decide : 3 ≠ 0)]
  decide +kernel

#print axioms loShu_trade
#print axioms exactly_six_disjoint_edges
#print axioms no_trade_at_5401404
#print axioms boyer_missing_not_cube

end OMA.SemiMagicCubes.WholeSquareTrades
