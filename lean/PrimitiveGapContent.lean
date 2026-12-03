import PrimitiveRootGrid
import RationalGapDenominator

/-! A primitive grid bounds the common inert and ramified part of its axis offsets
by the root span in each direction. -/

namespace OMA.SemiMagicCubes.PrimitiveRoots

open ResearchClaims

/-- A common divisor of the four independent cube offsets with primes inert or
ramified in the Eisenstein integers forces four separate positive mixed differences. -/
theorem common_gap_span {g : Grid ℤ} (hg : SortedRootGrid g) (hu : Primitive g)
    {N : ℤ} (hr : ∀ i, N ∣ g i 0 ^ 3 - g 0 0 ^ 3)
    (hc : ∀ j, N ∣ g 0 j ^ 3 - g 0 0 ^ 3)
    (hs : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ N → p % 3 = 2 ∨ p = 3) :
    4 * N ^ 2 < (if (3 : ℤ) ∣ N then 9 else 1) *
      min (g 0 2 - g 0 0) (g 2 0 - g 0 0) := by
  let K : ℤ := if (3 : ℤ) ∣ N then 3 else 1
  have hK : (K = 3 ∧ (3 : ℤ) ∣ N) ∨ (K = 1 ∧ ¬ (3 : ℤ) ∣ N) := by
    by_cases h : (3 : ℤ) ∣ N <;> simp [K, h]
  have hK2 : (if (3 : ℤ) ∣ N then 9 else 1) = K ^ 2 := by
    by_cases h : (3 : ℤ) ∣ N <;> norm_num [K, h]
  have hpos : 0 < K ^ 2 := by rcases hK with ⟨h,_⟩ | ⟨h,_⟩ <;> norm_num [h]
  have at_base (i j : Fin 3) : N ∣ g i j ^ 3 - g 0 0 ^ 3 := by
    have e : g i j ^ 3 - g 0 0 ^ 3 =
        (g i 0 ^ 3 - g 0 0 ^ 3) + (g 0 j ^ 3 - g 0 0 ^ 3) := by
      linarith only [hg.2.2.2.2 i j]
    rw [e]
    exact dvd_add (hr i) (hc j)
  have gaps (i j k l : Fin 3) : N ∣ g i j ^ 3 - g k l ^ 3 := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (at_base i j) (at_base k l)
  have rect (i k j l : Fin 3) (hik : i < k) (hjl : j < l) :
      N ^ 2 ≤ K ^ 2 * (g i l + g k j - g i j - g k l) := by
    apply RationalGapDenominator.rect_bound (hg.2.1 i j)
      (hg.2.2.1 i hjl) (hg.2.2.2.1 j hik) _ (gaps i l i j) (gaps k j i j) _ hK
    · linarith only [hg.2.2.2.2 i j, hg.2.2.2.2 k l, hg.2.2.2.2 i l, hg.2.2.2.2 k j]
    · intro p hp hpN
      exact ⟨hs p hp hpN, primitive_units_of_gap_content hg hu hp
        (fun x => hpN.trans (hr x)) (fun y => hpN.trans (hc y)) i j⟩
  have outside : 4 * N ^ 2 ≤ K ^ 2 * (g 0 2 + g 2 0 - g 0 0 - g 2 2) := by
    linarith only [rect 0 1 0 1 (by decide) (by decide), rect 0 1 1 2 (by decide) (by decide),
      rect 1 2 0 1 (by decide) (by decide), rect 1 2 1 2 (by decide) (by decide)]
  rw [hK2]
  apply lt_of_le_of_lt outside (mul_lt_mul_of_pos_left (lt_min _ _) hpos)
  · have := hg.2.2.1 2 (show (0 : Fin 3) < 2 by decide)
    omega
  · have : g 0 2 < g 2 2 := hg.2.2.2.1 2 (by decide)
    omega

/-- A necessary condition involving only the four independent cube offsets and their
common divisor. Both outer cube gaps must pass the stated lower bound. -/
theorem common_gap_cube_span {g : Grid ℤ} (hg : SortedRootGrid g) (hu : Primitive g)
    {N : ℤ} (hr : ∀ i, N ∣ g i 0 ^ 3 - g 0 0 ^ 3)
    (hc : ∀ j, N ∣ g 0 j ^ 3 - g 0 0 ^ 3)
    (hs : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ N → p % 3 = 2 ∨ p = 3) :
    let c : ℤ := if (3 : ℤ) ∣ N then 9 else 1
    (c + 4 * N ^ 2) ^ 3 < c ^ 3 * (1 + min (g 0 2 ^ 3 - g 0 0 ^ 3)
      (g 2 0 ^ 3 - g 0 0 ^ 3)) := by
  let c : ℤ := if (3 : ℤ) ∣ N then 9 else 1
  have cpos : 0 < c := by dsimp [c]; split <;> decide
  have hroot := common_gap_span hg hu hr hc hs
  change 4 * N ^ 2 < c * _ at hroot
  have one_axis (b : ℤ) (hab : g 0 0 < b)
      (hmin : min (g 0 2 - g 0 0) (g 2 0 - g 0 0) ≤ b - g 0 0) :
      (c + 4 * N ^ 2) ^ 3 < c ^ 3 * (1 + (b ^ 3 - g 0 0 ^ 3)) := by
    have h := hroot.trans_le (mul_le_mul_of_nonneg_left hmin cpos.le)
    have lin : c + 4 * N ^ 2 < c * (1 + (b - g 0 0)) := by linarith
    have cube : (c + 4 * N ^ 2) ^ 3 < (c * (1 + (b - g 0 0))) ^ 3 :=
      (Odd.strictMono_pow (by decide : Odd 3)) lin
    rw [mul_pow] at cube
    apply cube.trans_le (mul_le_mul_of_nonneg_left _ (pow_nonneg cpos.le 3))
    have ha := hg.2.1 0 0
    have remainder : 0 ≤ 3 * (b - g 0 0) * (g 0 0 - 1) * (b + 1) := by
      have h1 : 0 ≤ g 0 0 - 1 := by omega
      have h2 : 0 ≤ b - g 0 0 := by omega
      have h3 : 0 ≤ b + 1 := by omega
      positivity
    nlinarith only [remainder]
  change _ < c ^ 3 * _
  rcases le_total (g 0 2 ^ 3 - g 0 0 ^ 3) (g 2 0 ^ 3 - g 0 0 ^ 3) with h | h
  · rw [min_eq_left h]
    exact one_axis _ (hg.2.2.1 0 (by decide)) (min_le_left _ _)
  · rw [min_eq_right h]
    exact one_axis _ (hg.2.2.2.1 0 (by decide)) (min_le_right _ _)

#print axioms common_gap_cube_span
#print axioms common_gap_span

end OMA.SemiMagicCubes.PrimitiveRoots
