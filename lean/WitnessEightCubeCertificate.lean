import Mathlib

/-!
# A positive eight-cube grid, kernel-checked against the obstructions it tests

This is the smallest entry of `witness_search_eight_cube_examples.jsonl`: the corner family on the
fiber `μ = 3/4`, sign choice (+, +), `t = 5/3`.  Scaled by `333/64` it is the integer grid

    [[74,   555,  291],
     [333,  592,  394],
     [1221, 1258, ·  ]].

Build from the publication repository with `lake build +WitnessEightCubeCertificate`.

Proved here.  Every numeric fact is checked by `decide` or `norm_num`, so by the kernel.

1. `eight_cubes`: the eight entries are distinct positive integers and the grid is additive on them.
   The rectangle gives `74³ + 592³ = 555³ + 333³`, the new row `1258³ − 1221³ = 555³ − 74³`, and the
   new column `394³ − 291³ = 333³ − 74³`.
2. `ninth_not_cube`: the ninth value `1221³ + 291³ − 74³ = 1844553808` is not the cube of a rational.
   It is `6 mod 13`, and the cubes mod 13 are `0, ±1, ±5`.
3. `columns_share_gaps` and `obstructions` concern the positive 3 × 2 grid with columns
   `P₀ = (74, 333, 1221)` and `P₁ = (555, 592, 1258)`.  Its four low-degree points on the fixed-ratio
   cubic `K_r` have entries of both signs, as the theorems of `WitnessFixedRatio.lean` require:
   - the partner of `P₀` (`partner_not_pos`);
   - the chord third point of `P₀` and `P₁` (`chord_not_pos`);
   - the tangential point of `P₀` (`tangential_not_pos`);
   - the gap point `O * O` (`gap_point_not_pos`).

   None of them gives a positive third column.
-/

namespace OMA.WitnessEightCubeCertificate

theorem int_cube_of_rat_cube {M : ℤ} {r : ℚ} (h : (M : ℚ) = r ^ 3) : ∃ k : ℤ, M = k ^ 3 := by
  have hden : r.den ^ 3 = 1 := by rw [← Rat.den_pow, ← h, Rat.den_intCast]
  have h1 : r.den = 1 := by
    rcases Nat.pow_eq_one.mp hden with h1 | h1
    · exact h1
    · omega
  refine ⟨r.num, ?_⟩
  have hr : (r.num : ℚ) = r := Rat.coe_int_num_of_den_eq_one h1
  have hM : (M : ℚ) = (r.num : ℚ) ^ 3 := by rw [hr]; exact h
  exact_mod_cast hM

theorem not_rat_cube_of_zmod {p : ℕ} {M : ℤ} (hnc : ∀ x : ZMod p, x ^ 3 ≠ (M : ZMod p)) :
    ¬ ∃ r : ℚ, (M : ℚ) = r ^ 3 := by
  rintro ⟨r, hr⟩
  obtain ⟨k, rfl⟩ := int_cube_of_rat_cube hr
  exact hnc k (by push_cast; ring)

theorem eight_cubes :
    ([74, 555, 291, 333, 592, 394, 1221, 1258] : List ℕ).Nodup ∧
      (∀ x ∈ ([74, 555, 291, 333, 592, 394, 1221, 1258] : List ℕ), 0 < x) ∧
      (74 : ℤ) ^ 3 + 592 ^ 3 = 555 ^ 3 + 333 ^ 3 ∧ (1258 : ℤ) ^ 3 - 1221 ^ 3 = 555 ^ 3 - 74 ^ 3 ∧
      (394 : ℤ) ^ 3 - 291 ^ 3 = 333 ^ 3 - 74 ^ 3 := by
  refine ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩

/-- The ninth cell would be the real cube root of this integer; it is not a rational cube. -/
theorem ninth_not_cube : ¬ ∃ r : ℚ, (((1221 : ℤ) ^ 3 + 291 ^ 3 - 74 ^ 3 : ℤ) : ℚ) = r ^ 3 := by
  apply not_rat_cube_of_zmod (p := 13)
  have h6 : ((((1221 : ℤ) ^ 3 + 291 ^ 3 - 74 ^ 3 : ℤ)) : ZMod 13) = 6 := by decide
  rw [h6]
  decide

theorem columns_share_gaps :
    (592 : ℤ) ^ 3 - 555 ^ 3 = 333 ^ 3 - 74 ^ 3 ∧ (1258 : ℤ) ^ 3 - 555 ^ 3 = 1221 ^ 3 - 74 ^ 3 := by
  norm_num

/-- The four low-degree points of `K_r : (D₂ − D₁)X³ − D₂Y³ + D₁Z³ = 0`,
`D₁ = 333³ − 74³`, `D₂ = 1221³ − 74³`, have entries of both signs. -/
theorem obstructions :
    -- partner of `P₀`
    ((74 : ℤ) ^ 2 - 333 * 1221 < 0 ∧ 0 < (333 : ℤ) ^ 2 - 1221 * 74) ∧
    -- chord third point `d₂ P₀ − d₁ P₁`
    (0 < (((1221 ^ 3 - 74 ^ 3) - (333 ^ 3 - 74 ^ 3)) * 555 ^ 2 * 74 + (-(1221 ^ 3 - 74 ^ 3)) * 592 ^ 2 * 333 +
            (333 ^ 3 - 74 ^ 3) * 1258 ^ 2 * 1221 : ℤ) * 74 -
          (((1221 ^ 3 - 74 ^ 3) - (333 ^ 3 - 74 ^ 3)) * 74 ^ 2 * 555 + (-(1221 ^ 3 - 74 ^ 3)) * 333 ^ 2 * 592 +
            (333 ^ 3 - 74 ^ 3) * 1221 ^ 2 * 1258 : ℤ) * 555 ∧
      (((1221 ^ 3 - 74 ^ 3) - (333 ^ 3 - 74 ^ 3)) * 555 ^ 2 * 74 + (-(1221 ^ 3 - 74 ^ 3)) * 592 ^ 2 * 333 +
            (333 ^ 3 - 74 ^ 3) * 1258 ^ 2 * 1221 : ℤ) * 333 -
          (((1221 ^ 3 - 74 ^ 3) - (333 ^ 3 - 74 ^ 3)) * 74 ^ 2 * 555 + (-(1221 ^ 3 - 74 ^ 3)) * 333 ^ 2 * 592 +
            (333 ^ 3 - 74 ^ 3) * 1221 ^ 2 * 1258 : ℤ) * 592 < 0) ∧
    -- tangential point of `P₀`
    ((74 : ℤ) * ((-(1221 ^ 3 - 74 ^ 3)) * 333 ^ 3 - (333 ^ 3 - 74 ^ 3) * 1221 ^ 3) < 0 ∧
      0 < (333 : ℤ) * ((333 ^ 3 - 74 ^ 3) * 1221 ^ 3 - ((1221 ^ 3 - 74 ^ 3) - (333 ^ 3 - 74 ^ 3)) * 74 ^ 3)) ∧
    -- gap point `O * O`
    (-((333 : ℤ) ^ 3 - 74 ^ 3 + (1221 ^ 3 - 74 ^ 3)) < 0 ∧
      0 < 2 * ((1221 : ℤ) ^ 3 - 74 ^ 3) - (333 ^ 3 - 74 ^ 3)) := by
  norm_num

end OMA.WitnessEightCubeCertificate

#print axioms OMA.WitnessEightCubeCertificate.eight_cubes
#print axioms OMA.WitnessEightCubeCertificate.ninth_not_cube
#print axioms OMA.WitnessEightCubeCertificate.columns_share_gaps
#print axioms OMA.WitnessEightCubeCertificate.obstructions
