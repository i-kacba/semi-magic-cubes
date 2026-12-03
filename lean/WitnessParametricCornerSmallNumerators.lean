import WitnessParametricCorner

namespace OMA.WitnessParametricCorner

open WitnessTwistedCubic

def scaledCorner (k n : ℤ) : ℤ :=
  (k * (n ^ 4 + 4 * k * n ^ 3 - 3 * k ^ 2 * n ^ 2 - 3 * k ^ 4)) ^ 3
    + (2 * n ^ 3 * (n ^ 2 + 2 * k ^ 2)) ^ 3 - (2 * k * n ^ 2 * (n ^ 2 - k * n + 3 * k ^ 2)) ^ 3

def scaledApprox (k n : ℤ) : ℤ :=
  24 * n ^ 3 * (n ^ 2 + 2 * k ^ 2) - 7 * k ^ 3 * n ^ 2 + 36 * k ^ 4 * n - 29 * k ^ 5

theorem scaled_clear (k n : ℤ) (hk : k ≠ 0) (hn : n ≠ 0) :
    (scaledCorner k n : ℚ) = (2 * (k : ℚ) * (n : ℚ) ^ 4) ^ 3 * cornerZero ((k : ℚ) / n) := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  unfold scaledCorner cornerZero uX vY a0
  push_cast
  field_simp
  ring

theorem scaled_upper (k n : ℤ) (hk : 0 < k) (hn : 2 * k ≤ n) :
    12 ^ 3 * scaledCorner k n < scaledApprox k n ^ 3 := by
  let d := n - 2 * k
  have hd : 0 ≤ d := by dsimp [d]; omega
  have hn' : n = d + 2 * k := by dsimp [d]; ring
  apply sub_pos.mp
  rw [hn']
  unfold scaledCorner scaledApprox
  ring_nf
  positivity

private theorem scaled_lower_two (n : ℤ) (hn : 256 ≤ n) :
    (scaledApprox 2 n - 1) ^ 3 < 12 ^ 3 * scaledCorner 2 n := by
  let d := n - 256
  have hd : 0 ≤ d := by dsimp [d]; omega
  have hn' : n = d + 256 := by dsimp [d]; ring
  apply sub_pos.mp
  rw [hn']
  unfold scaledCorner scaledApprox
  ring_nf
  positivity

private theorem scaled_lower_three (n : ℤ) (hn : 1793 ≤ n) :
    (scaledApprox 3 n - 1) ^ 3 < 12 ^ 3 * scaledCorner 3 n := by
  let d := n - 1793
  have hd : 0 ≤ d := by dsimp [d]; omega
  have hn' : n = d + 1793 := by dsimp [d]; ring
  apply sub_pos.mp
  rw [hn']
  unfold scaledCorner scaledApprox
  ring_nf
  positivity

private theorem scaled_lower_four (n : ℤ) (hn : 8825 ≤ n) :
    (scaledApprox 4 n - 1) ^ 3 < 12 ^ 3 * scaledCorner 4 n := by
  let d := n - 8825
  have hd : 0 ≤ d := by dsimp [d]; omega
  have hn' : n = d + 8825 := by dsimp [d]; ring
  apply sub_pos.mp
  rw [hn']
  unfold scaledCorner scaledApprox
  ring_nf
  positivity

def checkSmall (k B : ℕ) : Bool :=
  (List.range B).all fun n => (n < 2 * k) || (Nat.gcd k n != 1) || certified (scaledCorner k n)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_two : checkSmall 2 256 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_three : checkSmall 3 1793 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_four : checkSmall 4 8825 = true := by decide +kernel

private theorem exclude_small_or_large {k B n : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n)
    (hred : Nat.Coprime k n) (hsmall : checkSmall k B = true)
    (hlarge : B ≤ n → (scaledApprox k n - 1) ^ 3 < 12 ^ 3 * scaledCorner k n) :
    ¬ ∃ z : ℚ, cornerZero ((k : ℚ) / n) = z ^ 3 := by
  rintro ⟨z, hz⟩
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : (scaledCorner k n : ℚ) = (2 * (k : ℚ) * (n : ℚ) ^ 4 * z) ^ 3 := by
    rw [scaled_clear k n hk' hn']
    push_cast
    rw [hz]
    ring
  by_cases h : B ≤ n
  · obtain ⟨j, hj⟩ := int_cube_of_rat_cube hc
    have hl := hlarge h
    have hu := scaled_upper (k : ℤ) (n : ℤ) (by exact_mod_cast hk) (by exact_mod_cast hn)
    rw [hj, ← mul_pow] at hl hu
    have hmono : StrictMono (fun x : ℤ => x ^ 3) := (show Odd 3 by decide).strictMono_pow
    have hlow := hmono.lt_iff_lt.mp hl
    have hupp := hmono.lt_iff_lt.mp hu
    omega
  · have hs := List.all_eq_true.mp hsmall n (List.mem_range.mpr (by omega))
    have hg : Nat.gcd k n = 1 := hred
    exact certified_spec (by simpa [hg, Nat.not_lt.mpr hn] using hs) ⟨_, hc⟩

/-- For `p = 1`, all reduced `q = k/n ≤ 1/2` with `k ∈ {2,3,4}` fail the cube test. -/
theorem small_numerator_no_cube (k n : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4) (hn : 2 * k ≤ n)
    (hred : Nat.Coprime k n) : ¬ ∃ z : ℚ, cornerZero ((k : ℚ) / n) = z ^ 3 := by
  rcases hk with rfl | rfl | rfl
  · exact exclude_small_or_large (by decide) hn hred check_two
      (fun h => scaled_lower_two n (by exact_mod_cast h))
  · exact exclude_small_or_large (by decide) hn hred check_three
      (fun h => scaled_lower_three n (by exact_mod_cast h))
  · exact exclude_small_or_large (by decide) hn hred check_four
      (fun h => scaled_lower_four n (by exact_mod_cast h))

/-- At `p = 1`, positive rectangles have `q < 1/2`. -/
theorem line_zero_lt_half {s : ℚ} (hs : 0 < c0 s) : s < 1 / 2 := by
  by_contra! h
  have hs0 : 0 ≤ s := by linarith
  have h3 := pow_nonneg hs0 3
  dsimp [c0] at hs
  linarith

/-- The excluded range covers every positive point on `p = 1` with numerator at most four. -/
theorem line_zero_small_numerator {q : ℚ} (hq : 0 < q) (hc : 0 < c0 q)
    (hnum : q.num.natAbs ≤ 4) : ¬ ∃ z : ℚ, cornerZero q = z ^ 3 := by
  let k := q.num.natAbs
  have hposnum : 0 < q.num := Rat.num_pos.mpr hq
  have hk : (k : ℤ) = q.num := Int.natAbs_of_nonneg hposnum.le
  have hk0 : 0 < k := by omega
  have hrepr : (k : ℚ) / (q.den : ℚ) = q := by
    rw [← Int.cast_natCast, hk, Rat.num_div_den]
  have hd : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hlt : (k : ℚ) < (1 / 2 : ℚ) * q.den := by
    apply (div_lt_iff₀ hd).mp
    rw [hrepr]
    exact line_zero_lt_half hc
  have hbdQ : 2 * (k : ℚ) ≤ q.den := by linarith
  have hbd : 2 * k ≤ q.den := by exact_mod_cast hbdQ
  change k ≤ 4 at hnum
  rw [← hrepr]
  by_cases hk1 : k = 1
  · have hn : (2 : ℤ) ≤ q.den := by omega
    simpa [hk1] using reciprocal_no_cube (q.den : ℤ) hn
  · exact small_numerator_no_cube k q.den (by omega) hbd q.reduced

end OMA.WitnessParametricCorner

#print axioms OMA.WitnessParametricCorner.scaled_clear
#print axioms OMA.WitnessParametricCorner.scaled_upper
#print axioms OMA.WitnessParametricCorner.small_numerator_no_cube
#print axioms OMA.WitnessParametricCorner.line_zero_lt_half
#print axioms OMA.WitnessParametricCorner.line_zero_small_numerator
