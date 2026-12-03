import RationalGapDenominator

/-! Three distinct positive integers with equal unit cubes modulo a prime power. -/

namespace OMA.SemiMagicCubes.ThreeRootPrimePower

open RationalGapDenominator

private theorem coprime_power {p : ℕ} (hp : p.Prime) {v : ℤ} (h : ¬ (p : ℤ) ∣ v) (k : ℕ) :
    IsCoprime ((p : ℤ)^k) v :=
  ((Nat.prime_iff_prime_int.mp hp).irreducible.isCoprime_or_dvd v).resolve_right h |>.pow_left

private theorem factor_gap (u v : ℤ) : u^3-v^3 = (u-v)*Q u v := by
  unfold Q; ring

/-- If three units have congruent cubes modulo p^k at p ≠ 3, some root difference
or the sum of all three roots vanishes modulo the full prime power. -/
theorem difference_or_sum {p k : ℕ} (hp : p.Prime) (h3 : p ≠ 3) {a b c : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) (hb : ¬ (p:ℤ) ∣ b)
    (hab : (p:ℤ)^k ∣ a^3-b^3) (hac : (p:ℤ)^k ∣ a^3-c^3) :
    (p:ℤ)^k ∣ a-b ∨ (p:ℤ)^k ∣ a-c ∨ (p:ℤ)^k ∣ b-c ∨ (p:ℤ)^k ∣ a+b+c := by
  have hbc : (p:ℤ)^k ∣ b^3-c^3 := by
    rw [show b^3-c^3 = (a^3-c^3)-(a^3-b^3) by ring]
    exact dvd_sub hac hab
  rw [factor_gap] at hab hac hbc
  by_cases ab : (p:ℤ) ∣ a-b
  · exact Or.inl ((coprime_power hp (Q_not_dvd hp h3 ha ab) k).dvd_of_dvd_mul_right hab)
  by_cases ac : (p:ℤ) ∣ a-c
  · exact Or.inr (Or.inl ((coprime_power hp (Q_not_dvd hp h3 ha ac) k).dvd_of_dvd_mul_right hac))
  by_cases bc : (p:ℤ) ∣ b-c
  · exact Or.inr (Or.inr (Or.inl ((coprime_power hp (Q_not_dvd hp h3 hb bc) k).dvd_of_dvd_mul_right hbc)))
  have qab := (coprime_power hp ab k).dvd_of_dvd_mul_left hab
  have qac := (coprime_power hp ac k).dvd_of_dvd_mul_left hac
  have prod : (p:ℤ)^k ∣ (b-c)*(a+b+c) := by
    rw [show (b-c)*(a+b+c) = Q a b - Q a c by unfold Q; ring]
    exact dvd_sub qab qac
  exact Or.inr (Or.inr (Or.inr ((coprime_power hp bc k).dvd_of_dvd_mul_left prod)))

/-- For distinct positive roots the prime power is bounded by the sum of the three roots. -/
theorem power_le_sum {p k : ℕ} (hp : p.Prime) (h3 : p ≠ 3) {a b c : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) (hb : ¬ (p:ℤ) ∣ b) (hpos : 0 < a) (h₁ : a < b) (h₂ : b < c)
    (hab : (p:ℤ)^k ∣ a^3-b^3) (hac : (p:ℤ)^k ∣ a^3-c^3) : (p:ℤ)^k ≤ a+b+c := by
  rcases difference_or_sum hp h3 ha hb hab hac with d | d | d | d
  · have := Int.le_of_dvd (show 0 < b-a by omega) (by rwa [← neg_sub a b, dvd_neg] : (p:ℤ)^k ∣ b-a)
    omega
  · have := Int.le_of_dvd (show 0 < c-a by omega) (by rwa [← neg_sub a c, dvd_neg] : (p:ℤ)^k ∣ c-a)
    omega
  · have := Int.le_of_dvd (show 0 < c-b by omega) (by rwa [← neg_sub b c, dvd_neg] : (p:ℤ)^k ∣ c-b)
    omega
  · exact Int.le_of_dvd (by omega) d

#print axioms difference_or_sum
#print axioms power_le_sum

end OMA.SemiMagicCubes.ThreeRootPrimePower
