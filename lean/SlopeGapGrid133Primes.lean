import SlopeGapGrid133

/-! Window size and explicit denominator alternatives on the two-row shape. -/

namespace OMA.SemiMagicCubes.SlopeGapGrid133Primes

open RowSlopeSquare SlopeGapGrid133

theorem grid_lcm : Nat.lcm 65624 (Nat.lcm (1/8:ℚ).den (31/182:ℚ).den)=459368 ∧
    459368=2^3*7*13*631 := by decide +kernel

theorem window_iff (j : ℕ) : (8029<j ∧ j^3<1147*65624^2*7^3) ↔
    j ∈ Finset.Ico 8030 119215 := by
  rw [Finset.mem_Ico]
  constructor
  · intro ⟨l,h⟩
    refine ⟨by omega,?_⟩
    by_contra! e
    have := Nat.pow_le_pow_left e 3
    omega
  · intro ⟨l,h⟩
    have le : j ≤ 119214 := by omega
    exact ⟨by omega,(Nat.pow_le_pow_left le 3).trans_lt (by decide)⟩

theorem window_card : (Finset.Ico 8030 119215).card=111185 := by
  rw [Nat.card_Ico]

/-- Every third slope has a new split prime or at least one of the three named squares.
The prime conditions are on its own reduced denominator, at any positive scale. -/
theorem third_prime_or_square {H K q : ℚ} (kp : 0<K) (ratio : H/K=1147/65624)
    (qp : 0<q) (q1 : q<1) (row : HasRow H K q 1) (a : q≠1/8) (b : q≠31/182) :
    (∃ p : ℕ, Nat.Prime p ∧ p%3=1 ∧ p ∣ q.den ∧ p≠7 ∧ p≠13 ∧ p≠631) ∨
      7^2 ∣ q.den ∨ 13^2 ∣ q.den ∨ 631^2 ∣ q.den := by
  obtain ⟨p,pr,sp,e⟩ := third_excess kp ratio qp q1 row a b
  have sqd {r : ℕ} (hr : r.Prime) (d : r ∣ 459368)
      (h : (459368:ℕ).factorization r < q.den.factorization r) : r^2 ∣ q.den := by
    have := (hr.dvd_iff_one_le_factorization (by decide : (459368:ℕ)≠0)).mp d
    exact (hr.pow_dvd_iff_le_factorization q.den_ne_zero).mpr (by omega)
  by_cases h₇ : p=7
  · subst p; exact Or.inr (Or.inl (sqd pr (by decide) e))
  by_cases h₁₃ : p=13
  · subst p; exact Or.inr (Or.inr (Or.inl (sqd pr (by decide) e)))
  by_cases h₆₃₁ : p=631
  · subst p; exact Or.inr (Or.inr (Or.inr (sqd pr (by decide) e)))
  exact Or.inl ⟨p,pr,sp,(pr.dvd_iff_one_le_factorization q.den_ne_zero).mpr (by omega),
    h₇,h₁₃,h₆₃₁⟩

#print axioms grid_lcm
#print axioms window_iff
#print axioms window_card
#print axioms third_prime_or_square

end OMA.SemiMagicCubes.SlopeGapGrid133Primes
