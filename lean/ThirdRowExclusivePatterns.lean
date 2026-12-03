import ThirdRowFourPrimes
import RowLabelDenominatorsIntegral

/-! The four split primes forced on a third scale-133 row have distinct
prescribed actions on its three numerator residues. -/

namespace OMA.SemiMagicCubes.ThirdRowExclusivePatterns

open ThirdRowDenominator RowLabelDenominators RowThreeSplitMasks

/-- A single integral label suffices to classify this row, regardless of how
many split primes divide its common denominator. -/
theorem known_of_integral {T : ℚ} (r : Row) (ht : 0 < T)
    (ha : T.num.natAbs = r.a^3) (hd : T.den = 133*r.w^3)
    (hH : r.H = 152551) (hK : r.K = 8727992) {i : Fin 4}
    (hi : (r.label i).den = 1) : T=13824/133 ∨ T=1520875/3591 := by
  obtain ⟨n, hn, bound, _, line⟩ := r.integral_line hi
  rw [hH, hK] at line
  rw [hK] at bound
  have hb := hH ▸ r.hb
  have hc := hK ▸ r.hc
  apply RowThreeSplitFiniteness.base_of_known ht r.hw ha hd hb hc _ line
  apply RowThreeSplitLabelSieve.mem_known i n hn bound
  apply RowThreeSplitLocalSieve.allowed_of_charts
  intro pm hm
  have check : table.all (fun e => decide (e.1.Prime ∧ e.1≠3)) = true := by decide +kernel
  obtain ⟨hp, h3⟩ := of_decide_eq_true (List.all_eq_true.mp check _ hm)
  exact RowThreeSplitReduction.row_chart hp h3 r.hw r.ab r.bc r.cop hb hc line

theorem third_row_patterns {T : ℚ} (h : Compatible T)
    (h₁ : T ≠ 13824/133) (h₂ : T ≠ 1520875/3591) :
    ∃ r : Row, r.H = 152551 ∧ r.K = 8727992 ∧ T.num.natAbs = r.a^3 ∧ T.den = 133*r.w^3 ∧
      (∀ i, (r.label i).den ≠ 1) ∧ ∃ p : Fin 4 → ℕ, Function.Injective p ∧
        ∀ i, (p i).Prime ∧ p i ∣ r.w ∧ p i % 3 = 1 ∧ r.Pattern (p i) i := by
  obtain ⟨ht, a, b, c, w, hw, ha, hd, hb, hc⟩ := compatible_iff.mp h
  have hn : 0 < T.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr ht).ne'
  have ap : 0 < a := by
    by_contra! hz
    rw [ha, show a = 0 by omega] at hn
    contradiction
  have wp := pow_pos hw 3
  have ab : a < b := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (by omega)
  have bc : b < c := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (by omega)
  have wd : w ∣ T.den := by
    rw [hd]; exact dvd_mul_of_dvd_right (dvd_pow_self w (by decide : 3 ≠ 0)) _
  have cop : a.Coprime w := (Nat.coprime_pow_left_iff (by decide : 0 < 3) a w).mp
    (ha ▸ T.reduced.coprime_dvd_right wd)
  let r : Row := ⟨a, b, c, w, 152551, 8727992, ap, ab, bc, hw, cop, hb, hc⟩
  have all (i : Fin 4) : (r.label i).den ≠ 1 :=
    fun hi => (known_of_integral r ht ha hd rfl rfl hi).elim h₁ h₂
  exact ⟨r, rfl, rfl, ha, hd, all, r.four_primes all⟩

#print axioms known_of_integral
#print axioms third_row_patterns

end OMA.SemiMagicCubes.ThirdRowExclusivePatterns
