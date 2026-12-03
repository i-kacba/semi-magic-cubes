import SlopeThreeParts

/-! A scale-free obstruction from the three primitive parts of two root slopes. -/

namespace OMA.SemiMagicCubes.SlopeScaleConflict

open RowSlopeSquare

/-- Two rows at a common scale can have conflicting positive orders modulo three
only over a prime of the normalized gaps, or at 3. -/
theorem prime_dvd_gaps {p A B M N : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3)
    (hA : 0 < A) (hAB : A < B) {s q r : ℚ} (hs : 0 < s)
    (hq : 0 < q) (hq1 : q < 1) (hr : 0 < r) (hr1 : r < 1)
    (a : HasRow (s*A) (s*B) q 1) (b : HasRow (s*A) (s*B) r 1)
    (hm : M ∈ [q.num.natAbs, q.den-q.num.natAbs, q.den])
    (hn : N ∈ [r.num.natAbs, r.den-r.num.natAbs, r.den])
    (hM : 0 < M.factorization p) (hN : 0 < N.factorization p)
    (conflict : (M.factorization p : ℤ) % 3 ≠ (N.factorization p : ℤ) % 3) :
    p ∣ A * B * (B-A) := by
  by_contra bad
  simp only [hp.out.dvd_mul, not_or] at bad
  have unit (i : ℕ) (hi : 0 < i) (nd : ¬p ∣ i) :
      padicValRat p (s*i) = padicValRat p s := by
    rw [padicValRat.mul hs.ne' (by exact_mod_cast hi.ne'), padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd nd]
    simp
  have vA := unit A hA bad.1.1
  have vB := unit B (hA.trans hAB) bad.1.2
  have vD := unit (B-A) (Nat.sub_pos_of_lt hAB) bad.2
  rw [Nat.cast_sub hAB.le, mul_sub] at vD
  have first := SlopeThreeParts.part_orders hp3 hq hq1 a (vA.trans vB.symm) (vD.trans vB.symm) hm hM
  have second := SlopeThreeParts.part_orders hp3 hr hr1 b (vA.trans vB.symm) (vD.trans vB.symm) hn hN
  exact conflict (first.trans second.symm)

/-- Both slopes occur separately for cube gaps in ratio 108:247. -/
theorem rows_108_247 :
    HasRow (637*108) (637*247) (36/49) 1 ∧ HasRow (7756*108) (7756*247) (12/19) 1 := by
  constructor
  · exact ⟨5,49,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨51,76,by norm_num,by norm_num,by norm_num,by norm_num⟩

/-- The order of 7 in the first denominator conflicts with that in the second middle part. -/
theorem no_common_108_247 (s : ℚ) (hs : 0 < s) :
    ¬ (HasRow (s*108) (s*247) (36/49) 1 ∧ HasRow (s*108) (s*247) (12/19) 1) := by
  rintro ⟨a,b⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := prime_dvd_gaps (p:=7) (A:=108) (B:=247) (M:=49) (N:=7) (by decide)
    (by decide) (by decide) hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    a b (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (by decide : ¬7 ∣ 108 * 247 * (247-108)) h

/-- At gap ratio 97:585 both denominators are prime to 7. -/
theorem rows_97_585 :
    HasRow (17689*97) (17689*585) (97/195) 1 ∧ HasRow (13013*97) (13013*585) (7/15) 1 ∧
    ¬7 ∣ (97/195 : ℚ).den ∧ ¬7 ∣ (7/15 : ℚ).den := by
  refine ⟨⟨23,195,by norm_num,by norm_num,by norm_num,by norm_num⟩,
    ⟨32,165,by norm_num,by norm_num,by norm_num,by norm_num⟩,by decide +kernel,by decide +kernel⟩

/-- The middle part 98 and the numerator 7 have different orders modulo three. -/
theorem no_common_97_585 (s : ℚ) (hs : 0 < s) :
    ¬ (HasRow (s*97) (s*585) (97/195) 1 ∧ HasRow (s*97) (s*585) (7/15) 1) := by
  rintro ⟨a,b⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := prime_dvd_gaps (p:=7) (A:=97) (B:=585) (M:=98) (N:=7) (by decide)
    (by decide) (by decide) hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    a b (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (by decide : ¬7 ∣ 97 * 585 * (585-97)) h

#print axioms prime_dvd_gaps
#print axioms rows_108_247
#print axioms no_common_108_247
#print axioms rows_97_585
#print axioms no_common_97_585

end OMA.SemiMagicCubes.SlopeScaleConflict

