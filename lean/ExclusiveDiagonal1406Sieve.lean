import ExclusiveDiagonal1406Curve
import ExclusiveDiagonalTorsion

/-! # A Mordell–Weil sieve on `y² = x³ + 16·1406²`

The README sieve for `(37,1,38)` uses thirteen primes, coefficients modulo 1260, and group orders
divisible by 5 and 7. That would need saturation at 5 and 7, hence the absence of rational 5- and
7-torsion. This file uses only good primes with `{2,3}`-smooth group orders, so saturation is
needed only at 2 and 3. There the torsion lemmas `tors2`, `tors3` of
`ExclusiveDiagonal1406Curve` apply.

* `g5`, `g11`, `g67`, `g157`, `g193`: reduction homomorphisms. `res5` … `res193`: the residues
  of `P₁, P₂, T`. `P₂` reduces to `0` at 5.
* `cert2` (prime 157) and `cert3` (primes 67 and 5) give saturation at 2 and 3. Then `gen6`: under
  `FiniteIndex1406`, every point has a multiple prime to 6 in `ℤP₁ + ℤP₂ + ℕT`.
* `killed`: `E₆(𝔽_ℓ)` has order 6, 144, 192, 12 at `ℓ = 5, 157, 193, 11`. All of these divide 576.
* `sieve`: no class `(i mod 24, j mod 24, t mod 3)` reduces into the allowed sets at all four
  primes 5, 157, 193, 11. `sieve_point` combines these.
* `rowU157`, `rowU193`: the scale-133 row ratios modulo 157 and 193. At 5 and 11 they are the
  certified `ExclusiveDiagonalMW.rowU5` and `ExclusiveDiagonalTorsion.rowU`.
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406Sieve

open WeierstrassCurve ExclusiveDiagonal1406Curve
open ExclusiveDiagonalMW (curve addN mulN coords rowUCheck)
open ExclusiveDiagonalReduction (Good redHom)

instance fact67 : Fact (Nat.Prime 67) := ⟨by norm_num⟩
instance fact157 : Fact (Nat.Prime 157) := ⟨by norm_num⟩
instance fact193 : Fact (Nat.Prime 193) := ⟨by norm_num⟩

/- ## Reductions -/

theorem g5 : Good 5 (31629376 : ℚ) (31629376 : ZMod 5) := good6 5 (by decide) (by decide) (by decide)
theorem g11 : Good 11 (31629376 : ℚ) (31629376 : ZMod 11) :=
  good6 11 (by decide) (by decide) (by decide)
theorem g67 : Good 67 (31629376 : ℚ) (31629376 : ZMod 67) :=
  good6 67 (by decide) (by decide) (by decide)
theorem g157 : Good 157 (31629376 : ℚ) (31629376 : ZMod 157) :=
  good6 157 (by decide) (by decide) (by decide)
theorem g193 : Good 193 (31629376 : ℚ) (31629376 : ZMod 193) :=
  good6 193 (by decide) (by decide) (by decide)

theorem res5 : ResAt 5 (redHom g5) (some (2, 3)) none (some (0, 4)) :=
  ⟨red_P1 g5 (by norm_num) (by norm_num) (by decide) (by decide), red_P2_five g5,
    red_T6 g5 (by norm_num) (by norm_num) (by decide)⟩
theorem res11 : ResAt 11 (redHom g11) (some (6, 4)) (some (3, 6)) (some (0, 3)) :=
  ⟨red_P1 g11 (by norm_num) (by norm_num) (by decide) (by decide),
    red_P2 g11 (by decide) (by norm_num) (by norm_num) (by decide) (by decide),
    red_T6 g11 (by norm_num) (by norm_num) (by decide)⟩
theorem res67 : ResAt 67 (redHom g67) (some (53, 35)) (some (58, 15)) (some (0, 63)) :=
  ⟨red_P1 g67 (by norm_num) (by norm_num) (by decide) (by decide),
    red_P2 g67 (by decide) (by norm_num) (by norm_num) (by decide) (by decide),
    red_T6 g67 (by norm_num) (by norm_num) (by decide)⟩
theorem res157 : ResAt 157 (redHom g157) (some (9, 147)) (some (10, 34)) (some (0, 129)) :=
  ⟨red_P1 g157 (by norm_num) (by norm_num) (by decide) (by decide),
    red_P2 g157 (by decide) (by norm_num) (by norm_num) (by decide) (by decide),
    red_T6 g157 (by norm_num) (by norm_num) (by decide)⟩
theorem res193 : ResAt 193 (redHom g193) (some (45, 117)) (some (157, 59)) (some (0, 27)) :=
  ⟨red_P1 g193 (by norm_num) (by norm_num) (by decide) (by decide),
    red_P2 g193 (by decide) (by norm_num) (by norm_num) (by decide) (by decide),
    red_T6 g193 (by norm_num) (by norm_num) (by decide)⟩

/- ## Saturation at 2 and 3 -/

theorem cert2 : (List.range 2).all (fun i => (List.range 2).all fun j => (List.range 3).all fun t =>
    decide (i = 0 ∧ j = 0) ||
      notInPE6 157 2 (cls 157 (some (9, 147)) (some (10, 34)) (some (0, 129)) i j t)) = true := by
  decide +kernel

theorem cert3 : (List.range 3).all (fun i => (List.range 3).all fun j => (List.range 3).all fun t =>
    decide (i = 0 ∧ j = 0 ∧ t = 0) ||
      notInPE6 67 3 (cls 67 (some (53, 35)) (some (58, 15)) (some (0, 63)) i j t) ||
      notInPE6 5 3 (cls 5 (some (2, 3)) none (some (0, 4)) i j t)) = true := by
  decide +kernel

theorem sat2 {Q' : E6.Point} {i j : ℤ} {t : ℕ} (h : (2 : ℕ) • Q' = i • P1 + j • P2 + t • T6) :
    ∃ i' j' : ℤ, ∃ t' : ℕ, Q' = i' • P1 + j' • P2 + t' • T6 := by
  by_cases hij : i % ((2 : ℕ) : ℤ) = 0 ∧ j % ((2 : ℕ) : ℤ) = 0
  · exact sat_trivial6 (Or.inl rfl) h hij.1 hij.2 (Or.inl (by norm_num))
  · exfalso
    obtain ⟨X, hX⟩ := class_in_pE6 (by norm_num) res157 (by norm_num) h
    have hi : (i % ((2 : ℕ) : ℤ)).toNat < 2 := by omega
    have hj : (j % ((2 : ℕ) : ℤ)).toNat < 2 := by omega
    have hij' : ¬ ((i % ((2 : ℕ) : ℤ)).toNat = 0 ∧ (j % ((2 : ℕ) : ℤ)).toNat = 0) := by omega
    have c := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert2 _
      (List.mem_range.mpr hi)) _ (List.mem_range.mpr hj)) (t % 3)
      (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    simp only [Bool.or_eq_true, decide_eq_true_eq, hij', false_or] at c
    exact notInPE6_spec (by norm_num) c X hX

theorem sat3 {Q' : E6.Point} {i j : ℤ} {t : ℕ} (h : (3 : ℕ) • Q' = i • P1 + j • P2 + t • T6) :
    ∃ i' j' : ℤ, ∃ t' : ℕ, Q' = i' • P1 + j' • P2 + t' • T6 := by
  by_cases hij : i % ((3 : ℕ) : ℤ) = 0 ∧ j % ((3 : ℕ) : ℤ) = 0 ∧ t % 3 = 0
  · exact sat_trivial6 (Or.inr rfl) h hij.1 hij.2.1 (Or.inr hij.2.2)
  · exfalso
    obtain ⟨X67, hX67⟩ := class_in_pE6 (by norm_num) res67 (by norm_num) h
    obtain ⟨X5, hX5⟩ := class_in_pE6 (by norm_num) res5 (by norm_num) h
    have hi : (i % ((3 : ℕ) : ℤ)).toNat < 3 := by omega
    have hj : (j % ((3 : ℕ) : ℤ)).toNat < 3 := by omega
    have hij' : ¬ ((i % ((3 : ℕ) : ℤ)).toNat = 0 ∧ (j % ((3 : ℕ) : ℤ)).toNat = 0 ∧ t % 3 = 0) := by
      omega
    have c := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert3 _
      (List.mem_range.mpr hi)) _ (List.mem_range.mpr hj)) (t % 3)
      (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    simp only [Bool.or_eq_true, decide_eq_true_eq, hij', false_or] at c
    rcases c with c | c
    · exact notInPE6_spec (by norm_num) c X67 hX67
    · exact notInPE6_spec (by norm_num) c X5 hX5

/-- Under `FiniteIndex1406`, every point has a multiple prime to 6 in `ℤP₁ + ℤP₂ + ℕT`. -/
theorem gen6 (hFI : FiniteIndex1406) (Q : E6.Point) :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime m 6 ∧ ∃ i j : ℤ, ∃ t : ℕ, m • Q = i • P1 + j • P2 + t • T6 := by
  classical
  have hex := hFI Q
  have hm := Nat.find_spec hex
  refine ⟨Nat.find hex, hm.1, Nat.coprime_of_dvd fun p hp hpm hp6 => ?_, hm.2⟩
  have hp' : p = 2 ∨ p = 3 := by
    have h6 : p ∣ 2 * 3 := hp6
    rcases (Nat.Prime.dvd_mul hp).mp h6 with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  obtain ⟨k, hk⟩ := hpm
  obtain ⟨i, j, t, hijt⟩ := hm.2
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hk; exact absurd hk hm.1.ne'
    · exact h0
  have hlt : k < Nat.find hex := by
    rw [hk]; have := hp.two_le; nlinarith
  have hpk : p • (k • Q) = i • P1 + j • P2 + t • T6 := by rw [smul_smul, ← hk, hijt]
  have hsat : ∃ i' j' : ℤ, ∃ t' : ℕ, k • Q = i' • P1 + j' • P2 + t' • T6 := by
    rcases hp' with rfl | rfl
    · exact sat2 hpk
    · exact sat3 hpk
  exact Nat.find_min hex hlt ⟨hkpos, hsat⟩

/- ## The sieve at 5, 157, 193, 11 -/

def U157 : List ℕ := [0, 1, 3, 4, 8, 10, 13, 16, 19, 28, 30, 32, 34, 47, 51, 57, 58, 61, 62, 63, 64,
  69, 82, 85, 89, 90, 91, 94, 97, 101, 108, 112, 120, 125, 137, 140, 141, 145, 146, 149, 155, 157]
def U193 : List ℕ := [0, 1, 7, 8, 10, 16, 20, 22, 26, 27, 31, 34, 35, 37, 40, 43, 47, 51, 58, 59,
  63, 64, 66, 69, 70, 76, 77, 79, 82, 85, 86, 89, 90, 98, 99, 101, 107, 109, 113, 119, 121, 128,
  129, 130, 140, 150, 151, 158, 163, 167, 172, 173, 174, 175, 177, 179, 180, 181, 192, 193]

theorem rowU157 : rowUCheck 157 U157 = true := by decide +kernel
theorem rowU193 : rowUCheck 193 U193 = true := by decide +kernel

theorem killed : killedBy6 5 6 = true ∧ killedBy6 157 144 = true ∧ killedBy6 193 192 = true ∧
    killedBy6 11 12 = true := by decide +kernel

theorem periods : (mulN 5 (some (2, 3)) 24 = none ∧ mulN 5 none 24 = none ∧
      mulN 5 (some (0, 4)) 3 = none) ∧
    (mulN 157 (some (9, 147)) 24 = none ∧ mulN 157 (some (10, 34)) 24 = none ∧
      mulN 157 (some (0, 129)) 3 = none) ∧
    (mulN 193 (some (45, 117)) 24 = none ∧ mulN 193 (some (157, 59)) 24 = none ∧
      mulN 193 (some (0, 27)) 3 = none) ∧
    (mulN 11 (some (6, 4)) 24 = none ∧ mulN 11 (some (3, 6)) 24 = none ∧
      mulN 11 (some (0, 3)) 3 = none) := by decide +kernel

/-- **The finite sieve.** No class `(i mod 24, j mod 24, t mod 3)` is allowed at all of
5, 157, 193 and 11. -/
theorem sieve : (List.range 24).all (fun i => (List.range 24).all fun j => (List.range 3).all fun t =>
    !((allowed6 5 ExclusiveDiagonalMW.U5).contains (cls 5 (some (2, 3)) none (some (0, 4)) i j t) &&
      (allowed6 157 U157).contains (cls 157 (some (9, 147)) (some (10, 34)) (some (0, 129)) i j t) &&
      (allowed6 193 U193).contains (cls 193 (some (45, 117)) (some (157, 59)) (some (0, 27)) i j t) &&
      (allowed6 11 ExclusiveDiagonalTorsion.U11).contains
        (cls 11 (some (6, 4)) (some (3, 6)) (some (0, 3)) i j t))) = true := by
  decide +kernel

/-- **Point-level exclusion.** Under `FiniteIndex1406`, no rational point of `E₆` reduces into the
allowed sets at all four primes 5, 157, 193 and 11. -/
theorem sieve_point (hFI : FiniteIndex1406) (Q : E6.Point) :
    ¬ (coords (redHom g5 Q) ∈ allowed6 5 ExclusiveDiagonalMW.U5 ∧
      coords (redHom g157 Q) ∈ allowed6 157 U157 ∧
      coords (redHom g193 Q) ∈ allowed6 193 U193 ∧
      coords (redHom g11 Q) ∈ allowed6 11 ExclusiveDiagonalTorsion.U11) := by
  rintro ⟨m5, m157, m193, m11⟩
  obtain ⟨m, -, hcop, i, j, t, hQ⟩ := gen6 hFI Q
  set m' := m ^ (Nat.totient 576 - 1)
  have hmm : m * m' % 576 = 1 := by
    have hcop' : Nat.Coprime m 576 := by
      rw [show (576 : ℕ) = 2 ^ 6 * 3 ^ 2 by norm_num]
      exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_right
        (by norm_num) hcop)) (Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_right
        (by norm_num) hcop))
    have ht : 0 < Nat.totient 576 := Nat.totient_pos.mpr (by norm_num)
    rw [show m * m' = m ^ Nat.totient 576 by rw [← pow_succ', Nat.sub_add_cancel ht]]
    exact Nat.ModEq.pow_totient hcop'
  have hmm' : ∀ n : ℕ, n ∣ 576 → m * m' % n = 1 % n := fun n hn => by
    rw [← Nat.mod_mod_of_dvd _ hn, hmm]
  rw [ExclusiveDiagonal1406Curve.red_of_coprime6 (red := redHom g5) (by norm_num) killed.1
      (by rw [hmm' 6 (by norm_num)]) hQ,
    red_decomp6 (by norm_num) res5 (by norm_num) (by norm_num) periods.1] at m5
  rw [ExclusiveDiagonal1406Curve.red_of_coprime6 (red := redHom g157) (by norm_num) killed.2.1
      (by rw [hmm' 144 (by norm_num)]) hQ,
    red_decomp6 (by norm_num) res157 (by norm_num) (by norm_num) periods.2.1] at m157
  rw [ExclusiveDiagonal1406Curve.red_of_coprime6 (red := redHom g193) (by norm_num) killed.2.2.1
      (by rw [hmm' 192 (by norm_num)]) hQ,
    red_decomp6 (by norm_num) res193 (by norm_num) (by norm_num) periods.2.2.1] at m193
  rw [ExclusiveDiagonal1406Curve.red_of_coprime6 (red := redHom g11) (by norm_num) killed.2.2.2
      (by rw [hmm' 12 (by norm_num)]) hQ,
    red_decomp6 (by norm_num) res11 (by norm_num) (by norm_num) periods.2.2.2] at m11
  have hi : (((m' : ℤ) * i) % ((24 : ℕ) : ℤ)).toNat < 24 := by omega
  have hj : (((m' : ℤ) * j) % ((24 : ℕ) : ℤ)).toNat < 24 := by omega
  have ht : (((m' * t : ℕ) : ℤ) % ((3 : ℕ) : ℤ)).toNat < 3 := by omega
  have hs := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp sieve _
    (List.mem_range.mpr hi)) _ (List.mem_range.mpr hj)) _ (List.mem_range.mpr ht)
  rw [List.contains_iff_mem.mpr m5, List.contains_iff_mem.mpr m157, List.contains_iff_mem.mpr m193,
    List.contains_iff_mem.mpr m11] at hs
  exact absurd hs (by decide)

end OMA.SemiMagicCubes.ExclusiveDiagonal1406Sieve

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Sieve.res193
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Sieve.cert2
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Sieve.cert3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Sieve.gen6
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Sieve.rowU193
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Sieve.sieve
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Sieve.sieve_point
