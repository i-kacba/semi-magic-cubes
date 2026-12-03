import RowDifferenceLabelHeight
import ExclusiveDiagonalSieve

/-! # The diagonal coefficient classes of an actual row

For every row with gaps `H = 152551`, `K = 8727992`, the exclusive coefficients
`(twist 0, twist 1, twist 2)` of `RowDifferenceLabelHeight` lie among the 44 classes of
`ExclusiveDiagonalSieve.classes` (`row_classes`). The row supplies the two inputs that the
diagonal cubic alone does not: none of `q, t, v` is divisible by 3 (`three_free`), and the
exclusive cubes `rootDen i` are `≡ 1 (mod 6)` (`rootDen_mod`). -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalSieveRow

open RowLabelDenominators ExclusiveDiagonalSieve

/-- A positive number whose prime factors are all `≡ 1 (mod 3)` is `≡ 1 (mod 6)`. -/
theorem mod_six : ∀ n : ℕ, 0 < n → (∀ p, p.Prime → p ∣ n → p % 3 = 1) →
    n % 3 = 1 ∧ n % 2 = 1 := by
  refine induction_on_primes (fun h => absurd h (lt_irrefl 0)) (fun _ _ => by decide) ?_
  intro p a hp ih hpa h
  have ha : 0 < a := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpa
  obtain ⟨a3, a2⟩ := ih ha fun l hl d => h l hl (dvd_mul_of_dvd_right d p)
  have p3 := h p hp (dvd_mul_right p a)
  have p2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact ⟨by rw [Nat.mul_mod, p3, a3], by rw [Nat.mul_mod, p2, a2]⟩

theorem rootDen_mod (r : Row) (i : Fin 4) : r.rootDen i % 3 = 1 ∧ r.rootDen i % 2 = 1 :=
  mod_six _ (r.rootDen_pos i) fun _ hp d => ((r.prime_dvd_rootDen_iff hp i).mp d).2.1

/-- The three norm forms of a row modulo 9. -/
theorem norms_mod_nine : ∀ a b c w : ZMod 9,
    b ^ 3 = a ^ 3 + 152551 * w ^ 3 → c ^ 3 = a ^ 3 + 8727992 * w ^ 3 →
    ¬ (3 * a = 0 ∧ 3 * w = 0) →
    a ^ 2 + a * b + b ^ 2 ≠ 0 ∧ b ^ 2 + b * c + c ^ 2 ≠ 0 ∧
    (3 * (a ^ 2 + a * b + b ^ 2) = 0 ↔ 3 * (b ^ 2 + b * c + c ^ 2) = 0) ∧
    (3 * (a ^ 2 + a * b + b ^ 2) = 0 ↔ 3 * (a ^ 2 + a * c + c ^ 2) = 0) := by
  decide +kernel

theorem coprime_nine {x : ℕ} (h : ¬ 3 ∣ x) : Nat.Coprime 9 x := by
  have := Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h)
  simpa using this

/-- Transfer of a factor 3 across `x M G₁ = y N G₂`. -/
theorem transfer {x y M N G1 G2 : ℕ} (e : x * M * G1 = y * N * G2) (hN : ¬ 9 ∣ N)
    (hNM : 3 ∣ N → 3 ∣ M) (hG : ¬ 3 ∣ G2) (hx : 3 ∣ x) : 3 ∣ y := by
  by_contra hy
  by_cases d : 3 ∣ N
  · have h9 : 9 ∣ x * M * G1 := dvd_mul_of_dvd_left (Nat.mul_dvd_mul hx (hNM d)) G1
    rw [e, show y * N * G2 = N * (y * G2) by ring] at h9
    exact hN ((Nat.Coprime.mul_right (coprime_nine hy) (coprime_nine hG)).dvd_of_dvd_mul_right h9)
  · have h3 : 3 ∣ y * N * G2 := e ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx M) G1
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
      · exact hy h
      · exact d h
    · exact hG h

theorem three_dvd_cast {n : ℕ} : 3 * (n : ZMod 9) = 0 ↔ 3 ∣ n := by
  rw [show (3 : ZMod 9) * n = ((3 * n : ℕ) : ZMod 9) by norm_num, ZMod.natCast_eq_zero_iff,
    show (9 : ℕ) = 3 * 3 by norm_num]
  exact Nat.mul_dvd_mul_iff_left (by norm_num)

/-- None of the primitive steps `q, t, v` of a row is divisible by 3. -/
theorem three_free (r : Row) (s : r.Differences) (hH : r.H = 152551) (hK : r.K = 8727992) :
    ¬ 3 ∣ s.q ∧ ¬ 3 ∣ s.t ∧ ¬ 3 ∣ s.v := by
  have hb := r.hb
  have hc := r.hc
  rw [hH] at hb
  rw [hK] at hc
  have bq := s.b_eq
  have ct := s.c_eq
  have cv := s.c_eq_a
  set a := r.a
  set b := r.b
  set c := r.c
  set w := r.w
  have hb' : (b : ℤ) ^ 3 = a ^ 3 + 152551 * w ^ 3 := by exact_mod_cast hb
  have hc' : (c : ℤ) ^ 3 = a ^ 3 + 8727992 * w ^ 3 := by exact_mod_cast hc
  have bq' : (b : ℤ) = a + s.q * s.h := by exact_mod_cast bq
  have ct' : (c : ℤ) = b + s.t * s.h := by exact_mod_cast ct
  have cv' : (c : ℤ) = a + s.v * s.h := by exact_mod_cast cv
  have hh : (s.h : ℤ) ≠ 0 := by exact_mod_cast s.hp.ne'
  -- Cancel the common step `h` between the three differences of cubes.
  have e12 : s.q * (a ^ 2 + a * b + b ^ 2) * 8575441 = s.t * (b ^ 2 + b * c + c ^ 2) * 152551 := by
    have : ((s.q * (a ^ 2 + a * b + b ^ 2) * 8575441 : ℕ) : ℤ) * s.h =
        ((s.t * (b ^ 2 + b * c + c ^ 2) * 152551 : ℕ) : ℤ) * s.h := by
      push_cast
      linear_combination (8575441 : ℤ) * hb' - 152551 * (hc' - hb') -
        8575441 * (a ^ 2 + a * b + b ^ 2) * bq' + 152551 * (b ^ 2 + b * c + c ^ 2) * ct'
    exact_mod_cast mul_right_cancel₀ hh this
  have e13 : s.q * (a ^ 2 + a * b + b ^ 2) * 8727992 = s.v * (a ^ 2 + a * c + c ^ 2) * 152551 := by
    have : ((s.q * (a ^ 2 + a * b + b ^ 2) * 8727992 : ℕ) : ℤ) * s.h =
        ((s.v * (a ^ 2 + a * c + c ^ 2) * 152551 : ℕ) : ℤ) * s.h := by
      push_cast
      linear_combination (8727992 : ℤ) * hb' - 152551 * hc' -
        8727992 * (a ^ 2 + a * b + b ^ 2) * bq' + 152551 * (a ^ 2 + a * c + c ^ 2) * cv'
    exact_mod_cast mul_right_cancel₀ hh this
  -- The norm forms modulo 9.
  have z9 := norms_mod_nine a b c w (by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 9) hb)
    (by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 9) hc) (by
      rintro ⟨ha3, hw3⟩
      have d := Nat.dvd_gcd (three_dvd_cast.mp ha3) (three_dvd_cast.mp hw3)
      rw [r.cop.gcd_eq_one] at d
      exact absurd d (by norm_num))
  obtain ⟨n1, n2, i12, i13⟩ := z9
  have n1' : ¬ 9 ∣ a ^ 2 + a * b + b ^ 2 := fun d =>
    n1 (by exact_mod_cast (ZMod.natCast_eq_zero_iff _ 9).mpr d)
  have n2' : ¬ 9 ∣ b ^ 2 + b * c + c ^ 2 := fun d =>
    n2 (by exact_mod_cast (ZMod.natCast_eq_zero_iff _ 9).mpr d)
  have c12 : 3 ∣ a ^ 2 + a * b + b ^ 2 ↔ 3 ∣ b ^ 2 + b * c + c ^ 2 := by
    rw [← three_dvd_cast, ← three_dvd_cast]; push_cast; exact i12
  have c13 : 3 ∣ a ^ 2 + a * b + b ^ 2 ↔ 3 ∣ a ^ 2 + a * c + c ^ 2 := by
    rw [← three_dvd_cast, ← three_dvd_cast]; push_cast; exact i13
  have cop3 {x y : ℕ} (hc : x.Coprime y) (hx : 3 ∣ x) (hy : 3 ∣ y) : False := by
    have d := Nat.dvd_gcd hx hy
    rw [hc.gcd_eq_one] at d
    exact absurd d (by norm_num)
  have tq : 3 ∣ s.q → 3 ∣ s.t := transfer e12 n2' c12.mpr (by norm_num)
  have qt : 3 ∣ s.t → 3 ∣ s.q := transfer e12.symm n1' c12.mp (by norm_num)
  have vq : 3 ∣ s.v → 3 ∣ s.q := transfer e13.symm n1' c13.mp (by norm_num)
  have nq : ¬ 3 ∣ s.q := fun hq => cop3 s.cop hq (tq hq)
  exact ⟨nq, fun ht => cop3 s.cop (qt ht) ht, fun hv => nq (vq hv)⟩

/-- The exclusive coefficients of every row with the scale-133 gaps lie among the 44 classes. -/
theorem row_classes (r : Row) (hH : r.H = 152551) (hK : r.K = 8727992) :
    (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2) ∈ classes := by
  set s := r.differences
  have e0 : s.q = s.twist 0 * r.rootDen 0 ^ 3 := s.step_eq_twist 0
  have e1 : s.t = s.twist 1 * r.rootDen 1 ^ 3 := s.step_eq_twist 1
  have e2 : s.v = s.twist 2 * r.rootDen 2 ^ 3 := s.step_eq_twist 2
  have d0 : s.twist 0 ∣ s.q := Nat.gcd_dvd_left _ _
  have d1 : s.twist 1 ∣ s.t := Nat.gcd_dvd_left _ _
  have d2 : s.twist 2 ∣ s.v := Nat.gcd_dvd_left _ _
  obtain ⟨nq, nt, nv⟩ := three_free r s hH hK
  have hA : s.twist 0 ∣ 3 * 152551 := by
    have := s.twist_dvd 0
    simpa [Row.Differences.gap, hH] using this
  have hB : s.twist 1 ∣ 3 * (8727992 - 152551) := by
    have := s.twist_dvd 1
    simpa [Row.Differences.gap, hH, hK] using this
  have hC : s.twist 2 ∣ 3 * 8727992 := by
    have := s.twist_dvd 2
    simpa [Row.Differences.gap, hK] using this
  have qv : s.q.Coprime s.v := Nat.coprime_self_add_right.mpr s.cop
  have tv : s.t.Coprime s.v := Nat.coprime_add_self_right.mpr s.cop.symm
  apply mem_classes hA hB hC (rootDen_mod r 0).1 (rootDen_mod r 1).1 (rootDen_mod r 2).1
    (rootDen_mod r 0).2 (rootDen_mod r 1).2 (rootDen_mod r 2).2
  · rw [← e0, ← e1]; exact s.cop
  · rw [← e0, ← e2]; exact qv
  · rw [← e1, ← e2]; exact tv
  · rw [← e0, ← e1, ← e2]; rfl
  · intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
      · exact nq (h.trans d0)
      · exact nt (h.trans d1)
    · exact nv (h.trans d2)

end OMA.SemiMagicCubes.ExclusiveDiagonalSieveRow

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalSieveRow.three_free
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalSieveRow.row_classes
