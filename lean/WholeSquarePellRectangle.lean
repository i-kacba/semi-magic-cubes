import RationalGapDenominator

/-! Primitive additive rectangles with fixed mixed difference and unbounded
perpendicular cube gaps. Inert prime support cannot give a quadratic gap
bound from a single rectangle. -/
namespace OMA.SemiMagicCubes.WholeSquarePellRectangle

open RationalGapDenominator

/-- Left-hand roots of the rectangle. The right-hand roots are `a+9` and `c+3`. -/
def corners : ℕ → ℤ × ℤ
  | 0 => (1, 9)
  | n + 1 =>
    let (a, c) := corners n
    (2*a+c+6, 3*a+2*c+15)

abbrev a (n : ℕ) : ℤ := (corners n).1
abbrev c (n : ℕ) : ℤ := (corners n).2

def rectangle (n : ℕ) : Fin 2 → Fin 2 → ℤ :=
  ![![a n, a n+9], ![c n, c n+3]]

def horizontal (n : ℕ) : ℤ := (a n+9)^3-(a n)^3
def vertical (n : ℕ) : ℤ := (c n)^3-(a n)^3

def InertSupported (q : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ q → p % 3 = 2

private theorem next_a (n : ℕ) : a (n+1)=2*a n+c n+6 := by
  simp [a, c, corners]

private theorem next_c (n : ℕ) : c (n+1)=3*a n+2*c n+15 := by
  simp [a, c, corners]

theorem pell (n : ℕ) : (2*c n+3)^2-3*(2*a n+9)^2=78 := by
  induction n with
  | zero => norm_num [a, c, corners]
  | succ n ih =>
    rw [next_a, next_c]
    linear_combination ih

theorem growth_and_units (n : ℕ) :
    (n : ℤ)<a n ∧ a n+8≤c n ∧ (3 : ℤ) ∣ c n ∧ ¬ (3 : ℤ) ∣ a n := by
  induction n with
  | zero => norm_num [a, c, corners]
  | succ n ih =>
    obtain ⟨ha,hac,hc,hunit⟩ := ih
    rw [next_a, next_c]
    omega

theorem cube_rectangle (n : ℕ) :
    (a n)^3+(c n+3)^3=(a n+9)^3+(c n)^3 := by
  apply mul_left_cancel₀ (by norm_num : (4 : ℤ)≠0)
  linear_combination 9*pell n

theorem mixed_difference (n : ℕ) : (a n+9)+c n-a n-(c n+3)=6 := by ring

theorem positive (n : ℕ) (i j : Fin 2) : 0<rectangle n i j := by
  obtain ⟨ha,hac,_,_⟩ := growth_and_units n
  fin_cases i <;> fin_cases j <;> simp [rectangle] <;> omega

theorem ordered (n : ℕ) :
    (∀ i, StrictMono (rectangle n i)) ∧ (∀ j, StrictMono (fun i => rectangle n i j)) := by
  have hac := (growth_and_units n).2.1
  constructor <;> intro i j k h <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [rectangle] at h <;> norm_num [rectangle] <;> omega

theorem distinct (n : ℕ) : (rectangle n).Injective2 := by
  obtain ⟨_,hac,hc,ha⟩ := growth_and_units n
  have hbc : a n+9≠c n := by omega
  intro i j k l h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [rectangle] at h <;> norm_num [rectangle] <;> omega

/-- Coprimality of just the first row already makes the rectangle primitive. -/
theorem primitive (n : ℕ) : IsCoprime (a n) (a n+9) := by
  have h3 : IsCoprime (a n) (3 : ℤ) :=
    (Int.prime_three.coprime_iff_not_dvd.mpr (growth_and_units n).2.2.2).symm
  have hsq : IsCoprime (a n) ((3 : ℤ)^2) := h3.pow_right
  have h9 : IsCoprime (a n) (9 : ℤ) := by simpa using hsq
  have h : IsCoprime (a n) (9+a n*1) := IsCoprime.add_mul_left_right_iff.mpr h9
  simpa [add_comm] using h

theorem horizontal_odd (n : ℕ) : ¬ (2 : ℤ) ∣ horizontal n := by
  intro h
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd (horizontal n) 2).mpr h
  unfold horizontal at hc
  push_cast at hc
  have cube : ∀ x : ZMod 2, x^3=x := by decide
  simp only [cube] at hc
  rw [show (9 : ZMod 2)=1 by decide] at hc
  exact (by decide : (1 : ZMod 2)≠0) (by linear_combination hc)

theorem inert_divisor_eq_one (n : ℕ) (q : ℤ) (hq : 0<q) (support : InertSupported q)
    (hH : q ∣ horizontal n) (hV : q ∣ vertical n) : q=1 := by
  obtain ⟨ha,hac,_,_⟩ := growth_and_units n
  have h3 : ¬ (3 : ℤ) ∣ q := by
    intro h
    have := support 3 Nat.prime_three (by exact_mod_cast h)
    norm_num at this
  have hprimes : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ q →
      (p % 3 = 2 ∨ p = 3) ∧ ¬ (p : ℤ) ∣ a n := by
    intro p hp hpd
    refine ⟨.inl (support p hp hpd),?_⟩
    intro hpa
    have hb : (p : ℤ) ∣ (a n+9)^3 := by
      have hapow : (p : ℤ) ∣ (a n)^3 :=
        (dvd_pow_self (p : ℤ) (by decide : (3 : ℕ)≠0)).trans (pow_dvd_pow_of_dvd hpa 3)
      have h := dvd_add (hpd.trans hH) hapow
      simpa [horizontal] using h
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
      ((primitive n).isUnit_of_dvd' hpa (prime_dvd_of_dvd_cube hp hb))
  have hbound := rect_bound (a := a n) (b := a n+9) (c := c n) (d := c n+3)
    (κ := 1) (by omega) (by omega) (by omega) (cube_rectangle n)
    hH hV hprimes (.inr ⟨rfl,h3⟩)
  rw [mixed_difference n] at hbound
  have htwo : q≠2 := by
    rintro rfl
    exact horizontal_odd n hH
  by_contra hn
  have hq3 : (3 : ℤ)≤q := by omega
  have hsq : (3 : ℤ)^2≤q^2 := pow_le_pow_left₀ (by norm_num) hq3 2
  norm_num at hbound hsq
  omega

private theorem left_lt_gap {s t : ℤ} (hs : 0<s) (hst : s+1≤t) : s<t^3-s^3 := by
  have h := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).monotone hst
  nlinarith only [h, sq_nonneg s, hs]

theorem unbounded_gaps (M : ℤ) : ∃ n : ℕ, M < min (horizontal n) (vertical n) := by
  let n := M.toNat
  obtain ⟨ha,hac,_,_⟩ := growth_and_units n
  have hp : 0<a n := by omega
  have hMn : M ≤ (n : ℤ) := by dsimp [n]; omega
  have hM := hMn.trans_lt ha
  exact ⟨n,lt_min (hM.trans (left_lt_gap (t := a n+9) hp (by omega)))
    (hM.trans (left_lt_gap (t := c n) hp (by omega)))⟩

theorem inert_common_divisor_iff (n : ℕ) (q : ℤ) :
    (0 < q ∧ InertSupported q ∧ q ∣ horizontal n ∧ q ∣ vertical n) ↔ q = 1 := by
  constructor
  · rintro ⟨hq, support, hH, hV⟩
    exact inert_divisor_eq_one n q hq support hH hV
  · rintro rfl
    refine ⟨by decide, ?_, one_dvd _, one_dvd _⟩
    intro p hp h
    exact ((Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one h)).elim

theorem unbounded_with_q_one (M : ℤ) :
    ∃ n : ℕ, M < min (horizontal n) (vertical n) ∧
      ∀ q : ℤ, (0 < q ∧ InertSupported q ∧ q ∣ horizontal n ∧ q ∣ vertical n) ↔ q = 1 := by
  obtain ⟨n, hn⟩ := unbounded_gaps M
  exact ⟨n, hn, inert_common_divisor_iff n⟩

/-- Even the smaller of the two perpendicular gaps has no bound of the
form `K*q^2` on this family. -/
theorem no_local_quadratic_bound :
    ¬ ∃ K : ℤ, ∀ n : ℕ, ∀ q : ℤ, 0 < q → InertSupported q →
      q ∣ horizontal n → q ∣ vertical n → min (horizontal n) (vertical n) ≤ K*q^2 := by
  rintro ⟨K, bound⟩
  obtain ⟨n, hn⟩ := unbounded_gaps K
  obtain ⟨hq, support, hH, hV⟩ := (inert_common_divisor_iff n 1).mpr rfl
  exact hn.not_ge (by simpa using bound n 1 hq support hH hV)

#print axioms pell
#print axioms growth_and_units
#print axioms cube_rectangle
#print axioms mixed_difference
#print axioms positive
#print axioms ordered
#print axioms distinct
#print axioms primitive
#print axioms horizontal_odd
#print axioms inert_divisor_eq_one
#print axioms inert_common_divisor_iff
#print axioms unbounded_with_q_one
#print axioms no_local_quadratic_bound

end OMA.SemiMagicCubes.WholeSquarePellRectangle
