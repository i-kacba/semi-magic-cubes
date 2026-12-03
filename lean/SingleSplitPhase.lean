import RowUnitEquation
import RationalGapDenominator

/-!
# Row phases with a single split prime

Fix a prime `p ≡ 1 (mod 3)` and `z ∈ ℚ_[p]` with `z² + z + 1 = 0` (`exists_root`, by Hensel's
lemma).  `Phases p z hz` is the submonoid of elements `(A + B z) / pⁿ` with integers `A, B` and
`A² − AB + B² = p²ⁿ`.  It is closed under inverses (`inv_mem`), contains `z`, and its kernel of the
`p`-adic valuation consists of sixth roots of unity (`pow_six_of_norm`), because a `p`-adic unit
`A + B z` with integer `A, B` has `A² − AB + B² = 1`.

`phase_mem`: for positive integers `x, y` such that every prime `q ≡ 1 (mod 3)` dividing
`y³ − x³` is `p`, `RowUnitEquation.phase z x y = (x − z y)/(x − z² y)` lies in `Phases`.  After
removing `gcd(x, y)`, `phase = (x − z y)² / Q` with `Q = x² + xy + y²`; every prime of `Q` is `3`
or `p`, since an inert prime cannot divide `Q` for a coprime pair and `Q ∣ y³ − x³`; and `3 ∣ Q`
forces `x ≡ y (mod 3)`, `v₃(Q) = 1` and `3` dividing both coordinates `x² − y²`, `−2xy − y²` of
`(x − z y)²`.

`row_kernel` packages this for a row `a, b, c`: one submonoid contains `z` and the three row
phases, and any two of its elements with equal valuation have equal sixth powers.
-/

namespace OMA.SemiMagicCubes.SingleSplitPhase

variable {p : ℕ} [hp : Fact p.Prime]

/-- Elements `(A + B z) / pⁿ` with `A² − AB + B² = p²ⁿ`. -/
def Phases (p : ℕ) [Fact p.Prime] (z : ℚ_[p]) (hz : z ^ 2 + z + 1 = 0) : Submonoid ℚ_[p] where
  carrier := {u | ∃ (n : ℕ) (A B : ℤ), A ^ 2 - A * B + B ^ 2 = (p : ℤ) ^ (2 * n) ∧
    u * (p : ℚ_[p]) ^ n = A + B * z}
  mul_mem' := by
    rintro u v ⟨n, A, B, hN, hu⟩ ⟨m, C, D, hM, hv⟩
    refine ⟨n + m, A * C - B * D, A * D + B * C - B * D, ?_, ?_⟩
    · linear_combination (C ^ 2 - C * D + D ^ 2) * hN + (p : ℤ) ^ (2 * n) * hM
    · rw [pow_add, show u * v * ((p : ℚ_[p]) ^ n * (p : ℚ_[p]) ^ m) =
        (u * (p : ℚ_[p]) ^ n) * (v * (p : ℚ_[p]) ^ m) by ring, hu, hv]
      push_cast
      linear_combination (B : ℚ_[p]) * D * hz
  one_mem' := ⟨0, 1, 0, by norm_num, by simp⟩

variable {z : ℚ_[p]} (hz : z ^ 2 + z + 1 = 0)

theorem z_mem : z ∈ Phases p z hz := ⟨0, 0, 1, by norm_num, by simp⟩

theorem neg_one_mem : (-1 : ℚ_[p]) ∈ Phases p z hz := ⟨0, -1, 0, by norm_num, by simp⟩

include hz in
theorem z_cube : z ^ 3 = 1 := by linear_combination (z - 1) * hz

include hz in
/-- The conjugate `A + B z²` is `pⁿ / u`. -/
theorem mul_conj {u : ℚ_[p]} {n : ℕ} {A B : ℤ} (hN : A ^ 2 - A * B + B ^ 2 = (p : ℤ) ^ (2 * n))
    (hu : u * (p : ℚ_[p]) ^ n = A + B * z) :
    u * (((A - B : ℤ) : ℚ_[p]) + ((-B : ℤ) : ℚ_[p]) * z) = (p : ℚ_[p]) ^ n := by
  have hp0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hNK : ((A : ℚ_[p]) ^ 2 - A * B + B ^ 2) = (p : ℚ_[p]) ^ (2 * n) := by exact_mod_cast hN
  apply mul_right_cancel₀ hp0
  calc u * (((A - B : ℤ) : ℚ_[p]) + ((-B : ℤ) : ℚ_[p]) * z) * (p : ℚ_[p]) ^ n
      = (u * (p : ℚ_[p]) ^ n) * (((A - B : ℤ) : ℚ_[p]) + ((-B : ℤ) : ℚ_[p]) * z) := by ring
    _ = (p : ℚ_[p]) ^ n * (p : ℚ_[p]) ^ n := by
      rw [hu]
      push_cast
      linear_combination hNK - (B : ℚ_[p]) ^ 2 * hz

theorem inv_mem {u : ℚ_[p]} (hu : u ∈ Phases p z hz) : u ≠ 0 ∧ u⁻¹ ∈ Phases p z hz := by
  obtain ⟨n, A, B, hN, hu⟩ := hu
  have hc := mul_conj hz hN hu
  have hp0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hc
    exact hp0 hc.symm
  refine ⟨hu0, n, A - B, -B, by linear_combination hN, ?_⟩
  calc u⁻¹ * (p : ℚ_[p]) ^ n
      = u⁻¹ * (u * (((A - B : ℤ) : ℚ_[p]) + ((-B : ℤ) : ℚ_[p]) * z)) := by rw [hc]
    _ = ((A - B : ℤ) : ℚ_[p]) + ((-B : ℤ) : ℚ_[p]) * z := by
      rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]

include hz in
/-- The six Eisenstein units are sixth roots of unity. -/
theorem unit_pow_six {a b : ℤ} (h : a ^ 2 - a * b + b ^ 2 = 1) : ((a : ℚ_[p]) + b * z) ^ 6 = 1 := by
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (2 * a - b)]
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (2 * b - a)]
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨ha1, ha2⟩ := ha
  interval_cases a <;> interval_cases b <;> push_cast <;>
    first
    | (norm_num at h <;> done)
    | linear_combination
    | linear_combination (z - 1) * (z ^ 3 + 1) * hz
    | linear_combination z * (z + 2) * (z ^ 2 + 3 * z + 3) * hz

/-- The kernel of the valuation on `Phases` consists of sixth roots of unity. -/
theorem pow_six_of_norm (hp3 : p ≠ 3) {u : ℚ_[p]} (hu : u ∈ Phases p z hz) (h1 : ‖u‖ = 1) :
    u ^ 6 = 1 := by
  obtain ⟨n, A, B, hN, hu'⟩ := hu
  have hc := mul_conj hz hN hu'
  have hpn : ‖(p : ℚ_[p]) ^ n‖ = (p : ℝ) ^ (-(n : ℤ)) := by
    rw [norm_pow, Padic.norm_p, zpow_neg, zpow_natCast, inv_pow]
  have hz1 : ‖z‖ = 1 := by
    have : ‖z‖ ^ 3 = 1 := by rw [← norm_pow, z_cube hz, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by norm_num)).mp this
  have h3 : ‖(1 : ℚ_[p]) + 2 * z‖ = 1 := by
    have e : ((1 : ℚ_[p]) + 2 * z) ^ 2 = -((3 : ℕ) : ℚ_[p]) := by
      push_cast
      linear_combination 4 * hz
    have n3 : ‖((3 : ℕ) : ℚ_[p])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hp.out Nat.prime_three).mpr hp3)
    have : ‖(1 : ℚ_[p]) + 2 * z‖ ^ 2 = 1 := by rw [← norm_pow, e, norm_neg, n3]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have hX : ‖(A : ℚ_[p]) + B * z‖ = (p : ℝ) ^ (-(n : ℤ)) := by
    rw [← hu', norm_mul, h1, one_mul, hpn]
  have hY : ‖((A - B : ℤ) : ℚ_[p]) + ((-B : ℤ) : ℚ_[p]) * z‖ = (p : ℝ) ^ (-(n : ℤ)) := by
    have := congrArg norm hc
    rw [norm_mul, h1, one_mul] at this
    rw [this, hpn]
  have hBd : (p : ℤ) ^ n ∣ B := by
    rw [← Padic.norm_int_le_pow_iff_dvd]
    have e : (B : ℚ_[p]) * (1 + 2 * z) =
        ((A : ℚ_[p]) + B * z) + -(((A - B : ℤ) : ℚ_[p]) + ((-B : ℤ) : ℚ_[p]) * z) := by
      push_cast
      ring
    have := Padic.nonarchimedean ((A : ℚ_[p]) + (B : ℚ_[p]) * z)
      (-(((A - B : ℤ) : ℚ_[p]) + ((-B : ℤ) : ℚ_[p]) * z))
    rw [← e, norm_mul, h3, mul_one, norm_neg, hX, hY, max_self] at this
    exact this
  have hAd : (p : ℤ) ^ n ∣ A := by
    rw [← Padic.norm_int_le_pow_iff_dvd]
    have hB' : ‖(B : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := (Padic.norm_int_le_pow_iff_dvd B n).mpr hBd
    have := Padic.nonarchimedean ((A : ℚ_[p]) + (B : ℚ_[p]) * z) (-((B : ℚ_[p]) * z))
    rw [show (A : ℚ_[p]) + (B : ℚ_[p]) * z + -((B : ℚ_[p]) * z) = (A : ℚ_[p]) by ring, norm_neg,
      norm_mul, hz1, mul_one, hX] at this
    exact this.trans (max_le le_rfl hB')
  obtain ⟨A₀, rfl⟩ := hAd
  obtain ⟨B₀, rfl⟩ := hBd
  have hpz : ((p : ℤ) ^ n) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
  have hN0 : A₀ ^ 2 - A₀ * B₀ + B₀ ^ 2 = 1 := by
    apply mul_left_cancel₀ hpz
    linear_combination hN
  have hp0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hu0 : u = (A₀ : ℚ_[p]) + B₀ * z := by
    apply mul_right_cancel₀ hp0
    rw [hu']
    push_cast
    ring
  rw [hu0]
  exact unit_pow_six hz hN0

/-- Two elements of `Phases` with equal valuation have equal sixth powers. -/
theorem pow_six_eq (hp1 : p % 3 = 1) {u v : ℚ_[p]} (hu : u ∈ Phases p z hz)
    (hv : v ∈ Phases p z hz) (h : u.valuation = v.valuation) : u ^ 6 = v ^ 6 := by
  obtain ⟨hv0, hvi⟩ := inv_mem hz hv
  have hu0 := (inv_mem hz hu).1
  have hw := (Phases p z hz).mul_mem hu hvi
  have hw0 : u * v⁻¹ ≠ 0 := mul_ne_zero hu0 (inv_ne_zero hv0)
  have hval : (u * v⁻¹).valuation = 0 := by
    rw [Padic.valuation_mul hu0 (inv_ne_zero hv0), Padic.valuation_inv, h]
    ring
  have hn : ‖u * v⁻¹‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation hw0, hval]
    simp
  have := pow_six_of_norm hz (by omega) hw hn
  rw [mul_pow, inv_pow] at this
  exact (mul_inv_eq_one₀ (pow_ne_zero _ hv0)).mp this

include hz in
theorem den_ne {x y : ℤ} (hx : 0 < x) : (x : ℚ_[p]) + y + y * z ≠ 0 := by
  intro h
  have hQ : ((x ^ 2 + x * y + y ^ 2 : ℤ) : ℚ_[p]) = 0 := by
    push_cast
    linear_combination ((x : ℚ_[p]) - y * z) * h + (y : ℚ_[p]) ^ 2 * hz
  have hpos : 0 < x ^ 2 + x * y + y ^ 2 := by nlinarith [sq_nonneg (x + y), sq_nonneg y]
  exact hpos.ne' (by exact_mod_cast hQ)

open RationalGapDenominator in
/-- A row phase lies in `Phases` when `p` is the only split prime of the cube gap. -/
theorem phase_mem {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hs : ∀ q : ℕ, q.Prime → q % 3 = 1 → (q : ℤ) ∣ y ^ 3 - x ^ 3 → q = p) :
    RowUnitEquation.phase z (x : ℚ) (y : ℚ) ∈ Phases p z hz := by
  obtain ⟨g, x₀, y₀, hg, hco, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx.ne')
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hx₀ : 0 < x₀ := pos_of_mul_pos_left hx hg'.le
  -- the common factor cancels
  have hom : RowUnitEquation.phase z ((x₀ * g : ℤ) : ℚ) ((y₀ * g : ℤ) : ℚ) =
      ((x₀ : ℚ_[p]) - y₀ * z) / ((x₀ : ℚ_[p]) + y₀ + y₀ * z) := by
    have d1 := den_ne hz (x := x₀ * g) (y := y₀ * g) (by positivity)
    have d2 := den_ne hz (x := x₀) (y := y₀) hx₀
    unfold RowUnitEquation.phase
    push_cast at d1 ⊢
    rw [div_eq_div_iff d1 d2]
    ring
  have hcop (q : ℕ) (hq : q.Prime) (h1 : (q : ℤ) ∣ x₀) (h2 : (q : ℤ) ∣ y₀) : False := by
    have := Int.dvd_coe_gcd h1 h2
    rw [hco] at this
    exact hq.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  have hQdef : Q x₀ y₀ = x₀ ^ 2 + x₀ * y₀ + y₀ ^ 2 := rfl
  have hQpos : 0 < Q x₀ y₀ := by rw [hQdef]; nlinarith [sq_nonneg (x₀ + y₀), sq_nonneg y₀]
  have hgap : Q x₀ y₀ ∣ (y₀ * g) ^ 3 - (x₀ * g) ^ 3 := ⟨(y₀ - x₀) * g ^ 3, by rw [hQdef]; ring⟩
  have hcube : Q x₀ y₀ ∣ x₀ ^ 3 - y₀ ^ 3 := ⟨x₀ - y₀, by rw [hQdef]; ring⟩
  -- a prime of `Q` divides neither coordinate
  have hqx (q : ℕ) (hq : q.Prime) (hd : (q : ℤ) ∣ Q x₀ y₀) : ¬ (q : ℤ) ∣ x₀ := by
    intro h1
    apply hcop q hq h1
    have : (q : ℤ) ∣ y₀ ^ 2 := by
      have e : y₀ ^ 2 = Q x₀ y₀ - x₀ * (x₀ + y₀) := by rw [hQdef]; ring
      rw [e]
      exact dvd_sub hd (dvd_mul_of_dvd_left h1 _)
    exact (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow this
  -- every prime of `Q` other than `3` is `p`
  have hprime (q : ℕ) (hq : q.Prime) (hq3 : q ≠ 3) (hd : (q : ℤ) ∣ Q x₀ y₀) : q = p := by
    have hux := hqx q hq hd
    rcases (by omega : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2) with h0 | h1 | h2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm hq3
    · exact hs q hq h1 (hd.trans hgap)
    · exfalso
      have hxy : (q : ℤ) ∣ x₀ - y₀ := by
        have h := root_congr hq h2 (u := y₀) (v := x₀) hux
          (by rw [show y₀ ^ 3 - x₀ ^ 3 = -(x₀ ^ 3 - y₀ ^ 3) by ring]
              exact (hd.trans hcube).neg_right)
        rw [show x₀ - y₀ = -(y₀ - x₀) by ring]
        exact h.neg_right
      exact Q_not_dvd hq hq3 hux hxy hd
  -- remove the factor `3`
  obtain ⟨e, Q₁, hQe, he, h3Q, hNA, hNB⟩ : ∃ e Q₁ : ℤ, Q x₀ y₀ = e * Q₁ ∧ 0 < e ∧
      ¬ (3 : ℤ) ∣ Q₁ ∧ e ∣ x₀ ^ 2 - y₀ ^ 2 ∧ e ∣ -2 * x₀ * y₀ - y₀ ^ 2 := by
    by_cases h3 : (3 : ℤ) ∣ Q x₀ y₀
    · have hux := hqx 3 Nat.prime_three (by exact_mod_cast h3)
      have hxy : (3 : ℤ) ∣ x₀ - y₀ := root_congr_three (h3.trans hcube)
      obtain ⟨k, hk, hk3⟩ := Q_three (by exact_mod_cast hux) hxy
      obtain ⟨t, ht⟩ := hxy
      exact ⟨3, k, hk, by norm_num, hk3, ⟨t * (x₀ + y₀), by linear_combination (x₀ + y₀) * ht⟩,
        ⟨-y₀ * (y₀ + 2 * t), by linear_combination (-2 * y₀) * ht⟩⟩
    · exact ⟨1, Q x₀ y₀, by ring, one_pos, h3, one_dvd _, one_dvd _⟩
  have hQ₁pos : 0 < Q₁ := by nlinarith
  -- the rest is a power of `p`
  have hpow : Q₁.natAbs = p ^ Q₁.natAbs.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (Int.natAbs_ne_zero.mpr hQ₁pos.ne')
    intro q hq hqd
    have hqd' : (q : ℤ) ∣ Q₁ := Int.ofNat_dvd_left.mpr hqd
    have hq3 : q ≠ 3 := by
      rintro rfl
      exact h3Q (by exact_mod_cast hqd')
    exact hprime q hq hq3 (by rw [hQe]; exact hqd'.mul_left e)
  set k := Q₁.natAbs.primeFactorsList.length
  have hQ₁ : Q₁ = (p : ℤ) ^ k := by
    have := congrArg (fun m : ℕ => (m : ℤ)) hpow
    simp only [Int.natCast_natAbs, abs_of_pos hQ₁pos, Nat.cast_pow] at this
    exact this
  obtain ⟨A, hA⟩ := hNA
  obtain ⟨B, hB⟩ := hNB
  have hnorm : A ^ 2 - A * B + B ^ 2 = (p : ℤ) ^ (2 * k) := by
    have id : (x₀ ^ 2 - y₀ ^ 2) ^ 2 - (x₀ ^ 2 - y₀ ^ 2) * (-2 * x₀ * y₀ - y₀ ^ 2) +
        (-2 * x₀ * y₀ - y₀ ^ 2) ^ 2 = Q x₀ y₀ ^ 2 := by rw [hQdef]; ring
    rw [hA, hB, hQe, hQ₁] at id
    apply mul_left_cancel₀ (pow_ne_zero 2 he.ne')
    linear_combination id
  refine ⟨k, A, B, hnorm, ?_⟩
  rw [hom, div_mul_eq_mul_div, div_eq_iff (den_ne hz hx₀)]
  have key : ((x₀ : ℚ_[p]) - y₀ * z) * ((Q x₀ y₀ : ℤ) : ℚ_[p]) =
      (((x₀ ^ 2 - y₀ ^ 2 : ℤ) : ℚ_[p]) + ((-2 * x₀ * y₀ - y₀ ^ 2 : ℤ) : ℚ_[p]) * z) *
        ((x₀ : ℚ_[p]) + y₀ + y₀ * z) := by
    rw [hQdef]
    push_cast
    linear_combination ((y₀ : ℚ_[p]) ^ 2 * (2 * x₀ + y₀)) * hz
  rw [hQe, hQ₁, hA, hB] at key
  push_cast at key
  have he0 : (e : ℚ_[p]) ≠ 0 := by exact_mod_cast he.ne'
  apply mul_left_cancel₀ he0
  linear_combination key

/-- For `p ≡ 1 (mod 3)` a primitive cube root of unity exists in `ℚ_[p]`. -/
theorem exists_root (hp1 : p % 3 = 1) : ∃ z : ℚ_[p], z ^ 2 + z + 1 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdiv : p - 1 = 3 * (p / 3) := by omega
  have h3 : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units, hdiv]
    exact dvd_mul_right 3 _
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 3 h3
  have ht3 : t ^ 3 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  have ht1 : t ≠ 1 := by
    intro h
    rw [h, orderOf_one] at ht
    norm_num at ht
  have hs : (t : ZMod p) ^ 2 + (t : ZMod p) + 1 = 0 := by
    have h1 : (t : ZMod p) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, ht3, Units.val_one]
    have h2 : (t : ZMod p) - 1 ≠ 0 := sub_ne_zero.mpr fun h => ht1 (Units.val_eq_one.mp h)
    have : ((t : ZMod p) - 1) * ((t : ZMod p) ^ 2 + (t : ZMod p) + 1) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left h2
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ZMod p) = (t : ZMod p) := ⟨(t : ZMod p).val, by simp⟩
  have dvd : (p : ℤ) ∣ n ^ 2 + n + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hn]
    exact hs
  have ndvd : ¬ (p : ℤ) ∣ 2 * n + 1 := by
    intro h
    have h3' : (p : ℤ) ∣ 3 := by
      have e : (3 : ℤ) = 4 * (n ^ 2 + n + 1) - (2 * n + 1) ^ 2 := by ring
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right dvd _) (dvd_pow h two_ne_zero)
    have : p ∣ 3 := by exact_mod_cast h3'
    rcases (Nat.dvd_prime Nat.prime_three).mp this with h | h
    · exact hp.out.one_lt.ne' h
    · omega
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hF : F.aeval (n : ℤ_[p]) = ((n ^ 2 + n + 1 : ℤ) : ℤ_[p]) := by simp [F]
  have hD : F.derivative.aeval (n : ℤ_[p]) = 2 * (n : ℤ_[p]) + 1 := by
    simp [F]
    norm_num
  have hD1 : ‖2 * (n : ℤ_[p]) + 1‖ = 1 := by
    have h := le_antisymm (PadicInt.norm_le_one _)
      (not_lt.mp fun h => ndvd ((PadicInt.norm_int_lt_one_iff_dvd (2 * n + 1)).mp h))
    push_cast at h
    exact h
  have hF1 : ‖((n ^ 2 + n + 1 : ℤ) : ℤ_[p])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd _).mpr dvd
  obtain ⟨w, hw, -⟩ := hensels_lemma (F := F) (a := (n : ℤ_[p]))
    (by rw [hF, hD, hD1]; simpa using hF1)
  have hw' : w ^ 2 + w + 1 = 0 := by simpa [F] using hw
  refine ⟨(w : ℚ_[p]), ?_⟩
  have := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hw'
  push_cast at this
  exact this

include hz in
/-- One submonoid contains `z` and the three phases of a positive integer row whose cube gaps have
no split prime other than `p`; within it, equal valuation forces equal sixth powers. -/
theorem row_kernel (hp1 : p % 3 = 1) {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : ∀ q : ℕ, q.Prime → q % 3 = 1 → (q : ℤ) ∣ b ^ 3 - a ^ 3 → q = p)
    (hbc : ∀ q : ℕ, q.Prime → q % 3 = 1 → (q : ℤ) ∣ c ^ 3 - b ^ 3 → q = p)
    (hac : ∀ q : ℕ, q.Prime → q % 3 = 1 → (q : ℤ) ∣ c ^ 3 - a ^ 3 → q = p) :
    ∃ M : Submonoid ℚ_[p], z ∈ M ∧ RowUnitEquation.phase z (a : ℚ) (b : ℚ) ∈ M ∧
      RowUnitEquation.phase z (b : ℚ) (c : ℚ) ∈ M ∧ RowUnitEquation.phase z (a : ℚ) (c : ℚ) ∈ M ∧
      ∀ {u v : ℚ_[p]}, u ∈ M → v ∈ M → u.valuation = v.valuation → u ^ 6 = v ^ 6 :=
  ⟨Phases p z hz, z_mem hz, phase_mem hz ha hb hab, phase_mem hz hb hc hbc,
    phase_mem hz ha hc hac, fun hu hv h => pow_six_eq hz hp1 hu hv h⟩

#print axioms z_mem
#print axioms inv_mem
#print axioms pow_six_of_norm
#print axioms pow_six_eq
#print axioms phase_mem
#print axioms exists_root
#print axioms row_kernel

end OMA.SemiMagicCubes.SingleSplitPhase

/- ## Status (2026-11-30)

Checked with pinned Lean 4.33.1 (formal-conjectures 9097e2f9) in import order
`CubeRectangle RationalGapDenominator RowUnitEquation SingleSplitPhase`: exit 0, no warnings;
every axiom report lists only `propext`, `Classical.choice` and `Quot.sound`; no `sorry`,
`native_decide` or new axioms.

Proved: `exists_root` (for `p ≡ 1 (mod 3)`), `z_mem`, `neg_one_mem`, `inv_mem`, `phase_mem` (no
condition on `p` beyond primality and the split-prime hypothesis on the gap), `pow_six_of_norm`
(`p ≠ 3`), `pow_six_eq` (`p ≡ 1 (mod 3)`), and `row_kernel`.  The classification
`(a, b, c) = a (1, 2, 4)` and the grid exclusion are left to `SingleSplitRow`.
-/
