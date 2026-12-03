import CubeRectangle

/-!
# Rational grids with the §4 gaps need a split prime in the denominator

`global_descent_mixed_differences.md` §4: for a prime `p ≡ 2 (mod 3)`, `p ≥ 5`, prescribe the
first row of roots `1, 1+p, 1+3p` and the first column `1, 1+4p, 1+7p`. This fixes the four
adjacent cube gaps. Consider any positive rational grid with exactly these gaps, translated by
an arbitrary base: `x i j ^ 3 = x 0 0 ^ 3 + rowOff p i + colOff p j` (`GapGrid`). Let `W` be the
least common denominator of its nine roots (`lcd`), and split `W = I * J`, where `J` has only
prime factors `≡ 1 (mod 3)` and `I` none. With `κ² = 9` if `3 ∣ W` and `1` otherwise:

  `4 p² I^5 < κ² J (1 + 3p)`                         (`rational_bound`)

In particular `W` has a prime factor `≡ 1 (mod 3)` (`rational_split_prime`).

The proof follows §§2–4 on the primitive numerator array `y = W x` (`core_bound`).
* At each prime of `W` and at `p`, all nine numerators are units (minimality of `W`,
  respectively the gap valuation one at `p`).
* At every such prime `q ≡ 2 (mod 3)` the roots agree mod `q`, so the three quadratic factors
  of the identity `3 H V (b+c) = m Q(a,b) Q(a,c) Q(b+c-a,d)` are units. At `q = 3` each has
  valuation exactly one.
* Hence `(p I³)² ∣ κ² m` for each adjacent mixed difference `m` (`rect_bound`).
* The four adjacent mixed differences sum to the outer one, which is below the outer
  horizontal root increment `< W (1+3p)`.
-/

namespace OMA.SemiMagicCubes.RationalGapDenominator

open OMA.SemiMagicCubes

/-- Cumulative vertical offsets: first column roots `1, 1+4p, 1+7p`. -/
def rowOff (p : ℤ) : Fin 3 → ℤ := ![0, (1 + 4 * p) ^ 3 - 1, (1 + 7 * p) ^ 3 - 1]

/-- Cumulative horizontal offsets: first row roots `1, 1+p, 1+3p`. -/
def colOff (p : ℤ) : Fin 3 → ℤ := ![0, (1 + p) ^ 3 - 1, (1 + 3 * p) ^ 3 - 1]

/-- The Eisenstein norm form. -/
def Q (u v : ℤ) : ℤ := u ^ 2 + u * v + v ^ 2

/-! ## Local facts -/

lemma prime_dvd_of_dvd_cube {q : ℕ} (hq : q.Prime) {u : ℤ} (h : (q : ℤ) ∣ u ^ 3) : (q : ℤ) ∣ u :=
  (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow h

/-- At `q ≡ 2 (mod 3)` equal unit cubes have equal roots. -/
lemma root_congr {q : ℕ} (hq : q.Prime) (h2 : q % 3 = 2) {u v : ℤ} (hv : ¬ (q : ℤ) ∣ v)
    (h : (q : ℤ) ∣ u ^ 3 - v ^ 3) : (q : ℤ) ∣ u - v := by
  have : Fact q.Prime := ⟨hq⟩
  have hv' : (v : ZMod q) ≠ 0 := fun e => hv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp e)
  have h' : (u : ZMod q) ^ 3 = (v : ZMod q) ^ 3 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr h
    push_cast at this
    exact sub_eq_zero.mp this
  set X : ZMod q := (u : ZMod q) * (v : ZMod q)⁻¹ with hXdef
  have hX3 : X ^ 3 = 1 := by
    rw [hXdef, mul_pow, h', inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hv')]
  have hX0 : X ≠ 0 := by intro h0; rw [h0] at hX3; norm_num at hX3
  have hF : X ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hX0
  obtain ⟨t, ht⟩ : ∃ t, q - 1 = 3 * t + 1 := ⟨(q - 1) / 3, by have := hq.two_le; omega⟩
  have hX1 : X = 1 := by
    have e : X ^ (q - 1) = X := by rw [ht, pow_succ, pow_mul, hX3, one_pow, one_mul]
    rw [hF] at e; exact e.symm
  have huv : (u : ZMod q) = (v : ZMod q) := by
    have := congrArg (· * (v : ZMod q)) hX1
    simp only [hXdef, one_mul, mul_assoc, inv_mul_cancel₀ hv', mul_one] at this
    exact this
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  push_cast
  rw [huv, sub_self]

/-- At 3: `u³ ≡ u (mod 3)`. -/
lemma root_congr_three {u v : ℤ} (h : (3 : ℤ) ∣ u ^ 3 - v ^ 3) : (3 : ℤ) ∣ u - v := by
  have key : ∀ x y : ZMod 3, x ^ 3 - y ^ 3 = 0 → x - y = 0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
  push_cast at this ⊢
  exact key _ _ this

lemma Q_not_dvd {q : ℕ} (hq : q.Prime) (h3 : q ≠ 3) {u v : ℤ} (hu : ¬ (q : ℤ) ∣ u)
    (huv : (q : ℤ) ∣ u - v) : ¬ (q : ℤ) ∣ Q u v := by
  intro h
  have hpz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have e : 3 * u ^ 2 = Q u v + (u - v) * (v + 2 * u) := by unfold Q; ring
  have h1 : (q : ℤ) ∣ 3 * u ^ 2 := by rw [e]; exact dvd_add h (huv.mul_right _)
  rcases hpz.dvd_or_dvd h1 with h3' | h3'
  · have : q ∣ 3 := by exact_mod_cast h3'
    exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp this)
  · exact hu (hpz.dvd_of_dvd_pow h3')

lemma Q_three {u v : ℤ} (hu : ¬ (3 : ℤ) ∣ u) (huv : (3 : ℤ) ∣ u - v) :
    ∃ k, Q u v = 3 * k ∧ ¬ (3 : ℤ) ∣ k := by
  obtain ⟨t, ht⟩ := huv
  have hv : v = u - 3 * t := by linarith
  refine ⟨3 * t ^ 2 + u * v, by unfold Q; rw [hv]; ring, fun h => hu ?_⟩
  have h2 : (3 : ℤ) ∣ u ^ 2 := by
    have e : u ^ 2 = (3 * t ^ 2 + u * v) - 3 * (t ^ 2 - u * t) := by rw [hv]; ring
    rw [e]; exact dvd_sub h (dvd_mul_right _ _)
  exact Int.Prime.dvd_mul' (by norm_num) (by simpa [sq] using h2) |>.elim id id

lemma isCoprime_of_primes {N X : ℤ} (h : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ N → ¬ (q : ℤ) ∣ X) :
    IsCoprime N X := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  apply Nat.coprime_of_dvd
  intro k hk hkN hkX
  exact h k hk (Int.ofNat_dvd_left.mpr hkN) (Int.ofNat_dvd_left.mpr hkX)

/-! ## One rectangle -/

/-- The quartic identity behind §1 (1): `3 H V (b+c) = m Q(a,b) Q(a,c) Q(b+c-a,d)`. -/
lemma rect_identity (a b c d : ℤ) (h : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) :
    3 * ((b ^ 3 - a ^ 3) * (c ^ 3 - a ^ 3)) * (b + c) =
      (b + c - a - d) * (Q a b * Q a c * Q (b + c - a) d) := by
  unfold Q
  linear_combination (a ^ 2 + a * b + b ^ 2) * (a ^ 2 + a * c + c ^ 2) * h

/-- §2 (3) for one rectangle: `N² ≤ κ² m` when `N` divides both gaps and all prime factors of
`N` are `3` or `≡ 2 (mod 3)` with the corner `a` a unit there. `κ = 3` exactly when `3 ∣ N`. -/
theorem rect_bound {a b c d N κ : ℤ} (ha : 0 < a) (hab : a < b) (hac : a < c)
    (hcube : a ^ 3 + d ^ 3 = b ^ 3 + c ^ 3) (hNH : N ∣ b ^ 3 - a ^ 3) (hNV : N ∣ c ^ 3 - a ^ 3)
    (hprimes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ N → (q % 3 = 2 ∨ q = 3) ∧ ¬ (q : ℤ) ∣ a)
    (hκ : (κ = 3 ∧ (3 : ℤ) ∣ N) ∨ (κ = 1 ∧ ¬ (3 : ℤ) ∣ N)) :
    N ^ 2 ≤ κ ^ 2 * (b + c - a - d) := by
  have hm := mixed_difference_pos a b c d ha hab hac hcube
  -- local structure at each prime of N
  have loc : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ N →
      ¬ (q : ℤ) ∣ a ∧ (q : ℤ) ∣ a - b ∧ (q : ℤ) ∣ a - c ∧
        ¬ (q : ℤ) ∣ (b + c - a) ∧ (q : ℤ) ∣ (b + c - a) - d := by
    intro q hq hqN
    obtain ⟨hcls, hua⟩ := hprimes q hq hqN
    have hH := hqN.trans hNH
    have hV := hqN.trans hNV
    have hD : (q : ℤ) ∣ d ^ 3 - a ^ 3 := by
      have e : d ^ 3 - a ^ 3 = (b ^ 3 - a ^ 3) + (c ^ 3 - a ^ 3) := by linear_combination hcube
      rw [e]; exact dvd_add hH hV
    have cong : ∀ u : ℤ, (q : ℤ) ∣ u ^ 3 - a ^ 3 → (q : ℤ) ∣ u - a := fun u hu => by
      rcases hcls with h2 | h3
      · exact root_congr hq h2 hua hu
      · subst h3; exact root_congr_three hu
    have hb := cong b hH
    have hc := cong c hV
    have hd := cong d hD
    refine ⟨hua, ?_, ?_, ?_, ?_⟩
    · have := (dvd_neg).mpr hb; rwa [neg_sub] at this
    · have := (dvd_neg).mpr hc; rwa [neg_sub] at this
    · intro h
      apply hua
      have e : a = (b + c - a) - (b - a) - (c - a) := by ring
      rw [e]; exact dvd_sub (dvd_sub h hb) hc
    · have e : (b + c - a) - d = (b - a) + (c - a) - (d - a) := by ring
      rw [e]; exact dvd_sub (dvd_add hb hc) hd
  have hid := rect_identity a b c d hcube
  have hN2 : N ^ 2 ∣ 3 * ((b ^ 3 - a ^ 3) * (c ^ 3 - a ^ 3)) * (b + c) := by
    rw [sq]; exact ((mul_dvd_mul hNH hNV).mul_left 3).mul_right _
  rcases hκ with ⟨rfl, h3N⟩ | ⟨rfl, h3N⟩
  · -- κ = 3: each quadratic factor is 3 times a 3-adic unit
    obtain ⟨h3a, hab3, hac3, h3u, hud3⟩ := loc 3 Nat.prime_three (by exact_mod_cast h3N)
    obtain ⟨k1, hk1, hk1'⟩ := Q_three h3a hab3
    obtain ⟨k2, hk2, hk2'⟩ := Q_three h3a hac3
    obtain ⟨k3, hk3, hk3'⟩ := Q_three h3u hud3
    have hcop : IsCoprime N (k1 * k2 * k3) := by
      apply isCoprime_of_primes
      intro q hq hqN hqk
      have hpz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      obtain ⟨hqa, hqab, hqac, hqu, hqud⟩ := loc q hq hqN
      by_cases hq3 : q = 3
      · subst hq3
        rcases hpz.dvd_or_dvd hqk with h | h
        · rcases hpz.dvd_or_dvd h with h | h
          · exact hk1' (by exact_mod_cast h)
          · exact hk2' (by exact_mod_cast h)
        · exact hk3' (by exact_mod_cast h)
      · have nk : ∀ {u v k : ℤ}, Q u v = 3 * k → ¬ (q : ℤ) ∣ Q u v → ¬ (q : ℤ) ∣ k :=
          fun e hn hk => hn (by rw [e]; exact hk.mul_left 3)
        rcases hpz.dvd_or_dvd hqk with h | h
        · rcases hpz.dvd_or_dvd h with h | h
          · exact nk hk1 (Q_not_dvd hq hq3 hqa hqab) h
          · exact nk hk2 (Q_not_dvd hq hq3 hqa hqac) h
        · exact nk hk3 (Q_not_dvd hq hq3 hqu hqud) h
    have e : 3 * ((b ^ 3 - a ^ 3) * (c ^ 3 - a ^ 3)) * (b + c) =
        3 * (9 * (b + c - a - d)) * (k1 * k2 * k3) := by rw [hid, hk1, hk2, hk3]; ring
    rw [e] at hN2
    have h9 : N ^ 2 ∣ 3 * (9 * (b + c - a - d)) := (hcop.pow_left).dvd_of_dvd_mul_right hN2
    -- remove the extra factor 3: N² divides 27 m, and 3 ∣ N so compare via N² ∣ 9m
    have h9' : N ^ 2 ∣ 9 * (b + c - a - d) := by
      have hid9 : (b ^ 3 - a ^ 3) * (c ^ 3 - a ^ 3) * (b + c) = 9 * (b + c - a - d) * (k1 * k2 * k3) := by
        have := e; rw [hid] at this; linarith
      have hHV : N ^ 2 ∣ (b ^ 3 - a ^ 3) * (c ^ 3 - a ^ 3) * (b + c) := by
        rw [sq]; exact (mul_dvd_mul hNH hNV).mul_right _
      rw [hid9] at hHV
      exact (hcop.pow_left).dvd_of_dvd_mul_right hHV
    have := Int.le_of_dvd (by positivity) h9'
    linarith
  · -- κ = 1: the quadratic factors are units at every prime of N
    have hcop : IsCoprime N (Q a b * Q a c * Q (b + c - a) d) := by
      apply isCoprime_of_primes
      intro q hq hqN hqk
      have hpz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      obtain ⟨hqa, hqab, hqac, hqu, hqud⟩ := loc q hq hqN
      have hq3 : q ≠ 3 := by rintro rfl; exact h3N (by exact_mod_cast hqN)
      rcases hpz.dvd_or_dvd hqk with h | h
      · rcases hpz.dvd_or_dvd h with h | h
        · exact Q_not_dvd hq hq3 hqa hqab h
        · exact Q_not_dvd hq hq3 hqa hqac h
      · exact Q_not_dvd hq hq3 hqu hqud h
    rw [hid] at hN2
    have := Int.le_of_dvd hm ((hcop.pow_left).dvd_of_dvd_mul_right hN2)
    linarith

/-! ## The primitive numerator array -/

lemma rowOff_dvd (p : ℤ) (i : Fin 3) : p ∣ rowOff p i := by
  fin_cases i
  · simp [rowOff]
  · exact ⟨12 + 48 * p + 64 * p ^ 2, by simp [rowOff]; ring⟩
  · exact ⟨21 + 147 * p + 343 * p ^ 2, by simp [rowOff]; ring⟩

lemma colOff_dvd (p : ℤ) (j : Fin 3) : p ∣ colOff p j := by
  fin_cases j
  · simp [colOff]
  · exact ⟨3 + 3 * p + p ^ 2, by simp [colOff]; ring⟩
  · exact ⟨9 + 27 * p + 27 * p ^ 2, by simp [colOff]; ring⟩

/-- Core bound for a primitive numerator array `y = W x`. -/
theorem core_bound {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) (hp5 : 5 ≤ p) {W I J : ℕ}
    (hW : W = I * J) (hW0 : 0 < W)
    (hJ : ∀ q, q.Prime → q ∣ J → q % 3 = 1) (hI : ∀ q, q.Prime → q ∣ I → q % 3 ≠ 1)
    (y : Fin 3 → Fin 3 → ℤ) (hpos : ∀ i j, 0 < y i j)
    (hcube : ∀ i j, y i j ^ 3 = y 0 0 ^ 3 + (W : ℤ) ^ 3 * (rowOff p i + colOff p j))
    (hprim : ∀ q : ℕ, q.Prime → q ∣ W → ∃ i j, ¬ (q : ℤ) ∣ y i j) :
    4 * (p : ℤ) ^ 2 * (I : ℤ) ^ 5 < (if 3 ∣ W then 9 else 1) * (J : ℤ) * (1 + 3 * p) := by
  have hI0 : 0 < I := Nat.pos_of_ne_zero fun h => by simp [h] at hW; omega
  have hdiff : ∀ i j k l, y i j ^ 3 - y k l ^ 3 =
      (W : ℤ) ^ 3 * ((rowOff p i + colOff p j) - (rowOff p k + colOff p l)) := by
    intro i j k l; rw [hcube i j, hcube k l]; ring
  -- Step A: units at the primes of W
  have unitW : ∀ q : ℕ, q.Prime → q ∣ W → ∀ i j, ¬ (q : ℤ) ∣ y i j := by
    intro q hq hqW i j hqy
    obtain ⟨i0, j0, h0⟩ := hprim q hq hqW
    apply h0
    apply prime_dvd_of_dvd_cube hq
    have hWq : (q : ℤ) ∣ (W : ℤ) ^ 3 := dvd_pow (by exact_mod_cast hqW) (by norm_num)
    have e : y i0 j0 ^ 3 = y i j ^ 3 - (y i j ^ 3 - y i0 j0 ^ 3) := by ring
    rw [e, hdiff]
    exact dvd_sub (dvd_pow hqy (by norm_num)) (hWq.mul_right _)
  -- Step B: units at p
  have unitp : ∀ i j, ¬ (p : ℤ) ∣ y i j := by
    by_cases hpW : p ∣ W
    · exact unitW p hp hpW
    intro i j hpy
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have offd : ∀ i j, (p : ℤ) ∣ rowOff p i + colOff p j :=
      fun i j => dvd_add (rowOff_dvd _ i) (colOff_dvd _ j)
    have hall : ∀ k l, (p : ℤ) ∣ y k l := by
      intro k l
      apply prime_dvd_of_dvd_cube hp
      have e : y k l ^ 3 = y i j ^ 3 - (y i j ^ 3 - y k l ^ 3) := by ring
      rw [e, hdiff]
      exact dvd_sub (dvd_pow hpy (by norm_num))
        (dvd_mul_of_dvd_right (dvd_sub (offd i j) (offd k l)) _)
    have h3 : (p : ℤ) ^ 3 ∣ y 0 1 ^ 3 - y 0 0 ^ 3 :=
      dvd_sub (pow_dvd_pow_of_dvd (hall 0 1) 3) (pow_dvd_pow_of_dvd (hall 0 0) 3)
    rw [hdiff] at h3
    have hcop : IsCoprime ((p : ℤ) ^ 3) ((W : ℤ) ^ 3) := by
      apply IsCoprime.pow
      exact (Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpW))
    have h3' := hcop.dvd_of_dvd_mul_left h3
    simp only [rowOff, colOff, Matrix.cons_val_zero, Matrix.cons_val_one] at h3'
    have e : (0 : ℤ) + ((1 + p) ^ 3 - 1) - (0 + 0) = p * (3 + 3 * p + p ^ 2) := by ring
    rw [e, pow_succ, show (p : ℤ) ^ 2 * p = p * p ^ 2 by ring] at h3'
    have h2 := (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp h3'
    have h1 : (p : ℤ) ∣ 3 := by
      have : (p : ℤ) ∣ 3 + 3 * p + p ^ 2 := (dvd_pow_self _ (by norm_num)).trans h2
      have e2 : (3 : ℤ) = (3 + 3 * p + p ^ 2) - p * (3 + p) := by ring
      rw [e2]; exact dvd_sub this (dvd_mul_right _ _)
    have : p ∣ 3 := by exact_mod_cast h1
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this
    omega
  -- the modulus N = p I³ and its primes
  set N : ℤ := (p : ℤ) * (I : ℤ) ^ 3 with hN
  have hNprimes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ N → (q % 3 = 2 ∨ q = 3) ∧ ∀ i j, ¬ (q : ℤ) ∣ y i j := by
    intro q hq hqN
    have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hqz.dvd_or_dvd hqN with h | h
    · have : q ∣ p := by exact_mod_cast h
      have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp this
      subst hqp
      exact ⟨Or.inl hp3, unitp⟩
    · have hqI : q ∣ I := by exact_mod_cast hqz.dvd_of_dvd_pow h
      refine ⟨?_, unitW q hq (hW ▸ dvd_mul_of_dvd_left hqI J)⟩
      have := hI q hq hqI
      have h3 : q % 3 = 0 ∨ q % 3 = 2 := by omega
      rcases h3 with h0 | h2
      · right
        have : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp this).symm
      · exact Or.inl h2
  have h3iff : (3 : ℤ) ∣ N ↔ 3 ∣ W := by
    constructor
    · intro h
      rcases (Int.prime_three).dvd_or_dvd h with h | h
      · have : 3 ∣ p := by exact_mod_cast h
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this; omega
      · have : 3 ∣ I := by exact_mod_cast Int.prime_three.dvd_of_dvd_pow h
        rw [hW]; exact dvd_mul_of_dvd_left this J
    · intro h
      have h3J : ¬ 3 ∣ J := fun h' => by have := hJ 3 Nat.prime_three h'; omega
      have hI3 : 3 ∣ I := by
        rw [hW] at h
        exact (Nat.Prime.dvd_mul Nat.prime_three).mp h |>.resolve_right h3J
      exact dvd_mul_of_dvd_right (dvd_pow (by exact_mod_cast hI3) (by norm_num)) _
  -- gaps are multiples of N
  have hNgap : ∀ g : ℤ, (p : ℤ) ∣ g → N ∣ (W : ℤ) ^ 3 * g := by
    intro g hg
    obtain ⟨k, rfl⟩ := hg
    refine ⟨(J : ℤ) ^ 3 * k, ?_⟩
    rw [hN, hW]; push_cast; ring
  -- monotonicity of the roots
  have mono : ∀ u v : ℤ, 0 < u → 0 < v → 0 < v ^ 3 - u ^ 3 → u < v := by
    intro u v hu hv h
    by_contra hc; push Not at hc
    have := pow_le_pow_left₀ hv.le hc 3
    linarith
  have hWpos : (0 : ℤ) < (W : ℤ) ^ 3 := by positivity
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have gapPos : ∀ g : ℤ, 0 < g → ∀ i j k l, y i j ^ 3 - y k l ^ 3 = (W : ℤ) ^ 3 * g →
      y k l < y i j := fun g hg i j k l e =>
    mono _ _ (hpos k l) (hpos i j) (by rw [e]; positivity)
  -- the four adjacent gaps
  have g1 : ∀ i : Fin 3, y i 1 ^ 3 - y i 0 ^ 3 = (W : ℤ) ^ 3 * ((1 + p) ^ 3 - 1) := fun i => by
    rw [hcube i 1, hcube i 0]; simp [colOff]; ring
  have g2 : ∀ i : Fin 3, y i 2 ^ 3 - y i 1 ^ 3 = (W : ℤ) ^ 3 * ((1 + 3 * p) ^ 3 - (1 + p) ^ 3) :=
    fun i => by rw [hcube i 2, hcube i 1]; simp [colOff]; ring
  have v1 : ∀ j : Fin 3, y 1 j ^ 3 - y 0 j ^ 3 = (W : ℤ) ^ 3 * ((1 + 4 * p) ^ 3 - 1) := fun j => by
    rw [hcube 1 j, hcube 0 j]; simp [rowOff]; ring
  have v2 : ∀ j : Fin 3, y 2 j ^ 3 - y 1 j ^ 3 = (W : ℤ) ^ 3 * ((1 + 7 * p) ^ 3 - (1 + 4 * p) ^ 3) :=
    fun j => by rw [hcube 2 j, hcube 1 j]; simp [rowOff]; ring
  have eg1 : ((1 : ℤ) + p) ^ 3 - 1 = p * (3 + 3 * p + p ^ 2) := by ring
  have eg2 : ((1 : ℤ) + 3 * p) ^ 3 - (1 + p) ^ 3 = p * (6 + 24 * p + 26 * p ^ 2) := by ring
  have ev1 : ((1 : ℤ) + 4 * p) ^ 3 - 1 = p * (12 + 48 * p + 64 * p ^ 2) := by ring
  have ev2 : ((1 : ℤ) + 7 * p) ^ 3 - (1 + 4 * p) ^ 3 = p * (9 + 99 * p + 279 * p ^ 2) := by ring
  have pg1 : (p : ℤ) ∣ (1 + p) ^ 3 - 1 := ⟨_, eg1⟩
  have pg2 : (p : ℤ) ∣ (1 + 3 * p) ^ 3 - (1 + p) ^ 3 := ⟨_, eg2⟩
  have pv1 : (p : ℤ) ∣ (1 + 4 * p) ^ 3 - 1 := ⟨_, ev1⟩
  have pv2 : (p : ℤ) ∣ (1 + 7 * p) ^ 3 - (1 + 4 * p) ^ 3 := ⟨_, ev2⟩
  have lt_h1 : ∀ i, y i 0 < y i 1 := fun i =>
    gapPos _ (by rw [eg1]; positivity) i 1 i 0 (g1 i)
  have lt_h2 : ∀ i, y i 1 < y i 2 := fun i =>
    gapPos _ (by rw [eg2]; positivity) i 2 i 1 (g2 i)
  have lt_v1 : ∀ j, y 0 j < y 1 j := fun j =>
    gapPos _ (by rw [ev1]; positivity) 1 j 0 j (v1 j)
  have lt_v2 : ∀ j, y 1 j < y 2 j := fun j =>
    gapPos _ (by rw [ev2]; positivity) 2 j 1 j (v2 j)
  -- κ and the rectangle bounds
  set K : ℤ := if 3 ∣ W then 3 else 1 with hK
  have hκ : (K = 3 ∧ (3 : ℤ) ∣ N) ∨ (K = 1 ∧ ¬ (3 : ℤ) ∣ N) := by
    by_cases h : 3 ∣ W
    · left; exact ⟨by simp [hK, h], h3iff.mpr h⟩
    · right; exact ⟨by simp [hK, h], fun h' => h (h3iff.mp h')⟩
  have hK2 : (if 3 ∣ W then (9 : ℤ) else 1) = K ^ 2 := by
    by_cases h : 3 ∣ W <;> simp [hK, h]
  have cube_rel : ∀ i j k l, y i j ^ 3 + y k l ^ 3 = y i l ^ 3 + y k j ^ 3 := by
    intro i j k l; rw [hcube i j, hcube k l, hcube i l, hcube k j]; ring
  have rb : ∀ i j k l : Fin 3, y i j < y i l → y i j < y k j →
      N ∣ y i l ^ 3 - y i j ^ 3 → N ∣ y k j ^ 3 - y i j ^ 3 →
      N ^ 2 ≤ K ^ 2 * (y i l + y k j - y i j - y k l) := by
    intro i j k l hl hk hH hV
    exact rect_bound (hpos i j) hl hk (cube_rel i j k l) hH hV
      (fun q hq hqN => ⟨(hNprimes q hq hqN).1, (hNprimes q hq hqN).2 i j⟩) hκ
  have r00 := rb 0 0 1 1 (lt_h1 0) (lt_v1 0)
    (by rw [g1]; exact hNgap _ pg1) (by rw [v1]; exact hNgap _ pv1)
  have r01 := rb 0 1 1 2 (lt_h2 0) (lt_v1 1)
    (by rw [g2]; exact hNgap _ pg2) (by rw [v1]; exact hNgap _ pv1)
  have r10 := rb 1 0 2 1 (lt_h1 1) (lt_v2 0)
    (by rw [g1]; exact hNgap _ pg1) (by rw [v2]; exact hNgap _ pv2)
  have r11 := rb 1 1 2 2 (lt_h2 1) (lt_v2 1)
    (by rw [g2]; exact hNgap _ pg2) (by rw [v2]; exact hNgap _ pv2)
  -- the outer rectangle
  have hM : 4 * N ^ 2 ≤ K ^ 2 * (y 0 2 - y 0 0) := by
    have h22 : y 2 0 < y 2 2 := (lt_h1 2).trans (lt_h2 2)
    nlinarith [r00, r01, r10, r11, sq_nonneg K]
  have hspan : y 0 2 - y 0 0 < (W : ℤ) * (1 + 3 * p) := by
    have h02 : y 0 0 < y 0 2 := (lt_h1 0).trans (lt_h2 0)
    have hcube02 : y 0 2 ^ 3 - y 0 0 ^ 3 = (W : ℤ) ^ 3 * ((1 + 3 * p) ^ 3 - 1) := by
      linear_combination g1 0 + g2 0
    have hlt : (y 0 2 - y 0 0) ^ 3 < ((W : ℤ) * (1 + 3 * p)) ^ 3 := by
      have hpos3 : 0 < 3 * y 0 0 * y 0 2 * (y 0 2 - y 0 0) := by
        have := hpos 0 0; have := hpos 0 2; have := sub_pos.mpr h02; positivity
      have e : (y 0 2 - y 0 0) ^ 3 = y 0 2 ^ 3 - y 0 0 ^ 3 - 3 * y 0 0 * y 0 2 * (y 0 2 - y 0 0) := by
        ring
      rw [e, hcube02]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hlt
  -- assemble
  have hK0 : 0 < K := by rw [hK]; split_ifs <;> norm_num
  have hfin : 4 * N ^ 2 < K ^ 2 * ((W : ℤ) * (1 + 3 * p)) :=
    lt_of_le_of_lt hM (mul_lt_mul_of_pos_left hspan (by positivity))
  rw [hK2]
  have hIz : (0 : ℤ) < I := by exact_mod_cast hI0
  have e1 : 4 * N ^ 2 = (I : ℤ) * (4 * (p : ℤ) ^ 2 * (I : ℤ) ^ 5) := by rw [hN]; ring
  have e2 : K ^ 2 * ((W : ℤ) * (1 + 3 * p)) = (I : ℤ) * (K ^ 2 * (J : ℤ) * (1 + 3 * p)) := by
    rw [hW]; push_cast; ring
  rw [e1, e2] at hfin
  exact lt_of_mul_lt_mul_left hfin hIz.le

/-! ## Rational grids -/

/-- `n` clears all nine denominators. -/
def CommonDen (x : Fin 3 → Fin 3 → ℚ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ i j, ∃ z : ℤ, (n : ℚ) * x i j = z

lemma exists_commonDen (x : Fin 3 → Fin 3 → ℚ) : ∃ n, CommonDen x n := by
  refine ⟨∏ i, ∏ j, (x i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
    (x i j).den_pos, fun i j => ?_⟩
  have hd : (x i j).den ∣ ∏ i, ∏ j, (x i j).den :=
    (Finset.dvd_prod_of_mem (fun j => (x i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (x i j).den) (Finset.mem_univ i))
  obtain ⟨k, hk⟩ := hd
  refine ⟨k * (x i j).num, ?_⟩
  rw [hk]; push_cast
  rw [mul_comm ((x i j).den : ℚ) k, mul_assoc, mul_comm ((x i j).den : ℚ), Rat.mul_den_eq_num]

open Classical in
/-- The least common denominator of the nine roots. -/
noncomputable def lcd (x : Fin 3 → Fin 3 → ℚ) : ℕ := Nat.find (exists_commonDen x)

/-- A positive rational grid with the four prescribed adjacent gaps, translated arbitrarily. -/
def GapGrid (p : ℕ) (x : Fin 3 → Fin 3 → ℚ) : Prop :=
  (∀ i j, 0 < x i j) ∧ ∀ i j, x i j ^ 3 = x 0 0 ^ 3 + ((rowOff p i + colOff p j : ℤ) : ℚ)

/-- The primitive numerator array of a rational grid. -/
theorem numerators {p : ℕ} {x : Fin 3 → Fin 3 → ℚ} (hx : GapGrid p x) :
    ∃ y : Fin 3 → Fin 3 → ℤ, 0 < lcd x ∧ (∀ i j, 0 < y i j) ∧
      (∀ i j, y i j ^ 3 = y 0 0 ^ 3 + (lcd x : ℤ) ^ 3 * (rowOff p i + colOff p j)) ∧
      (∀ q : ℕ, q.Prime → q ∣ lcd x → ∃ i j, ¬ (q : ℤ) ∣ y i j) := by
  classical
  have spec := Nat.find_spec (exists_commonDen x)
  have hW : lcd x = Nat.find (exists_commonDen x) := by unfold lcd; congr
  rw [← hW] at spec
  choose y hy using spec.2
  refine ⟨y, spec.1, fun i j => ?_, fun i j => ?_, fun q hq hqW => ?_⟩
  · have : (0 : ℚ) < y i j := by rw [← hy]; exact mul_pos (by exact_mod_cast spec.1) (hx.1 i j)
    exact_mod_cast this
  · have h := hx.2 i j
    have : ((y i j ^ 3 : ℤ) : ℚ) =
        ((y 0 0 ^ 3 + (lcd x : ℤ) ^ 3 * (rowOff p i + colOff p j) : ℤ) : ℚ) := by
      push_cast
      rw [← hy, ← hy, mul_pow, mul_pow, h]
      push_cast; ring
    exact_mod_cast this
  · by_contra hall
    push Not at hall
    have hq1 := hq.one_lt
    have hlt : lcd x / q < lcd x := Nat.div_lt_self spec.1 hq1
    have hcd : CommonDen x (lcd x / q) := by
      refine ⟨Nat.div_pos (Nat.le_of_dvd spec.1 hqW) hq.pos, fun i j => ?_⟩
      obtain ⟨z, hz⟩ := hall i j
      refine ⟨z, ?_⟩
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
      rw [Nat.cast_div hqW hq0, div_mul_eq_mul_div, hy, hz]
      push_cast; field_simp
    have := Nat.find_min (exists_commonDen x) (hW ▸ hlt)
    exact this hcd

/-- **Quantitative bound.** Split the least common denominator as `W = I J`, with `J` built
from primes `≡ 1 (mod 3)` and `I` from the others. Then `4 p² I^5 < κ² J (1 + 3p)`. -/
theorem rational_bound {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) (hp5 : 5 ≤ p)
    {x : Fin 3 → Fin 3 → ℚ} (hx : GapGrid p x) {I J : ℕ} (hIJ : lcd x = I * J)
    (hJ : ∀ q, q.Prime → q ∣ J → q % 3 = 1) (hI : ∀ q, q.Prime → q ∣ I → q % 3 ≠ 1) :
    4 * (p : ℤ) ^ 2 * (I : ℤ) ^ 5 < (if 3 ∣ lcd x then 9 else 1) * (J : ℤ) * (1 + 3 * p) := by
  obtain ⟨y, hW0, hpos, hcube, hprim⟩ := numerators hx
  exact core_bound hp hp3 hp5 hIJ hW0 hJ hI y hpos hcube hprim

/-- **No rational translation without a split prime.** The least common denominator of any
positive rational grid with the §4 gaps has a prime factor `≡ 1 (mod 3)`. -/
theorem rational_split_prime {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) (hp5 : 5 ≤ p)
    {x : Fin 3 → Fin 3 → ℚ} (hx : GapGrid p x) :
    ∃ q, q.Prime ∧ q ∣ lcd x ∧ q % 3 = 1 := by
  by_contra hno
  push Not at hno
  obtain ⟨y, hW0, -, -, -⟩ := numerators hx
  have h := rational_bound hp hp3 hp5 hx (I := lcd x) (J := 1) (by ring)
    (fun q hq hq1 => absurd (Nat.le_of_dvd one_pos hq1) (by have := hq.two_le; omega))
    (fun q hq hqW => hno q hq hqW)
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hW1 : (1 : ℤ) ≤ (lcd x : ℤ) := by exact_mod_cast hW0
  have hW5 : (1 : ℤ) ≤ (lcd x : ℤ) ^ 5 := one_le_pow₀ hW1
  have hpp : (5 : ℤ) * p ≤ (p : ℤ) ^ 2 := by nlinarith
  push_cast at h
  split_ifs at h with h3
  · have hW3 : (3 : ℤ) ≤ (lcd x : ℤ) := by exact_mod_cast Nat.le_of_dvd hW0 h3
    have h243 : (243 : ℤ) ≤ (lcd x : ℤ) ^ 5 := by
      calc (243 : ℤ) = 3 ^ 5 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hW3 5
    have := mul_le_mul_of_nonneg_left h243 (show (0 : ℤ) ≤ 4 * (p : ℤ) ^ 2 by positivity)
    nlinarith
  · have := mul_le_mul_of_nonneg_left hW5 (show (0 : ℤ) ≤ 4 * (p : ℤ) ^ 2 by positivity)
    nlinarith

end OMA.SemiMagicCubes.RationalGapDenominator

#print axioms OMA.SemiMagicCubes.RationalGapDenominator.root_congr
#print axioms OMA.SemiMagicCubes.RationalGapDenominator.rect_bound
#print axioms OMA.SemiMagicCubes.RationalGapDenominator.core_bound
#print axioms OMA.SemiMagicCubes.RationalGapDenominator.numerators
#print axioms OMA.SemiMagicCubes.RationalGapDenominator.rational_bound
#print axioms OMA.SemiMagicCubes.RationalGapDenominator.rational_split_prime
