import ExclusiveDiagonalTorsion

/-! # The exact `y − 28` Kummer image on `E : y² = x³ + 784`

`T = (0, 28)` is a rational 3-torsion point, and `y − 28` has divisor `3(T) − 3(O)`. So
`P ↦ y(P) − 28 ∈ ℚ*/ℚ*³` is the Kummer map of the 3-isogeny `φ̂ : E' → E` with kernel `E'[φ̂]`
dual to `⟨T⟩`. This file proves, with no hypothesis:

* `kummer_image`: for every rational point with `y ≠ 28`, `y − 28 = 7^i U³` with `i < 3`. Away
  from 7 the two factors of `(y − 28)(y + 28) = x³` differ by `56 = 2³·7`, so every valuation
  `v_p(y − 28)` with `p ≠ 7` is a multiple of 3 (`delta_val`).
* `kappa : E.Point →+ ZMod 3`, the exponent of 7 in that class (with `κ(T) = 2`, the class of
  `1/(y + 28) = 1/56`), is a group homomorphism (`kap_add`). The proof uses the cube identity
  `(y₁ − c)(y₂ − c)(y₃ − c) = (ν − c)³` for three collinear points and `c = ±28` (`cube_id`).
* `kummer_exact`: `y − 28 = 7^{κ(P)} U³`. So the image of the Kummer map is exactly
  `{1, 7, 49}`, attained by `0`, `G` and `T` (`kap_G`, `kap_T`).

Applications to the class `(7,1,8)`:

* `kummer_global`: `m • Q = n • G + t • T` forces `m ≡ n + 2t (mod 3)`. This replaces the
  cubic-character argument at 13, so `not_781_of_finiteIndex'` drops `ReductionHom 13`.
* `not_781_of_weak`: the class is excluded from `Weak2`, `Weak3` (the 2- and 3-Selmer
  statements `E(ℚ) = ℤG + 2E(ℚ)` and `E(ℚ) = ℤG + ℕT + 3E(ℚ)`) and `ReductionHom` at 11, 17, 23,
  71. Neither premise involves heights. `weak_of_finiteIndex` shows both follow from the earlier
  premises. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalKummer

open WeierstrassCurve ExclusiveDiagonalMW ExclusiveDiagonalTorsion

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/- ## Valuations away from 7 -/

lemma v56 {p : ℕ} [hp : Fact p.Prime] (hp7 : p ≠ 7) : (3 : ℤ) ∣ padicValRat p 56 := by
  have h := padicValRat.of_nat (p := p) (n := 56)
  have h' : padicValRat p 56 = (padicValNat p 56 : ℤ) := by exact_mod_cast h
  rw [h']
  by_cases hp2 : p = 2
  · subst hp2
    rw [show (56 : ℕ) = 2 ^ 3 * 7 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
    norm_num
  · have nd : ¬ p ∣ 56 := by
      intro hd
      rw [show (56 : ℕ) = 2 ^ 3 * 7 by norm_num] at hd
      rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
          (hp.out.dvd_of_dvd_pow h1))
      · exact hp7 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp h1)
    rw [padicValNat.eq_zero_of_not_dvd nd]
    norm_num

/-- **Valuations of `y − 28`.** At every prime `p ≠ 7`, `3 ∣ v_p(y − 28)`. -/
theorem delta_val {x y : ℚ} (heq : y ^ 2 = x ^ 3 + 784) (hx : x ≠ 0) {p : ℕ}
    [hp : Fact p.Prime] (hp7 : p ≠ 7) : (3 : ℤ) ∣ padicValRat p (y - 28) := by
  have hAB : (y - 28) * (y + 28) = x ^ 3 := by linear_combination heq
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hA : y - 28 ≠ 0 := fun h => hx3 (by rw [← hAB, h, zero_mul])
  have hB : y + 28 ≠ 0 := fun h => hx3 (by rw [← hAB, h, mul_zero])
  have hBA : (y + 28) + -(y - 28) = 56 := by ring
  have hBA0 : (y + 28) + -(y - 28) ≠ 0 := by rw [hBA]; norm_num
  have e1 : padicValRat p (y - 28) + padicValRat p (y + 28) = 3 * padicValRat p x := by
    rw [← padicValRat.mul hA hB, hAB, padicValRat.pow]; push_cast; ring
  have e3 : padicValRat p (y - 28) ≠ padicValRat p (y + 28) →
      padicValRat p 56 = min (padicValRat p (y + 28)) (padicValRat p (y - 28)) := fun hne => by
    rw [← hBA, padicValRat.add_eq_min hBA0 hB (neg_ne_zero.mpr hA)
      (by rw [padicValRat.neg]; exact hne.symm), padicValRat.neg]
  have h56 := v56 (p := p) hp7
  have m1 := min_le_left (padicValRat p (y + 28)) (padicValRat p (y - 28))
  have m2 := min_le_right (padicValRat p (y + 28)) (padicValRat p (y - 28))
  have m3 := min_choice (padicValRat p (y + 28)) (padicValRat p (y - 28))
  generalize min (padicValRat p (y + 28)) (padicValRat p (y - 28)) = m at e3 m1 m2 m3
  omega

/-- A positive integer whose valuations away from 7 are multiples of 3 is `7^i m³`. -/
lemma nat_cube7 {n : ℕ} (hn : n ≠ 0) (h : ∀ p : ℕ, p.Prime → p ≠ 7 → 3 ∣ n.factorization p) :
    ∃ i m : ℕ, i < 3 ∧ n = 7 ^ i * m ^ 3 := by
  have h7 : Nat.Prime 7 := by norm_num
  set g : ℕ →₀ ℕ := Finsupp.mapRange (fun e => e / 3) (Nat.zero_div 3) n.factorization with hg
  have hgp : ∀ p ∈ g.support, p.Prime := by
    intro p hp
    rw [Finsupp.mem_support_iff, hg, Finsupp.mapRange_apply] at hp
    have : n.factorization p ≠ 0 := fun h0 => hp (by simp [h0])
    exact Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr this)
  set m := g.prod (· ^ ·) with hmdef
  have hm : m.factorization = g := Nat.prod_pow_factorization_eq_self hgp
  have hm0 : m ≠ 0 := Finsupp.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (hgp p hp).ne_zero
  refine ⟨n.factorization 7 % 3, m, Nat.mod_lt _ (by norm_num), ?_⟩
  apply Nat.eq_of_factorization_eq hn (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero 3 hm0))
  intro p
  rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero 3 hm0),
    Nat.factorization_pow, Nat.factorization_pow, hm]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hg, Finsupp.mapRange_apply,
    h7.factorization, Finsupp.single_apply]
  by_cases hp7 : p = 7
  · subst hp7; rw [if_pos rfl]; omega
  · rw [if_neg (Ne.symm hp7), mul_zero, zero_add]
    by_cases hpp : p.Prime
    · have := h p hpp hp7; omega
    · rw [Nat.factorization_eq_zero_of_not_prime n hpp]

/-- A nonzero rational whose valuations away from 7 are multiples of 3 is `7^i U³`. -/
theorem rat_cube7 {q : ℚ} (hq : q ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ≠ 7 → (3 : ℤ) ∣ padicValRat p q) :
    ∃ (i : ℕ) (U : ℚ), i < 3 ∧ q = 7 ^ i * U ^ 3 := by
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hcop := q.reduced
  have key : ∀ p : ℕ, p.Prime → p ≠ 7 →
      3 ∣ q.num.natAbs.factorization p ∧ 3 ∣ q.den.factorization p := by
    intro p hp hp7
    have := Fact.mk hp
    have hv := h p hp hp7
    rw [padicValRat_def, padicValInt] at hv
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hd : p ∣ q.den
    · have hnd : ¬ p ∣ q.num.natAbs := fun hn =>
        hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hn hd)
      rw [padicValNat.eq_zero_of_not_dvd hnd] at hv ⊢
      refine ⟨dvd_zero 3, ?_⟩
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hd] at hv ⊢
      refine ⟨?_, dvd_zero 3⟩
      omega
  obtain ⟨i₁, m₁, hi₁, e₁⟩ := nat_cube7 (Int.natAbs_ne_zero.mpr hnum) fun p hp hp7 =>
    (key p hp hp7).1
  obtain ⟨i₂, m₂, hi₂, e₂⟩ := nat_cube7 q.den_nz fun p hp hp7 => (key p hp hp7).2
  have hm₂ : (m₂ : ℚ) ≠ 0 := by
    intro h0
    have : m₂ = 0 := by exact_mod_cast h0
    exact q.den_nz (by rw [e₂, this]; ring)
  obtain ⟨σ, hσ, hsign⟩ : ∃ σ : ℚ, σ ^ 3 = σ ∧ (q.num : ℚ) = σ * q.num.natAbs := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases le_or_gt 0 (q.num : ℚ) with h0 | h0
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg h0, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_neg h0]; ring⟩
  refine ⟨(i₁ + 2 * i₂) % 3, σ * m₁ * 7 ^ ((i₁ + 2 * i₂) / 3) / (m₂ * 7 ^ i₂),
    Nat.mod_lt _ (by norm_num), ?_⟩
  have hpow : (7 : ℚ) ^ i₁ * (7 ^ i₂) ^ 3 =
      7 ^ ((i₁ + 2 * i₂) % 3) * (7 ^ ((i₁ + 2 * i₂) / 3)) ^ 3 * 7 ^ i₂ := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  rw [← Rat.num_div_den q, hsign]
  have e₁' : (q.num.natAbs : ℚ) = 7 ^ i₁ * (m₁ : ℚ) ^ 3 := by exact_mod_cast e₁
  have e₂' : (q.den : ℚ) = 7 ^ i₂ * (m₂ : ℚ) ^ 3 := by exact_mod_cast e₂
  rw [e₁', e₂']
  rw [show (7 : ℚ) ^ ((i₁ + 2 * i₂) % 3) *
      (σ * (m₁ : ℚ) * 7 ^ ((i₁ + 2 * i₂) / 3) / ((m₂ : ℚ) * 7 ^ i₂)) ^ 3 =
      σ ^ 3 * (m₁ : ℚ) ^ 3 * (7 ^ ((i₁ + 2 * i₂) % 3) * (7 ^ ((i₁ + 2 * i₂) / 3)) ^ 3 * 7 ^ i₂) /
        ((7 ^ i₂) ^ 4 * (m₂ : ℚ) ^ 3) by field_simp]
  rw [← hpow, hσ]
  field_simp

/-- **The Kummer image.** For every rational point with `y ≠ 28`, `y − 28 = 7^i U³`, `i < 3`. -/
theorem kummer_image {x y : ℚ} (heq : y ^ 2 = x ^ 3 + 784) (hy : y ≠ 28) :
    ∃ (i : ℕ) (U : ℚ), i < 3 ∧ y - 28 = 7 ^ i * U ^ 3 := by
  by_cases hx : x = 0
  · have hy' : y = -28 := by
      subst hx
      have h0 : (y - 28) * (y + 28) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd (by linarith) hy
      · linarith
    exact ⟨1, -2, by norm_num, by rw [hy']; norm_num⟩
  · exact rat_cube7 (sub_ne_zero.mpr hy) fun p hp hp7 => by
      have := Fact.mk hp; exact delta_val heq hx hp7

/- ## The Kummer homomorphism -/

lemma v7_56 : padicValRat 7 56 = 1 := by
  have h := padicValRat.of_nat (p := 7) (n := 56)
  have e : padicValNat 7 56 = 1 := by
    rw [show (56 : ℕ) = 7 * 8 from rfl, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]
  rw [e] at h; exact_mod_cast h

lemma v7_7 : padicValRat 7 7 = 1 := by
  have h := padicValRat.of_nat (p := 7) (n := 7)
  rw [padicValNat.self (by norm_num)] at h; exact_mod_cast h

/-- The exponent of 7 in the class of `y − 28`; `y = 28` (the point `T`) gets the class `2` of
`1/(y + 28) = 1/56`. -/
def kapY (y : ℚ) : ZMod 3 := if y = 28 then 2 else ((padicValRat 7 (y - 28) : ℤ) : ZMod 3)

/-- The Kummer map, as the exponent of 7 modulo 3. -/
def kap : E.Point → ZMod 3
  | .zero => 0
  | .some _ y _ => kapY y

@[simp] lemma kap_zero : kap 0 = 0 := rfl
@[simp] lemma kap_some {x y : ℚ} (h : E.Nonsingular x y) : kap (.some x y h) = kapY y := rfl

lemma val3 {a b c d : ℚ} (h : a * b * c = d ^ 3) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((padicValRat 7 a : ℤ) : ZMod 3) + ((padicValRat 7 b : ℤ) : ZMod 3) +
      ((padicValRat 7 c : ℤ) : ZMod 3) = 0 := by
  have e : padicValRat 7 a + padicValRat 7 b + padicValRat 7 c = 3 * padicValRat 7 d := by
    rw [← padicValRat.mul ha hb, ← padicValRat.mul (mul_ne_zero ha hb) hc, h,
      padicValRat.pow]
    push_cast; ring
  have e2 := congrArg (fun z : ℤ => (z : ZMod 3)) e
  push_cast at e2
  rw [e2, show (3 : ZMod 3) = 0 from rfl, zero_mul]

/-- Away from `-T`, the class is also minus the exponent of 7 in `y + 28`. -/
lemma kapY_alt {x y : ℚ} (heq : y ^ 2 = x ^ 3 + 784) (hne : y ≠ -28) :
    kapY y = -((padicValRat 7 (y + 28) : ℤ) : ZMod 3) := by
  unfold kapY
  split_ifs with h28
  · subst h28
    rw [show (28 : ℚ) + 28 = 56 by norm_num, v7_56]
    rfl
  · have hx : x ≠ 0 := by
      rintro rfl
      have h0 : (y - 28) * (y + 28) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp h0 with h | h
      · exact h28 (by linarith)
      · exact hne (by linarith)
    have hA : y - 28 ≠ 0 := sub_ne_zero.mpr h28
    have hB : y + 28 ≠ 0 := fun h => hne (by linarith)
    have e1 : padicValRat 7 (y - 28) + padicValRat 7 (y + 28) = 3 * padicValRat 7 x := by
      rw [← padicValRat.mul hA hB, show (y - 28) * (y + 28) = x ^ 3 by linear_combination heq,
        padicValRat.pow]
      push_cast; ring
    have e2 := congrArg (fun z : ℤ => (z : ZMod 3)) e1
    push_cast at e2
    rw [show (3 : ZMod 3) = 0 from rfl, zero_mul] at e2
    linear_combination e2

lemma kapY_neg {x y : ℚ} (heq : y ^ 2 = x ^ 3 + 784) : kapY (-y) = -kapY y := by
  by_cases h1 : y = 28
  · subst h1
    unfold kapY
    rw [if_neg (by norm_num), if_pos rfl, show (-28 : ℚ) - 28 = -56 by norm_num, padicValRat.neg,
      v7_56]
    rfl
  by_cases h2 : y = -28
  · subst h2
    unfold kapY
    rw [if_pos (by norm_num), if_neg (by norm_num), show (-28 : ℚ) - 28 = -56 by norm_num,
      padicValRat.neg, v7_56]
    rfl
  rw [kapY_alt heq h2]
  unfold kapY
  rw [if_neg (fun h => h2 (by linarith)), show -y - 28 = -(y + 28) by ring, padicValRat.neg, neg_neg]

/-- **The cube identity.** For the line `y = l (X − x₁) + y₁` through two points of `E`, with
third abscissa `x₃ = l² − x₁ − x₂`, the product of `y − c` over the three points is a cube. -/
theorem cube_id {x1 y1 x2 l c : ℚ} (hc : c ^ 2 = 784)
    (hA : 2 * l * (y1 - l * x1) + (x1 * x2 + x1 * (l ^ 2 - x1 - x2) + x2 * (l ^ 2 - x1 - x2)) = 0)
    (hB : (y1 - l * x1) ^ 2 - 784 - x1 * x2 * (l ^ 2 - x1 - x2) = 0) :
    (y1 - c) * (l * (x2 - x1) + y1 - c) * (l * ((l ^ 2 - x1 - x2) - x1) + y1 - c) =
      (y1 - l * x1 - c) ^ 3 := by
  linear_combination (-l ^ 3) * hB - l ^ 2 * (c - (y1 - l * x1)) * hA + l ^ 3 * hc

/-- **Three collinear points have total class `0`.** -/
theorem line_kap {x1 y1 x2 y2 l : ℚ} (h1 : y1 ^ 2 = x1 ^ 3 + 784) (h2 : y2 ^ 2 = x2 ^ 3 + 784)
    (hl : y2 = l * (x2 - x1) + y1)
    (hA : 2 * l * (y1 - l * x1) + (x1 * x2 + x1 * (l ^ 2 - x1 - x2) + x2 * (l ^ 2 - x1 - x2)) = 0)
    (hB : (y1 - l * x1) ^ 2 - 784 - x1 * x2 * (l ^ 2 - x1 - x2) = 0) :
    kapY y1 + kapY y2 + kapY (l * ((l ^ 2 - x1 - x2) - x1) + y1) = 0 := by
  have h3 : (l * ((l ^ 2 - x1 - x2) - x1) + y1) ^ 2 = (l ^ 2 - x1 - x2) ^ 3 + 784 := by
    linear_combination (l ^ 2 - x1 - x2) * hA + hB
  -- a point of the line with `y = ±28` has `x = 0`, hence `y = y₁ − l x₁`
  have onl : ∀ x y : ℚ, y ^ 2 = x ^ 3 + 784 → y = l * (x - x1) + y1 → (y = 28 ∨ y = -28) →
      y = y1 - l * x1 := by
    intro x y hxy hline h
    have hx3 : x ^ 3 = 0 := by rcases h with rfl | rfl <;> linear_combination -hxy
    have hx0 : x = 0 := pow_eq_zero_iff (by norm_num) |>.mp hx3
    rw [hline, hx0]; ring
  have l1 := onl x1 y1 h1 (by ring)
  have l2 := onl x2 y2 h2 hl
  have l3 := onl _ _ h3 rfl
  set Y := l * ((l ^ 2 - x1 - x2) - x1) + y1 with hY
  by_cases H : y1 = 28 ∨ y2 = 28 ∨ Y = 28
  · have hν : y1 - l * x1 = 28 := by
      rcases H with h | h | h
      · rw [← l1 (Or.inl h), h]
      · rw [← l2 (Or.inl h), h]
      · rw [← l3 (Or.inl h), h]
    have n1 : y1 ≠ -28 := fun h => by have := l1 (Or.inr h); linarith
    have n2 : y2 ≠ -28 := fun h => by have := l2 (Or.inr h); linarith
    have n3 : Y ≠ -28 := fun h => by have := l3 (Or.inr h); linarith
    have cube := cube_id (c := -28) (by norm_num) hA hB
    rw [← hl, ← hY] at cube
    have cube' : (y1 + 28) * (y2 + 28) * (Y + 28) = (y1 - l * x1 + 28) ^ 3 := by
      linear_combination cube
    have s := val3 cube' (fun h => n1 (by linarith)) (fun h => n2 (by linarith))
      (fun h => n3 (by linarith))
    rw [kapY_alt h1 n1, kapY_alt h2 n2, kapY_alt h3 n3]
    linear_combination -s
  · push Not at H
    obtain ⟨n1, n2, n3⟩ := H
    have cube := cube_id (c := 28) (by norm_num) hA hB
    rw [← hl, ← hY] at cube
    have s := val3 cube (sub_ne_zero.mpr n1) (sub_ne_zero.mpr n2) (sub_ne_zero.mpr n3)
    unfold kapY
    rw [if_neg n1, if_neg n2, if_neg n3]
    exact s

/-- **`kap` is additive.** -/
theorem kap_add (P Q : E.Point) : kap (P + Q) = kap P + kap Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show kap (0 + 0) = kap 0 + kap 0
    rw [zero_add, kap_zero, zero_add]
  · show kap (0 + _) = kap 0 + _
    rw [zero_add, kap_zero, zero_add]
  · show kap (_ + 0) = _ + kap 0
    rw [add_zero, kap_zero, add_zero]
  have e1 := eqn h₁
  have e2 := eqn h₂
  by_cases hc : x₁ = x₂ ∧ y₁ = E.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hc.1 hc.2, kap_zero, kap_some, kap_some, hc.2, negY_E,
      kapY_neg e2]
    ring
  rw [Affine.Point.add_some hc, kap_some, kap_some, kap_some]
  have hY : ∀ l : ℚ, E.addY x₁ x₂ y₁ l = -(l * ((l ^ 2 - x₁ - x₂) - x₁) + y₁) := fun l => by
    simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, curve_a₁, curve_a₂,
      curve_a₃]
    ring
  rw [hY]
  generalize hl : E.slope x₁ x₂ y₁ y₂ = l
  -- the line through the two points, and the vanishing of the two linear coefficients
  have key : y₂ = l * (x₂ - x₁) + y₁ ∧
      2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) + x₂ * (l ^ 2 - x₁ - x₂)) = 0 ∧
      (y₁ - l * x₁) ^ 2 - 784 - x₁ * x₂ * (l ^ 2 - x₁ - x₂) = 0 := by
    by_cases hx : x₁ = x₂
    · subst hx
      have hy : y₁ = y₂ := by
        have h0 : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination e1 - e2
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · exact absurd ⟨rfl, by rw [negY_E]; linarith⟩ hc
      subst hy
      have hy0 : y₁ ≠ 0 := fun h => hc ⟨rfl, by rw [negY_E, h, neg_zero]⟩
      have hs : l * (2 * y₁) = 3 * x₁ ^ 2 := by
        rw [← hl, Affine.slope_of_Y_ne rfl (fun h => hc ⟨rfl, h⟩), negY_E]
        simp only [curve_a₁, curve_a₂, curve_a₄, mul_zero, zero_mul, add_zero, sub_zero]
        rw [show y₁ - -y₁ = 2 * y₁ by ring, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hy0)]
      refine ⟨by ring, by linear_combination hs, ?_⟩
      linear_combination e1 - x₁ * hs
    · have hs : l * (x₁ - x₂) = y₁ - y₂ := by
        rw [← hl, Affine.slope_of_X_ne hx]
        field_simp [sub_ne_zero.mpr hx]
      have hline : y₂ = l * (x₂ - x₁) + y₁ := by linear_combination hs
      have i1 : (2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
          x₂ * (l ^ 2 - x₁ - x₂))) * x₁ + ((y₁ - l * x₁) ^ 2 - 784 - x₁ * x₂ * (l ^ 2 - x₁ - x₂))
          = 0 := by linear_combination e1
      have i2 : (2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
          x₂ * (l ^ 2 - x₁ - x₂))) * x₂ + ((y₁ - l * x₁) ^ 2 - 784 - x₁ * x₂ * (l ^ 2 - x₁ - x₂))
          = 0 := by linear_combination e2 - (y₂ + l * (x₂ - x₁) + y₁) * hline
      have hA : 2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
          x₂ * (l ^ 2 - x₁ - x₂)) = 0 := by
        have h0 : (2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
            x₂ * (l ^ 2 - x₁ - x₂))) * (x₁ - x₂) = 0 := by linear_combination i1 - i2
        exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hx)
      exact ⟨hline, hA, by linear_combination i1 - x₁ * hA⟩
  obtain ⟨hline, hA, hB⟩ := key
  have h3 : (l * ((l ^ 2 - x₁ - x₂) - x₁) + y₁) ^ 2 = (l ^ 2 - x₁ - x₂) ^ 3 + 784 := by
    linear_combination (l ^ 2 - x₁ - x₂) * hA + hB
  have s := line_kap e1 e2 hline hA hB
  rw [kapY_neg h3]
  linear_combination -s

/-- The Kummer homomorphism `E(ℚ) → ℤ/3`. -/
def kappa : E.Point →+ ZMod 3 := AddMonoidHom.mk' kap kap_add

lemma kappa_apply (P : E.Point) : kappa P = kap P := rfl

theorem kap_G : kap G = 1 := by
  show kapY 21 = 1
  unfold kapY
  rw [if_neg (by norm_num), show (21 : ℚ) - 28 = -7 by norm_num, padicValRat.neg, v7_7]
  rfl

theorem kap_T : kap T = 2 := by
  show kapY 28 = 2
  unfold kapY
  rw [if_pos rfl]

/-- **The exact Kummer image.** For every rational point with `y ≠ 28`,
`y − 28 = 7^{κ(P)} U³`. With `κ(0) = 0`, `κ(G) = 1`, `κ(T) = 2`, the image of
`P ↦ [y(P) − 28] ∈ ℚ*/ℚ*³` is exactly `{1, 7, 49}`. -/
theorem kummer_exact {x y : ℚ} (h : E.Nonsingular x y) (hy : y ≠ 28) :
    ∃ U : ℚ, y - 28 = 7 ^ (kappa (.some x y h)).val * U ^ 3 := by
  obtain ⟨i, U, hi, hU⟩ := kummer_image (eqn h) hy
  refine ⟨U, ?_⟩
  have hU0 : U ≠ 0 := by
    rintro rfl
    exact hy (by linear_combination hU)
  have hv : kappa (.some x y h) = (i : ZMod 3) := by
    rw [kappa_apply, kap_some]
    unfold kapY
    rw [if_neg hy, hU, padicValRat.mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hU0),
      padicValRat.pow, padicValRat.pow, v7_7]
    push_cast
    rw [show (3 : ZMod 3) = 0 from rfl, zero_mul, add_zero, mul_one]
  rw [hU, hv, ZMod.val_natCast_of_lt hi]

/-- The row point has class `7`: `y − 28 = −7 (P₁/P₂)³`. -/
theorem kap_Q {P0 P1 P2 : ℕ} (hP1 : 0 < P1) (hP2 : 0 < P2)
    (heq : 7 * P0 ^ 3 + P1 ^ 3 = 8 * P2 ^ 3) : kap (Qpt hP2 heq) = 1 := by
  have h2 : (P2 : ℚ) ≠ 0 := by exact_mod_cast hP2.ne'
  have h1 : ((P1 : ℚ) / P2) ≠ 0 := div_ne_zero (by exact_mod_cast hP1.ne') h2
  have hy : yQ P0 P2 - 28 = -7 * ((P1 : ℚ) / P2) ^ 3 := by
    have hq : 7 * (P0 : ℚ) ^ 3 + (P1 : ℚ) ^ 3 = 8 * (P2 : ℚ) ^ 3 := by exact_mod_cast heq
    rw [yQ_eq hP2, div_pow, div_pow]
    field_simp
    linear_combination 7 * hq
  have hne : yQ P0 P2 ≠ 28 := fun h => by
    rw [h, sub_self] at hy
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 h1)) hy.symm
  show kapY (yQ P0 P2) = 1
  unfold kapY
  rw [if_neg hne, hy, padicValRat.mul (by norm_num) (pow_ne_zero 3 h1), padicValRat.pow,
    padicValRat.neg, v7_7]
  push_cast
  rw [show (3 : ZMod 3) = 0 from rfl, zero_mul, add_zero]

/-- **Global Kummer congruence.** If `m • Q = n • G + t • T` for the point of a diagonal triple,
then `m ≡ n + 2t (mod 3)`. No reduction map is used. -/
theorem kummer_global {P0 P1 P2 : ℕ} (hP1 : 0 < P1) (hP2 : 0 < P2)
    (heq : 7 * P0 ^ 3 + P1 ^ 3 = 8 * P2 ^ 3) {m : ℕ} {n : ℤ} {t : ℕ}
    (hQ : m • Qpt hP2 heq = n • G + t • T) : ((m : ℤ) - n - 2 * t) % 3 = 0 := by
  have e := congrArg kappa hQ
  rw [map_nsmul, map_add, map_zsmul, map_nsmul, kappa_apply, kappa_apply, kappa_apply,
    kap_Q hP1 hP2 heq, kap_G, kap_T] at e
  have e' : (((m : ℤ) - n - 2 * t : ℤ) : ZMod 3) = 0 := by
    push_cast
    rw [nsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul] at e
    linear_combination e
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp e'
  push_cast at d
  omega

/- ## Exclusion of `(7,1,8)` -/

lemma row_setup {a b c h P0 P1 P2 : ℕ} (hbc : b < c) (hh : 0 < h)
    (e0 : b - a = h * (7 * P0 ^ 3)) (e1 : c - b = h * (1 * P1 ^ 3))
    (e2 : c - a = h * (8 * P2 ^ 3)) (hab : a < b)
    (c02 : Nat.Coprime (7 * P0 ^ 3) (8 * P2 ^ 3)) (c12 : Nat.Coprime (1 * P1 ^ 3) (8 * P2 ^ 3)) :
    7 * P0 ^ 3 + P1 ^ 3 = 8 * P2 ^ 3 ∧ Nat.Coprime (7 * P0 * P1) P2 ∧ 0 < P1 := by
  have hsum : h * (7 * P0 ^ 3) + h * (1 * P1 ^ 3) = h * (8 * P2 ^ 3) := by
    rw [← e0, ← e1, ← e2]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_add] at hsum
    have := Nat.eq_of_mul_eq_mul_left hh hsum
    simpa using this
  · have a1 : Nat.Coprime (7 * P0) P2 := Nat.Coprime.coprime_dvd_left
      (Nat.mul_dvd_mul_left 7 (dvd_pow_self P0 (by norm_num)))
      (Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self P2 (by norm_num)) 8) c02)
    have a2 : Nat.Coprime P1 P2 := Nat.Coprime.coprime_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self P1 (by norm_num)) 1)
      (Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self P2 (by norm_num)) 8) c12)
    exact Nat.Coprime.mul_left a1 a2
  · rcases Nat.eq_zero_or_pos P1 with h0 | h0
    · subst h0; simp at e1; omega
    · exact h0

/-- **`(7,1,8)` from the rank bound, without the prime 13.** As
`ExclusiveDiagonalTorsion.not_781_of_finiteIndex`, with the global Kummer congruence in place of
`ReductionHom 13`. -/
theorem not_781_of_finiteIndex' (hFI : FiniteIndex) (h5 : ReductionHom 5)
    (h11 : ReductionHom 11) (h17 : ReductionHom 17) (h23 : ReductionHom 23)
    (h71 : ReductionHom 71) {a b c w h P0 P1 P2 : ℕ} (hab : a < b) (hbc : b < c)
    (cop : a.Coprime w) (hb : b ^ 3 = a ^ 3 + 152551 * w ^ 3)
    (hc : c ^ 3 = a ^ 3 + 8727992 * w ^ 3) (hh : 0 < h) (q2 : 0 < P2)
    (e0 : b - a = h * (7 * P0 ^ 3)) (e1 : c - b = h * (1 * P1 ^ 3)) (e2 : c - a = h * (8 * P2 ^ 3))
    (c02 : Nat.Coprime (7 * P0 ^ 3) (8 * P2 ^ 3)) (c12 : Nat.Coprime (1 * P1 ^ 3) (8 * P2 ^ 3)) :
    False := by
  obtain ⟨heq, cop', hP1⟩ := row_setup hbc hh e0 e1 e2 hab c02 c12
  obtain ⟨r11, r17, r23, r71⟩ := rowU
  have u11 := row_u (ℓ := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r11 hab hbc cop hb hc hh e0 e2 c02
  have u17 := row_u (ℓ := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r17 hab hbc cop hb hc hh e0 e2 c02
  have u23 := row_u (ℓ := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r23 hab hbc cop hb hc hh e0 e2 c02
  have u71 := row_u (ℓ := 71) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r71 hab hbc cop hb hc hh e0 e2 c02
  obtain ⟨m, hm0, hcop, n, t, hQ⟩ := gen6 hFI h5 h17 (Qpt q2 heq)
  have hk := kummer_global hP1 q2 heq hQ
  set m' := m ^ (Nat.totient 72 - 1)
  have hmm : m * m' % 72 = 1 := by
    have ht : 0 < Nat.totient 72 := Nat.totient_pos.mpr (by norm_num)
    rw [show m * m' = m ^ Nat.totient 72 by rw [← pow_succ', Nat.sub_add_cancel ht]]
    exact Nat.ModEq.pow_totient hcop
  have m11 := local_mem (ℓ := 11) (by norm_num) (by norm_num) (by simp) h11 q2 heq cop' u11 hmm hQ
  have m17 := local_mem (ℓ := 17) (by norm_num) (by norm_num) (by simp) h17 q2 heq cop' u17 hmm hQ
  have m23 := local_mem (ℓ := 23) (by norm_num) (by norm_num) (by simp) h23 q2 heq cop' u23 hmm hQ
  have m71 := local_mem (ℓ := 71) (by norm_num) (by norm_num) (by simp) h71 q2 heq cop' u71 hmm hQ
  set A := (((m' : ℤ) * n) % (72 : ℕ)).toNat
  set B := (((m' * t : ℕ) : ℤ) % 3).toNat
  have hA : A < 72 := by omega
  have hB : B < 3 := by omega
  have hcong : (A + 2 * B) % 3 = 1 := by
    have h1 : ((m' : ℤ) * n + 2 * ((m' * t : ℕ) : ℤ)) % 3 = 1 := by
      have hmm3 : ((m * m' : ℕ) : ℤ) % 3 = 1 := by omega
      have e3 : (m' : ℤ) * n + 2 * ((m' * t : ℕ) : ℤ) =
          (m * m' : ℕ) - (m' : ℤ) * ((m : ℤ) - n - 2 * t) := by push_cast; ring
      rw [e3]
      have hd : (3 : ℤ) ∣ (m' : ℤ) * ((m : ℤ) - n - 2 * t) :=
        Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero hk) _
      omega
    omega
  have hs := List.all_eq_true.mp
    (List.all_eq_true.mp sieve72 A (List.mem_range.mpr hA)) B (List.mem_range.mpr hB)
  rw [decide_eq_true hcong, List.contains_iff_mem.mpr m11, List.contains_iff_mem.mpr m17,
    List.contains_iff_mem.mpr m23, List.contains_iff_mem.mpr m71] at hs
  exact absurd hs (by decide)

/-- **The 2-Selmer statement** `E(ℚ) = ℤG + 2E(ℚ)`. -/
def Weak2 : Prop := ∀ P : E.Point, ∃ n : ℤ, ∃ R : E.Point, P = n • G + (2 : ℕ) • R

/-- **The 3-Selmer statement** `E(ℚ) = ℤG + ℕT + 3E(ℚ)`. -/
def Weak3 : Prop := ∀ P : E.Point, ∃ n : ℤ, ∃ t : ℕ, ∃ R : E.Point, P = n • G + t • T + (3 : ℕ) • R

/-- `Weak2` and `Weak3` give every point modulo `72 E(ℚ)`. -/
theorem mod72 (hW2 : Weak2) (hW3 : Weak3) (P : E.Point) :
    ∃ n : ℤ, ∃ t : ℕ, ∃ R : E.Point, P = n • G + t • T + (72 : ℕ) • R := by
  obtain ⟨n1, R1, e1⟩ := hW2 P
  obtain ⟨n2, R2, e2⟩ := hW2 R1
  obtain ⟨n3, R3, e3⟩ := hW2 R2
  obtain ⟨a1, b1, S1, f1⟩ := hW3 R3
  obtain ⟨a2, b2, S2, f2⟩ := hW3 S1
  refine ⟨n1 + 2 * n2 + 4 * n3 + 8 * a1 + 24 * a2, 8 * b1 + 24 * b2, S2, ?_⟩
  rw [e1, e2, e3, f1, f2]
  simp only [← natCast_zsmul]
  push_cast
  module

theorem local_mem_weak {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (h7 : ¬ ℓ ∣ 7)
    (hℓ : ℓ ∈ [11, 17, 23, 71]) (hR : ReductionHom ℓ) {U : List ℕ} {P0 P1 P2 : ℕ}
    (hP2 : 0 < P2) (heq : 7 * P0 ^ 3 + P1 ^ 3 = 8 * P2 ^ 3) (cop : Nat.Coprime (7 * P0 * P1) P2)
    (hU : projN ℓ (8 * P2 ^ 3) (7 * P0 ^ 3) ∈ U) {n : ℤ} {t : ℕ} {R : E.Point}
    (hQ : Qpt hP2 heq = n • G + t • T + (72 : ℕ) • R) :
    addN ℓ (mulN ℓ (gN ℓ) ((n % (72 : ℕ)).toNat)) (mulN ℓ (tN ℓ) (((t : ℤ) % 3).toNat)) ∈
      allowedE ℓ U := by
  obtain ⟨red, hf⟩ := hR
  obtain ⟨p1, p2, p3⟩ := periods72 ℓ hℓ
  have hm := Q_mem h2 h7 hf hP2 heq cop hU
  have kill := killedBy_spec h2 p3 (red R)
  rw [hQ, map_add, map_nsmul, kill, add_zero, red_decomp h2 hf (by norm_num) p1 p2] at hm
  exact hm

/-- **`(7,1,8)` from the 2- and 3-Selmer statements.** No rank bound, no heights and no torsion
premise: `Weak2`, `Weak3` and `ReductionHom` at 11, 17, 23, 71 exclude the class. -/
theorem not_781_of_weak (hW2 : Weak2) (hW3 : Weak3) (h11 : ReductionHom 11)
    (h17 : ReductionHom 17) (h23 : ReductionHom 23) (h71 : ReductionHom 71)
    {a b c w h P0 P1 P2 : ℕ} (hab : a < b) (hbc : b < c)
    (cop : a.Coprime w) (hb : b ^ 3 = a ^ 3 + 152551 * w ^ 3)
    (hc : c ^ 3 = a ^ 3 + 8727992 * w ^ 3) (hh : 0 < h) (q2 : 0 < P2)
    (e0 : b - a = h * (7 * P0 ^ 3)) (e1 : c - b = h * (1 * P1 ^ 3)) (e2 : c - a = h * (8 * P2 ^ 3))
    (c02 : Nat.Coprime (7 * P0 ^ 3) (8 * P2 ^ 3)) (c12 : Nat.Coprime (1 * P1 ^ 3) (8 * P2 ^ 3)) :
    False := by
  obtain ⟨heq, cop', hP1⟩ := row_setup hbc hh e0 e1 e2 hab c02 c12
  obtain ⟨r11, r17, r23, r71⟩ := rowU
  have u11 := row_u (ℓ := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r11 hab hbc cop hb hc hh e0 e2 c02
  have u17 := row_u (ℓ := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r17 hab hbc cop hb hc hh e0 e2 c02
  have u23 := row_u (ℓ := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r23 hab hbc cop hb hc hh e0 e2 c02
  have u71 := row_u (ℓ := 71) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) r71 hab hbc cop hb hc hh e0 e2 c02
  obtain ⟨n, t, R, hQ⟩ := mod72 hW2 hW3 (Qpt q2 heq)
  have m11 := local_mem_weak (ℓ := 11) (by norm_num) (by norm_num) (by simp) h11 q2 heq cop' u11 hQ
  have m17 := local_mem_weak (ℓ := 17) (by norm_num) (by norm_num) (by simp) h17 q2 heq cop' u17 hQ
  have m23 := local_mem_weak (ℓ := 23) (by norm_num) (by norm_num) (by simp) h23 q2 heq cop' u23 hQ
  have m71 := local_mem_weak (ℓ := 71) (by norm_num) (by norm_num) (by simp) h71 q2 heq cop' u71 hQ
  have hk : ((n + 2 * t - 1 : ℤ) : ZMod 3) = 0 := by
    have e := congrArg kappa hQ
    rw [map_add, map_add, map_zsmul, map_nsmul, map_nsmul, kappa_apply, kappa_apply,
      kappa_apply, kap_Q hP1 q2 heq, kap_G, kap_T] at e
    rw [zsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
      show ((72 : ℕ) : ZMod 3) = 0 from rfl, zero_mul, add_zero] at e
    push_cast
    linear_combination -e
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hk
  push_cast at d
  set A := (n % (72 : ℕ)).toNat
  set B := ((t : ℤ) % 3).toNat
  have hA : A < 72 := by omega
  have hB : B < 3 := by omega
  have hcong : (A + 2 * B) % 3 = 1 := by omega
  have hs := List.all_eq_true.mp
    (List.all_eq_true.mp sieve72 A (List.mem_range.mpr hA)) B (List.mem_range.mpr hB)
  rw [decide_eq_true hcong, List.contains_iff_mem.mpr m11, List.contains_iff_mem.mpr m17,
    List.contains_iff_mem.mpr m23, List.contains_iff_mem.mpr m71] at hs
  exact absurd hs (by decide)

/-- The new premises are implied by the earlier ones: `FiniteIndex` with the saturation
certificates at 5 and 17 gives `Weak2` and `Weak3`. -/
theorem weak_of_finiteIndex (hFI : FiniteIndex) (h5 : ReductionHom 5) (h17 : ReductionHom 17) :
    Weak2 ∧ Weak3 := by
  have T3 : ∀ s : ℕ, (3 * s) • T = 0 := fun s => by
    rw [mul_comm, ← smul_smul, three_T, nsmul_zero]
  have nd : ∀ q : ℕ, q ∣ 72 → q ≠ 1 → ∀ m : ℕ, Nat.Coprime m 72 → ¬ q ∣ m := fun q hq hq1 m hm hd => by
    have := Nat.dvd_gcd hd hq
    rw [hm] at this
    exact hq1 (Nat.dvd_one.mp this)
  constructor
  · intro P
    obtain ⟨m, _, hcop, n, t, hQ⟩ := gen6 hFI h5 h17 P
    obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 :=
      ⟨m / 2, by have := nd 2 (by norm_num) (by norm_num) m hcop; omega⟩
    refine ⟨n, (2 * t) • T - k • P, ?_⟩
    have h4 : (2 : ℕ) • ((2 * t) • T) = t • T := by
      rw [smul_smul, show 2 * (2 * t) = t + 3 * t by ring, add_nsmul, T3, add_zero]
    calc P = m • P - (2 * k) • P := by rw [hk, add_nsmul, one_nsmul]; abel
      _ = n • G + t • T - (2 * k) • P := by rw [hQ]
      _ = n • G + (2 : ℕ) • ((2 * t) • T - k • P) := by rw [nsmul_sub, h4, smul_smul]; abel
  · intro P
    obtain ⟨m, _, hcop, n, t, hQ⟩ := gen6 hFI h5 h17 P
    have h3 := nd 3 (by norm_num) (by norm_num) m hcop
    rcases (show m % 3 = 1 ∨ m % 3 = 2 by omega) with hr | hr
    · obtain ⟨k, hk⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
      refine ⟨n, t, -(k • P), ?_⟩
      calc P = m • P - (3 * k) • P := by rw [hk, add_nsmul, one_nsmul]; abel
        _ = n • G + t • T + (3 : ℕ) • (-(k • P)) := by rw [hQ, ← smul_smul]; abel
    · obtain ⟨k, hk⟩ : ∃ k, 2 * m = 3 * (2 * k + 1) + 1 := ⟨m / 3, by omega⟩
      refine ⟨2 * n, 2 * t, -((2 * k + 1) • P), ?_⟩
      have h2n : (2 : ℕ) • (n • G) = (2 * n) • G := by
        rw [← natCast_zsmul, smul_smul]; norm_num
      calc P = (2 : ℕ) • (m • P) - (3 * (2 * k + 1)) • P := by
            rw [smul_smul, hk, add_nsmul, one_nsmul]; abel
        _ = (2 * n) • G + (2 * t) • T + (3 : ℕ) • (-((2 * k + 1) • P)) := by
            rw [hQ, nsmul_add, h2n, smul_smul (2 : ℕ) t T,
              show (3 * (2 * k + 1)) • P = (3 : ℕ) • ((2 * k + 1) • P) from (smul_smul _ _ _).symm]
            abel

end OMA.SemiMagicCubes.ExclusiveDiagonalKummer

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalKummer.kummer_image
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalKummer.kap_add
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalKummer.kummer_exact
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalKummer.kummer_global
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalKummer.not_781_of_finiteIndex'
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalKummer.not_781_of_weak
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalKummer.weak_of_finiteIndex
