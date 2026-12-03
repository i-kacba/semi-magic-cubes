import ExclusiveDiagonalMW

/-! # The rational Kummer map of the 3-descent on `y² = x³ + 16·3926²`

For the class `(1,151,26)`, the README's rank argument uses `E : y² = x³ + c²` with `c = 4k = 15704`
and `k = 3926`: the model `Y_E² = X_E³ + 16k²` of `rank_two_sieve.py`. `T = (0, c)` is a rational
3-torsion point. With `(y − c)(y + c) = x³` and `(y + c) − (y − c) = 2c = 31408 = 2⁴·13·151`, for a
prime `p` the value `kap p P` is the exponent of `p` in the class of `y − c` modulo cubes. At `T`
it is the class of `1/(2c)`. This file proves, with no hypothesis:

* `kap_add`: `kap p` is additive for every prime `p` (`kappa p : E(ℚ) →+ ℤ/3`). Three collinear
  points have product of `y − c` a cube (`cube_id`), as in `ExclusiveDiagonalKummer`.
* `kap_eq_zero`: `kap p = 0` for every prime `p ∉ {2, 13, 151}` (`delta_val`).
* `kummer_exact`: `y − c = 2^{κ₂} 13^{κ₁₃} 151^{κ₁₅₁} U³` for every affine point with `y ≠ c`,
  where `κ_p ∈ {0, 1, 2}` (`rat_cube`).
* `kap_T`, `kap_P1`, `kap_P2`: the classes `(2,2,2)`, `(2,2,0)` and `(0,0,0)` of `T`,
  `P₁ = (−520, 10296)` and `P₂ = (7420/9, −767008/27)` (`y(P₂) − c = (−106/3)³`). -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent

open WeierstrassCurve ExclusiveDiagonalMW

instance fact13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance fact151 : Fact (Nat.Prime 151) := ⟨by norm_num⟩

/-! ## The curve and the marked points -/

/-- `E : y² = x³ + 16·3926² = x³ + 15704²`. -/
abbrev E := (curve (246615616 : ℚ)).toAffine

theorem E_Δ : (curve (246615616 : ℚ)).Δ ≠ 0 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆]
  norm_num

theorem E_nonsing {x y : ℚ} (h : y ^ 2 = x ^ 3 + 246615616) : E.Nonsingular x y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero E_Δ).mp (by
    rw [Affine.equation_iff]
    simp only [curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆]
    linear_combination h)

theorem eqn {x y : ℚ} (h : E.Nonsingular x y) : y ^ 2 = x ^ 3 + 246615616 := by
  have e := h.1
  rw [Affine.equation_iff] at e
  simp only [curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆] at e
  linear_combination e

theorem negY_E (x y : ℚ) : E.negY x y = -y := by simp [Affine.negY, curve]

/-- The rational 3-torsion point `T = (0, 15704)`. -/
def T : E.Point := .some 0 15704 (E_nonsing (by norm_num))

/-- `P₁ = (−520, 10296)` of `rank_two_sieve.py`. -/
def P1 : E.Point := .some (-520) 10296 (E_nonsing (by norm_num))

/-- `P₂ = (7420/9, −767008/27)` of `rank_two_sieve.py`. -/
def P2 : E.Point := .some (7420 / 9) (-767008 / 27) (E_nonsing (by norm_num))

/-! ## Valuations of `2c = 31408 = 2⁴·13·151` -/

lemma pv2 : padicValNat 2 31408 = 4 := by
  rw [show (31408 : ℕ) = 2 ^ 4 * 1963 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

lemma pv13 : padicValNat 13 31408 = 1 := by
  rw [show (31408 : ℕ) = 13 * 2416 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]

lemma pv151 : padicValNat 151 31408 = 1 := by
  rw [show (31408 : ℕ) = 151 * 208 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]

lemma v2c_2 : padicValRat 2 31408 = 4 := by
  have h := padicValRat.of_nat (p := 2) (n := 31408)
  rw [pv2] at h; exact_mod_cast h

lemma v2c_13 : padicValRat 13 31408 = 1 := by
  have h := padicValRat.of_nat (p := 13) (n := 31408)
  rw [pv13] at h; exact_mod_cast h

lemma v2c_151 : padicValRat 151 31408 = 1 := by
  have h := padicValRat.of_nat (p := 151) (n := 31408)
  rw [pv151] at h; exact_mod_cast h

/-- A prime dividing `31408` is `2`, `13` or `151`. -/
lemma prime_dvd_2c {p : ℕ} (hp : p.Prime) (hd : p ∣ 31408) : p = 2 ∨ p = 13 ∨ p = 151 := by
  rw [show (31408 : ℕ) = 2 ^ 4 * 13 * 151 by norm_num] at hd
  rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1))

lemma v2c_other {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (h13 : p ≠ 13) (h151 : p ≠ 151) :
    padicValRat p 31408 = 0 := by
  have h := padicValRat.of_nat (p := p) (n := 31408)
  rw [padicValNat.eq_zero_of_not_dvd (fun hd => by
    rcases prime_dvd_2c hp.out hd with e | e | e
    · exact h2 e
    · exact h13 e
    · exact h151 e)] at h
  exact_mod_cast h

/-! ## Valuations of `y − c` -/

/-- **Valuations of `y − c`.** If `3 ∣ v_p(2c)`, then `3 ∣ v_p(y − c)`. -/
theorem delta_val {x y : ℚ} (heq : y ^ 2 = x ^ 3 + 246615616) (hx : x ≠ 0) {p : ℕ}
    [Fact p.Prime] (hv : (3 : ℤ) ∣ padicValRat p 31408) :
    (3 : ℤ) ∣ padicValRat p (y - 15704) := by
  have hAB : (y - 15704) * (y + 15704) = x ^ 3 := by linear_combination heq
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hA : y - 15704 ≠ 0 := fun h => hx3 (by rw [← hAB, h, zero_mul])
  have hB : y + 15704 ≠ 0 := fun h => hx3 (by rw [← hAB, h, mul_zero])
  have hBA : (y + 15704) + -(y - 15704) = 31408 := by ring
  have hBA0 : (y + 15704) + -(y - 15704) ≠ 0 := by rw [hBA]; norm_num
  have e1 : padicValRat p (y - 15704) + padicValRat p (y + 15704) = 3 * padicValRat p x := by
    rw [← padicValRat.mul hA hB, hAB, padicValRat.pow]; push_cast; ring
  have e3 : padicValRat p (y - 15704) ≠ padicValRat p (y + 15704) →
      padicValRat p 31408 = min (padicValRat p (y + 15704)) (padicValRat p (y - 15704)) :=
    fun hne => by
      rw [← hBA, padicValRat.add_eq_min hBA0 hB (neg_ne_zero.mpr hA)
        (by rw [padicValRat.neg]; exact hne.symm), padicValRat.neg]
  have m1 := min_le_left (padicValRat p (y + 15704)) (padicValRat p (y - 15704))
  have m2 := min_le_right (padicValRat p (y + 15704)) (padicValRat p (y - 15704))
  have m3 := min_choice (padicValRat p (y + 15704)) (padicValRat p (y - 15704))
  generalize min (padicValRat p (y + 15704)) (padicValRat p (y - 15704)) = m at e3 m1 m2 m3
  omega

/-- A positive integer whose valuations are all multiples of 3 is a cube. -/
lemma nat_cube {n : ℕ} (hn : n ≠ 0) (h : ∀ p : ℕ, p.Prime → 3 ∣ n.factorization p) :
    ∃ m : ℕ, n = m ^ 3 := by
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
  refine ⟨m, Nat.eq_of_factorization_eq hn (pow_ne_zero 3 hm0) fun p => ?_⟩
  rw [Nat.factorization_pow, hm]
  simp only [Finsupp.smul_apply, smul_eq_mul, hg, Finsupp.mapRange_apply]
  by_cases hpp : p.Prime
  · have := h p hpp; omega
  · rw [Nat.factorization_eq_zero_of_not_prime n hpp]

/-- **Rational cubes.** A nonzero rational whose valuations are all multiples of 3 is a cube. -/
theorem rat_cube {q : ℚ} (hq : q ≠ 0) (h : ∀ p : ℕ, p.Prime → (3 : ℤ) ∣ padicValRat p q) :
    ∃ U : ℚ, q = U ^ 3 := by
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hcop := q.reduced
  have key : ∀ p : ℕ, p.Prime →
      3 ∣ q.num.natAbs.factorization p ∧ 3 ∣ q.den.factorization p := by
    intro p hp
    have := Fact.mk hp
    have hv := h p hp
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
  obtain ⟨m₁, e₁⟩ := nat_cube (Int.natAbs_ne_zero.mpr hnum) fun p hp => (key p hp).1
  obtain ⟨m₂, e₂⟩ := nat_cube q.den_nz fun p hp => (key p hp).2
  obtain ⟨σ, hσ, hsign⟩ : ∃ σ : ℚ, σ ^ 3 = σ ∧ (q.num : ℚ) = σ * q.num.natAbs := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases le_or_gt 0 (q.num : ℚ) with h0 | h0
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg h0, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_neg h0]; ring⟩
  refine ⟨σ * m₁ / m₂, ?_⟩
  have e₁' : (q.num.natAbs : ℚ) = (m₁ : ℚ) ^ 3 := by exact_mod_cast e₁
  have e₂' : (q.den : ℚ) = (m₂ : ℚ) ^ 3 := by exact_mod_cast e₂
  rw [← Rat.num_div_den q, hsign, e₁', e₂', div_pow, mul_pow, hσ]

/-! ## The Kummer map at a prime `p` -/

/-- The exponent of `p` in the class of `y − c` modulo cubes; at `T` (`y = c`), the class of
`1/(y + c) = 1/31408`. -/
def kapY (p : ℕ) (y : ℚ) : ZMod 3 :=
  if y = 15704 then -((padicValRat p 31408 : ℤ) : ZMod 3)
  else ((padicValRat p (y - 15704) : ℤ) : ZMod 3)

/-- The Kummer map at `p`. -/
def kap (p : ℕ) : E.Point → ZMod 3
  | .zero => 0
  | .some _ y _ => kapY p y

@[simp] lemma kap_zero (p : ℕ) : kap p 0 = 0 := rfl
@[simp] lemma kap_some (p : ℕ) {x y : ℚ} (h : E.Nonsingular x y) : kap p (.some x y h) = kapY p y :=
  rfl

section Prime

variable (p : ℕ) [Fact p.Prime]

lemma val3 {a b c d : ℚ} (h : a * b * c = d ^ 3) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((padicValRat p a : ℤ) : ZMod 3) + ((padicValRat p b : ℤ) : ZMod 3) +
      ((padicValRat p c : ℤ) : ZMod 3) = 0 := by
  have e : padicValRat p a + padicValRat p b + padicValRat p c = 3 * padicValRat p d := by
    rw [← padicValRat.mul ha hb, ← padicValRat.mul (mul_ne_zero ha hb) hc, h, padicValRat.pow]
    push_cast; ring
  have e2 := congrArg (fun z : ℤ => (z : ZMod 3)) e
  push_cast at e2
  rw [e2, show (3 : ZMod 3) = 0 from rfl, zero_mul]

/-- Away from `−T`, the class is also minus the exponent of `p` in `y + c`. -/
lemma kapY_alt {x y : ℚ} (heq : y ^ 2 = x ^ 3 + 246615616) (hne : y ≠ -15704) :
    kapY p y = -((padicValRat p (y + 15704) : ℤ) : ZMod 3) := by
  unfold kapY
  split_ifs with hc
  · subst hc
    rw [show (15704 : ℚ) + 15704 = 31408 by norm_num]
  · have hx : x ≠ 0 := by
      rintro rfl
      have h0 : (y - 15704) * (y + 15704) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp h0 with h | h
      · exact hc (by linarith)
      · exact hne (by linarith)
    have hA : y - 15704 ≠ 0 := sub_ne_zero.mpr hc
    have hB : y + 15704 ≠ 0 := fun h => hne (by linarith)
    have e1 : padicValRat p (y - 15704) + padicValRat p (y + 15704) = 3 * padicValRat p x := by
      rw [← padicValRat.mul hA hB,
        show (y - 15704) * (y + 15704) = x ^ 3 by linear_combination heq, padicValRat.pow]
      push_cast; ring
    have e2 := congrArg (fun z : ℤ => (z : ZMod 3)) e1
    push_cast at e2
    rw [show (3 : ZMod 3) = 0 from rfl, zero_mul] at e2
    linear_combination e2

lemma kapY_neg {x y : ℚ} (heq : y ^ 2 = x ^ 3 + 246615616) : kapY p (-y) = -kapY p y := by
  by_cases h1 : y = 15704
  · subst h1
    unfold kapY
    rw [if_neg (by norm_num), if_pos rfl, show (-15704 : ℚ) - 15704 = -31408 by norm_num,
      padicValRat.neg, neg_neg]
  by_cases h2 : y = -15704
  · subst h2
    unfold kapY
    rw [if_pos (by norm_num), if_neg (by norm_num), show (-15704 : ℚ) - 15704 = -31408 by norm_num,
      padicValRat.neg]
  rw [kapY_alt p heq h2]
  unfold kapY
  rw [if_neg (fun h => h2 (by linarith)), show -y - 15704 = -(y + 15704) by ring,
    padicValRat.neg, neg_neg]

/-- **The cube identity.** For the line `y = l (X − x₁) + y₁` through two points of `E`, with
third abscissa `x₃ = l² − x₁ − x₂`, the product of `y − c` over the three points is a cube. -/
theorem cube_id {x1 y1 x2 l c : ℚ} (hc : c ^ 2 = 246615616)
    (hA : 2 * l * (y1 - l * x1) + (x1 * x2 + x1 * (l ^ 2 - x1 - x2) + x2 * (l ^ 2 - x1 - x2)) = 0)
    (hB : (y1 - l * x1) ^ 2 - 246615616 - x1 * x2 * (l ^ 2 - x1 - x2) = 0) :
    (y1 - c) * (l * (x2 - x1) + y1 - c) * (l * ((l ^ 2 - x1 - x2) - x1) + y1 - c) =
      (y1 - l * x1 - c) ^ 3 := by
  linear_combination (-l ^ 3) * hB - l ^ 2 * (c - (y1 - l * x1)) * hA + l ^ 3 * hc

/-- **Three collinear points have total class `0`.** -/
theorem line_kap {x1 y1 x2 y2 l : ℚ} (h1 : y1 ^ 2 = x1 ^ 3 + 246615616)
    (h2 : y2 ^ 2 = x2 ^ 3 + 246615616) (hl : y2 = l * (x2 - x1) + y1)
    (hA : 2 * l * (y1 - l * x1) + (x1 * x2 + x1 * (l ^ 2 - x1 - x2) + x2 * (l ^ 2 - x1 - x2)) = 0)
    (hB : (y1 - l * x1) ^ 2 - 246615616 - x1 * x2 * (l ^ 2 - x1 - x2) = 0) :
    kapY p y1 + kapY p y2 + kapY p (l * ((l ^ 2 - x1 - x2) - x1) + y1) = 0 := by
  have h3 : (l * ((l ^ 2 - x1 - x2) - x1) + y1) ^ 2 = (l ^ 2 - x1 - x2) ^ 3 + 246615616 := by
    linear_combination (l ^ 2 - x1 - x2) * hA + hB
  -- a point of the line with `y = ±c` has `x = 0`, hence `y = y₁ − l x₁`
  have onl : ∀ x y : ℚ, y ^ 2 = x ^ 3 + 246615616 → y = l * (x - x1) + y1 →
      (y = 15704 ∨ y = -15704) → y = y1 - l * x1 := by
    intro x y hxy hline h
    have hx3 : x ^ 3 = 0 := by rcases h with rfl | rfl <;> linear_combination -hxy
    have hx0 : x = 0 := pow_eq_zero_iff (by norm_num) |>.mp hx3
    rw [hline, hx0]; ring
  have l1 := onl x1 y1 h1 (by ring)
  have l2 := onl x2 y2 h2 hl
  have l3 := onl _ _ h3 rfl
  set Y := l * ((l ^ 2 - x1 - x2) - x1) + y1 with hY
  by_cases H : y1 = 15704 ∨ y2 = 15704 ∨ Y = 15704
  · have hν : y1 - l * x1 = 15704 := by
      rcases H with h | h | h
      · rw [← l1 (Or.inl h), h]
      · rw [← l2 (Or.inl h), h]
      · rw [← l3 (Or.inl h), h]
    have n1 : y1 ≠ -15704 := fun h => by have := l1 (Or.inr h); linarith
    have n2 : y2 ≠ -15704 := fun h => by have := l2 (Or.inr h); linarith
    have n3 : Y ≠ -15704 := fun h => by have := l3 (Or.inr h); linarith
    have cube := cube_id (c := -15704) (by norm_num) hA hB
    rw [← hl, ← hY] at cube
    have cube' : (y1 + 15704) * (y2 + 15704) * (Y + 15704) = (y1 - l * x1 + 15704) ^ 3 := by
      linear_combination cube
    have s := val3 p cube' (fun h => n1 (by linarith)) (fun h => n2 (by linarith))
      (fun h => n3 (by linarith))
    rw [kapY_alt p h1 n1, kapY_alt p h2 n2, kapY_alt p h3 n3]
    linear_combination -s
  · push Not at H
    obtain ⟨n1, n2, n3⟩ := H
    have cube := cube_id (c := 15704) (by norm_num) hA hB
    rw [← hl, ← hY] at cube
    have s := val3 p cube (sub_ne_zero.mpr n1) (sub_ne_zero.mpr n2) (sub_ne_zero.mpr n3)
    unfold kapY
    rw [if_neg n1, if_neg n2, if_neg n3]
    exact s

/-- **`kap p` is additive.** -/
theorem kap_add (P Q : E.Point) : kap p (P + Q) = kap p P + kap p Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show kap p (0 + 0) = kap p 0 + kap p 0
    rw [zero_add, kap_zero, zero_add]
  · show kap p (0 + _) = kap p 0 + _
    rw [zero_add, kap_zero, zero_add]
  · show kap p (_ + 0) = _ + kap p 0
    rw [add_zero, kap_zero, add_zero]
  have e1 := eqn h₁
  have e2 := eqn h₂
  by_cases hc : x₁ = x₂ ∧ y₁ = E.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hc.1 hc.2, kap_zero, kap_some, kap_some, hc.2, negY_E,
      kapY_neg p e2]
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
      (y₁ - l * x₁) ^ 2 - 246615616 - x₁ * x₂ * (l ^ 2 - x₁ - x₂) = 0 := by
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
          x₂ * (l ^ 2 - x₁ - x₂))) * x₁ +
          ((y₁ - l * x₁) ^ 2 - 246615616 - x₁ * x₂ * (l ^ 2 - x₁ - x₂)) = 0 := by
        linear_combination e1
      have i2 : (2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
          x₂ * (l ^ 2 - x₁ - x₂))) * x₂ +
          ((y₁ - l * x₁) ^ 2 - 246615616 - x₁ * x₂ * (l ^ 2 - x₁ - x₂)) = 0 := by
        linear_combination e2 - (y₂ + l * (x₂ - x₁) + y₁) * hline
      have hA : 2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
          x₂ * (l ^ 2 - x₁ - x₂)) = 0 := by
        have h0 : (2 * l * (y₁ - l * x₁) + (x₁ * x₂ + x₁ * (l ^ 2 - x₁ - x₂) +
            x₂ * (l ^ 2 - x₁ - x₂))) * (x₁ - x₂) = 0 := by linear_combination i1 - i2
        exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hx)
      exact ⟨hline, hA, by linear_combination i1 - x₁ * hA⟩
  obtain ⟨hline, hA, hB⟩ := key
  have h3 : (l * ((l ^ 2 - x₁ - x₂) - x₁) + y₁) ^ 2 = (l ^ 2 - x₁ - x₂) ^ 3 + 246615616 := by
    linear_combination (l ^ 2 - x₁ - x₂) * hA + hB
  have s := line_kap p e1 e2 hline hA hB
  rw [kapY_neg p h3]
  linear_combination -s

/-- The Kummer homomorphism `E(ℚ) → ℤ/3` at `p`. -/
def kappa : E.Point →+ ZMod 3 := AddMonoidHom.mk' (kap p) (kap_add p)

lemma kappa_apply (P : E.Point) : kappa p P = kap p P := rfl

end Prime

/-- **Support of the Kummer image.** `kap p = 0` for every prime `p ∉ {2, 13, 151}`. -/
theorem kap_eq_zero {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h13 : p ≠ 13) (h151 : p ≠ 151)
    (P : E.Point) : kap p P = 0 := by
  have hv : padicValRat p 31408 = 0 := v2c_other h2 h13 h151
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  show kapY p y = 0
  unfold kapY
  split_ifs with hy
  · rw [hv]; simp
  · by_cases hx : x = 0
    · have hy' : y = -15704 := by
        have e := eqn h
        rw [hx] at e
        have h0 : (y - 15704) * (y + 15704) = 0 := by linear_combination e
        rcases mul_eq_zero.mp h0 with h1 | h1
        · exact absurd (by linarith) hy
        · linarith
      rw [hy', show (-15704 : ℚ) - 15704 = -31408 by norm_num, padicValRat.neg, hv]; simp
    · obtain ⟨k, hk⟩ := delta_val (eqn h) hx (by rw [hv]; exact dvd_zero 3)
      rw [hk]; push_cast; rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]

/-- The class value as an integer residue. -/
lemma val_kap {p : ℕ} [Fact p.Prime] {x y : ℚ} (h : E.Nonsingular x y) (hy : y ≠ 15704) :
    ((kap p (.some x y h)).val : ℤ) = padicValRat p (y - 15704) % 3 := by
  rw [kap_some]; unfold kapY; rw [if_neg hy, ZMod.val_intCast]; rfl

lemma v_self {p : ℕ} [hp : Fact p.Prime] : padicValRat p p = 1 := padicValRat.self hp.out.one_lt

lemma v_prime_other {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p ≠ q) : padicValRat p q = 0 := by
  rw [padicValRat.of_nat, padicValNat_primes h]; rfl

/-- **The exact Kummer image.** For every affine point with `y ≠ c`,
`y − c = 2^{κ₂} 13^{κ₁₃} 151^{κ₁₅₁} U³`. -/
theorem kummer_exact {x y : ℚ} (h : E.Nonsingular x y) (hy : y ≠ 15704) :
    ∃ U : ℚ, y - 15704 = 2 ^ (kap 2 (.some x y h)).val * 13 ^ (kap 13 (.some x y h)).val *
      151 ^ (kap 151 (.some x y h)).val * U ^ 3 := by
  set a := (kap 2 (.some x y h)).val with ha
  set b := (kap 13 (.some x y h)).val with hb
  set e := (kap 151 (.some x y h)).val with he
  have hA0 : y - 15704 ≠ 0 := sub_ne_zero.mpr hy
  have hd : (2 : ℚ) ^ a * 13 ^ b * 151 ^ e ≠ 0 := by positivity
  have va : (a : ℤ) = padicValRat 2 (y - 15704) % 3 := val_kap h hy
  have vb : (b : ℤ) = padicValRat 13 (y - 15704) % 3 := val_kap h hy
  have ve : (e : ℤ) = padicValRat 151 (y - 15704) % 3 := val_kap h hy
  -- valuations of the monomial
  have vmono : ∀ (p : ℕ) [Fact p.Prime], padicValRat p ((2 : ℚ) ^ a * 13 ^ b * 151 ^ e) =
      a * padicValRat p 2 + b * padicValRat p 13 + e * padicValRat p 151 := by
    intro p _
    rw [padicValRat.mul (by positivity) (by positivity),
      padicValRat.mul (by positivity) (by positivity), padicValRat.pow, padicValRat.pow,
      padicValRat.pow]
  obtain ⟨U, hU⟩ := rat_cube (div_ne_zero hA0 hd) fun p hp => by
    have := Fact.mk hp
    rw [padicValRat.div hA0 hd, vmono p]
    by_cases h2 : p = 2
    · subst h2
      have e2 : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast (v_self (p := 2))
      have e13 : padicValRat 2 (13 : ℚ) = 0 := by exact_mod_cast (v_prime_other (p := 2) (q := 13) (by norm_num))
      have e151 : padicValRat 2 (151 : ℚ) = 0 := by exact_mod_cast (v_prime_other (p := 2) (q := 151) (by norm_num))
      rw [e2, e13, e151]
      omega
    by_cases h13 : p = 13
    · subst h13
      have e2 : padicValRat 13 (2 : ℚ) = 0 := by exact_mod_cast (v_prime_other (p := 13) (q := 2) (by norm_num))
      have e13 : padicValRat 13 (13 : ℚ) = 1 := by exact_mod_cast (v_self (p := 13))
      have e151 : padicValRat 13 (151 : ℚ) = 0 := by exact_mod_cast (v_prime_other (p := 13) (q := 151) (by norm_num))
      rw [e2, e13, e151]
      omega
    by_cases h151 : p = 151
    · subst h151
      have e2 : padicValRat 151 (2 : ℚ) = 0 := by exact_mod_cast (v_prime_other (p := 151) (q := 2) (by norm_num))
      have e13 : padicValRat 151 (13 : ℚ) = 0 := by exact_mod_cast (v_prime_other (p := 151) (q := 13) (by norm_num))
      have e151 : padicValRat 151 (151 : ℚ) = 1 := by exact_mod_cast (v_self (p := 151))
      rw [e2, e13, e151]
      omega
    have e2 : padicValRat p (2 : ℚ) = 0 := by exact_mod_cast (v_prime_other (q := 2) h2)
    have e13 : padicValRat p (13 : ℚ) = 0 := by exact_mod_cast (v_prime_other (q := 13) h13)
    have e151 : padicValRat p (151 : ℚ) = 0 := by exact_mod_cast (v_prime_other (q := 151) h151)
    rw [e2, e13, e151]
    have hv : padicValRat p 31408 = 0 := v2c_other h2 h13 h151
    by_cases hx : x = 0
    · have hy' : y = -15704 := by
        have e := eqn h
        rw [hx] at e
        have h0 : (y - 15704) * (y + 15704) = 0 := by linear_combination e
        rcases mul_eq_zero.mp h0 with h1 | h1
        · exact absurd (by linarith) hy
        · linarith
      rw [hy', show (-15704 : ℚ) - 15704 = -31408 by norm_num, padicValRat.neg, hv]
      simp
    · have := delta_val (eqn h) hx (by rw [hv]; exact dvd_zero 3)
      simpa using this
  exact ⟨U, by rw [← hU]; field_simp⟩

/-! ## The marked points -/

lemma pv5408_2 : padicValNat 2 5408 = 5 := by
  rw [show (5408 : ℕ) = 2 ^ 5 * 169 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

lemma pv5408_13 : padicValNat 13 5408 = 2 := by
  rw [show (5408 : ℕ) = 13 ^ 2 * 32 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

lemma pv5408_151 : padicValNat 151 5408 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)

/-- `κ(T) = (2, 2, 2)`, the class of `1/31408`. -/
theorem kap_T : kap 2 T = 2 ∧ kap 13 T = 2 ∧ kap 151 T = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> show kapY _ 15704 = 2 <;> unfold kapY <;> rw [if_pos rfl]
  · rw [v2c_2]; rfl
  · rw [v2c_13]; rfl
  · rw [v2c_151]; rfl

/-- `κ(P₁) = (2, 2, 0)`: `y − c = −5408 = −2⁵·13²`. -/
theorem kap_P1 : kap 2 P1 = 2 ∧ kap 13 P1 = 2 ∧ kap 151 P1 = 0 := by
  have hy : (10296 : ℚ) - 15704 = -5408 := by norm_num
  have h2 : padicValRat 2 (5408 : ℚ) = 5 := by
    have h := padicValRat.of_nat (p := 2) (n := 5408); rw [pv5408_2] at h; exact_mod_cast h
  have h13 : padicValRat 13 (5408 : ℚ) = 2 := by
    have h := padicValRat.of_nat (p := 13) (n := 5408); rw [pv5408_13] at h; exact_mod_cast h
  have h151 : padicValRat 151 (5408 : ℚ) = 0 := by
    have h := padicValRat.of_nat (p := 151) (n := 5408); rw [pv5408_151] at h; exact_mod_cast h
  refine ⟨?_, ?_, ?_⟩ <;> show kapY _ 10296 = _ <;> unfold kapY <;>
    rw [if_neg (by norm_num), hy, padicValRat.neg]
  · rw [h2]; rfl
  · rw [h13]; rfl
  · rw [h151]; rfl

/-- `κ(P₂) = 0`: `y − c = (−106/3)³`. -/
theorem kap_P2 (p : ℕ) [Fact p.Prime] : kap p P2 = 0 := by
  show kapY p (-767008 / 27) = 0
  unfold kapY
  rw [if_neg (by norm_num), show (-767008 / 27 : ℚ) - 15704 = (-106 / 3) ^ 3 by norm_num,
    padicValRat.pow]
  push_cast
  rw [show (3 : ZMod 3) = 0 from rfl, zero_mul]

end OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent.E_nonsing
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent.eqn
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent.delta_val
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent.rat_cube
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent.cube_id
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent.line_kap
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent.kap_add
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent.kappa
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent.kap_eq_zero
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent.kummer_exact
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent.kap_T
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent.kap_P1
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Descent.kap_P2
