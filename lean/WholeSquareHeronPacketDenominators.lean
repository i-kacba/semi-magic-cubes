import WholeSquareHeronSubpowerScale

/-! Exact denominator depths and projective height bounds for a Heron packet. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronPacketDenominators

open WholeSquareHeronSubpowerScale (isogenyRead isogeny_valuation_of_gap isogeny_pole_valuation)

/-- The square-root denominator depth after the isogeny is either the
ordinary pole depth or the depth arising from the inverse-square term. -/
theorem forward_depth {p : ℕ} [Fact p.Prime] {B x : ℚ} (hB : B ≠ 0) (hx : x ≠ 0)
    (he : 0 ≤ padicValRat p (4 * B)) {b n : ℤ}
    (hb : 2 * b = max 0 (-padicValRat p x))
    (hn : 2 * n = max 0 (-padicValRat p (isogenyRead B x))) :
    n = max b (padicValRat p x - padicValRat p (4 * B) / 2) := by
  by_cases pole : padicValRat p x < 0
  · obtain ⟨_, eq⟩ := isogeny_pole_valuation hB hx he pole
    rw [eq] at hn
    omega
  by_cases deep : padicValRat p (4 * B) < 2 * padicValRat p x
  · have gap : 3 * padicValRat p x ≠ padicValRat p (4 * B) := by omega
    obtain ⟨_, eq⟩ := isogeny_valuation_of_gap hB hx gap
    rw [eq, min_eq_right (by omega)] at hn
    omega
  have term : 0 ≤ padicValRat p (4 * B / x ^ 2) := by
    rw [padicValRat.div (mul_ne_zero (by norm_num) hB) (pow_ne_zero _ hx), padicValRat.pow]
    norm_num
    omega
  have integral : 0 ≤ padicValRat p (isogenyRead B x) := by
    by_cases zero : isogenyRead B x = 0
    · simp [zero]
    exact (le_min (by omega) term).trans (padicValRat.min_le_padicValRat_add zero)
  omega

/-- If the local square condition rules out the deep branch, no new
denominator occurs. The local square condition itself is a field input. -/
theorem no_forward_gain {p : ℕ} [Fact p.Prime] {B x : ℚ} (hB : B ≠ 0) (hx : x ≠ 0)
    (he : 0 ≤ padicValRat p (4 * B)) {b n : ℤ}
    (hb : 2 * b = max 0 (-padicValRat p x))
    (hn : 2 * n = max 0 (-padicValRat p (isogenyRead B x)))
    (shallow : padicValRat p x ≤ padicValRat p (4 * B) / 2) : n = b := by
  rw [forward_depth hB hx he hb hn, max_eq_left]
  omega

/-- A primitive triple with two zero residues would have nonzero
Heron form. This is the repeated minimum test after normalization. -/
theorem heron_single_unit {K : Type*} [Field K] {a b c : K}
    (h : (a ^ 3 + b ^ 3 - c ^ 3)^2 - 4 * a^3 * b^3 = 0) :
    (b = 0 → c = 0 → a = 0) ∧
    (a = 0 → c = 0 → b = 0) ∧
    (a = 0 → b = 0 → c = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hb hc
    simpa [hb, hc] using h
  · intro ha hc
    simpa [ha, hc] using h
  · intro ha hb
    simpa [ha, hb] using h

/-- The extra three depths can be maximized by deleting a term of
minimum valuation from the primitive product. -/
theorem max_pair_exponent {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (primitive : min a (min b c) = 0) :
    max (a + b) (max (a + c) (b + c)) = a + b + c := by omega

private theorem ordinary_packet_depth {a b c t s l l₁ l₂ l₃ : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (repeated : 0 < t → min (a + b) (min (a + c) (b + c)) = 0)
    (h₁ : 2*l₁ = max 0 (2*t-2*s-a-b))
    (h₂ : 2*l₂ = max 0 (2*t-2*s-a-c))
    (h₃ : 2*l₃ = max 0 (2*t-2*s-b-c))
    (hl : l = max l₁ (max l₂ l₃)) : l = max 0 (t-s) := by
  have bound {x y v : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
      (h : 2*v = max 0 (2*t-2*s-x-y)) : v ≤ max 0 (t-s) := by omega
  apply le_antisymm
  · rw [hl]
    exact max_le (bound ha hb h₁) (max_le (bound ha hc h₂) (bound hb hc h₃))
  have ge₁ : l₁ ≤ l := hl ▸ le_max_left _ _
  have ge₂ : l₂ ≤ l := hl ▸ (le_max_left l₂ l₃).trans (le_max_right l₁ _)
  have ge₃ : l₃ ≤ l := hl ▸ (le_max_right l₂ l₃).trans (le_max_right l₁ _)
  apply max_le
  · clear h₂ h₃ repeated
    omega
  by_cases positive : 0 < t
  · have eq := repeated positive
    have zero : a+b = 0 ∨ a+c = 0 ∨ b+c = 0 := by
      clear h₁ h₂ h₃ hl repeated
      omega
    rcases zero with zero | zero | zero
    · rw [show 2*t-2*s-a-b = 2*(t-s) by omega] at h₁
      clear h₂ h₃ hl eq repeated
      omega
    · rw [show 2*t-2*s-a-c = 2*(t-s) by omega] at h₂
      clear h₁ h₃ hl eq repeated
      omega
    · rw [show 2*t-2*s-b-c = 2*(t-s) by omega] at h₃
      clear h₁ h₂ hl eq repeated
      omega
  · clear h₂ h₃ hl repeated
    omega

private theorem max_three_shift (a b c t : ℤ) :
    max (a-t) (max (b-t) (c-t)) = max a (max b c)-t := by omega

/-- The primewise ordinary and forward packet denominator formula.
The normalized packet entries have valuations a, b and c. -/
theorem packet_depths {a b c t s q l n l₁ l₂ l₃ n₁ n₂ n₃ : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (primitive : min a (min b c) = 0)
    (repeated : 0 < t → min (a + b) (min (a + c) (b + c)) = 0)
    (ordinary₁ : 2*l₁ = max 0 (2*t-2*s-a-b))
    (ordinary₂ : 2*l₂ = max 0 (2*t-2*s-a-c))
    (ordinary₃ : 2*l₃ = max 0 (2*t-2*s-b-c))
    (forward₁ : n₁ = max l₁ (a+b-2*t-s-q))
    (forward₂ : n₂ = max l₂ (a+c-2*t-s-q))
    (forward₃ : n₃ = max l₃ (b+c-2*t-s-q))
    (ordinary : l = max l₁ (max l₂ l₃)) (forward : n = max n₁ (max n₂ n₃)) :
    l = max 0 (t-s) ∧ n = max l (a+b+c-2*t-s-q) := by
  refine ⟨ordinary_packet_depth ha hb hc hs repeated ordinary₁ ordinary₂ ordinary₃ ordinary, ?_⟩
  have shifts : max (a+b-2*t-s-q) (max (a+c-2*t-s-q) (b+c-2*t-s-q)) =
      a+b+c-2*t-s-q := by
    have hp := max_pair_exponent ha hb hc primitive
    have e := max_three_shift (a+b) (a+c) (b+c) (2*t+s+q)
    rw [hp] at e
    simpa only [sub_add_eq_sub_sub] using e
  calc
    n = max l (max (a+b-2*t-s-q) (max (a+c-2*t-s-q) (b+c-2*t-s-q))) := by
      rw [forward, forward₁, forward₂, forward₃, ordinary]
      ac_rfl
    _ = _ := by rw [shifts]

/-- Recover the global lcm from its primewise packet formula. -/
theorem packet_lcm {B M L N : ℕ} (hB : 0 < B) (hM : 0 < M) (hL : 0 < L) (hN : 0 < N)
    (depths : ∀ p : ℕ, N.factorization p =
      max (L.factorization p) (B.factorization p - M.factorization p)) :
    N = Nat.lcm L (B / Nat.gcd B M) := by
  have hd : 0 < B / Nat.gcd B M := Nat.div_pos
    (Nat.gcd_le_left _ hB) (Nat.gcd_pos_of_pos_left _ hB)
  apply Nat.eq_of_factorization_eq hN.ne' (Nat.lcm_ne_zero hL.ne' hd.ne')
  intro p
  rw [Nat.factorization_lcm hL.ne' hd.ne', Nat.factorization_div (Nat.gcd_dvd_left B M),
    Nat.factorization_gcd hB.ne' hM.ne']
  simp only [Finsupp.sup_apply, Finsupp.tsub_apply, Finsupp.inf_apply]
  rw [depths]
  omega

/-- The primitive product is bounded by the cleared denominator of its
ratio to the local split-prime budget. -/
theorem packet_product_dvd {B M L N : ℕ}
    (h : N = Nat.lcm L (B / Nat.gcd B M)) : B ∣ M*N := by
  have hc : Nat.gcd B M ∣ M := Nat.gcd_dvd_right B M
  have hd : B / Nat.gcd B M ∣ N := h ▸ Nat.dvd_lcm_right L _
  have product := Nat.mul_dvd_mul hc hd
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left B M)] at product

/-- Either there are two large entries or the Heron value controls
the largest entry directly. The second branch uses the denominator budget. -/
theorem packet_height {a b H d t m N : ℤ} (ha : 1 ≤ a) (hab : a ≤ b) (hbH : b ≤ H)
    (budget : a*b*H ≤ 2*m*t^2*N)
    (heron : (a^3+b^3-H^3)^2-4*a^3*b^3 = d*t^6) :
    H^6 ≤ 2 * |d| * t^6 ∨ H^2 ≤ 4*m*t^2*N := by
  by_cases small : 2*b ≤ H
  · left
    have Hpos : 0 ≤ H := by omega
    have powA : (2*a)^3 ≤ H^3 := pow_le_pow_left₀ (by omega) (by omega) 3
    have powB : (2*b)^3 ≤ H^3 := pow_le_pow_left₀ (by omega) small 3
    have smallSum : 4*(a^3+b^3) ≤ H^3 := by linarith only [powA, powB]
    have prod := mul_nonneg (sub_nonneg.mpr smallSum) (pow_nonneg Hpos 3)
    have ht : 0 ≤ t^6 := by positivity
    have absd := mul_nonneg (sub_nonneg.mpr (le_abs_self d)) ht
    nlinarith only [heron, prod, sq_nonneg (a^3-b^3), absd]
  · right
    have Hpos : 0 ≤ H := by omega
    have lower : b*H ≤ a*b*H := by
      exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ b)) Hpos
    have upper := mul_nonneg (sub_nonneg.mpr (show H ≤ 2*b by omega)) Hpos
    nlinarith only [lower, upper, budget]

/-- The factor 4 in the ordinary abscissa removes at most one
power of 2 from the normalized packet scale. -/
theorem ordinary_packet_lcm {t L : ℕ} (ht : 0 < t) (hL : 0 < L)
    (depths : ∀ p : ℕ, L.factorization p = t.factorization p - (2 : ℕ).factorization p) :
    L = t / Nat.gcd t 2 := by
  have hd : 0 < t / Nat.gcd t 2 := Nat.div_pos
    (Nat.gcd_le_left _ ht) (Nat.gcd_pos_of_pos_left _ ht)
  apply Nat.eq_of_factorization_eq hL.ne' hd.ne'
  intro p
  rw [Nat.factorization_div (Nat.gcd_dvd_left t 2), Nat.factorization_gcd ht.ne' (by norm_num)]
  simp only [Finsupp.tsub_apply, Finsupp.inf_apply]
  rw [depths]
  omega

/-- An upper bound retaining the ordinary denominator separately.
Here q is the fourth root of the absolute twist and r is the square
root of the forward denominator. -/
theorem packet_uniform_height {H t L q r m : ℝ}
    (ht : 0 ≤ t) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hl : t ≤ 2*L) (hm : m ≤ q^2)
    (budget : H^6 ≤ 2*q^4*t^6 ∨ H^2 ≤ 4*m*t^2*r^2) :
    H ≤ 4*q*L*r := by
  have qpos : 0 ≤ q := by linarith
  have rpos : 0 ≤ r := by linarith
  have common : 2*q*t*r ≤ 4*q*L*r := calc
    _ ≤ 2*q*(2*L)*r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) rpos
    _ = _ := by ring
  apply le_trans _ common
  rcases budget with heron | product
  · have qsq : 1 ≤ q^2 := by nlinarith only [sq_nonneg (q-1), hq]
    have coeff : 2*q^4 ≤ 64*q^6 := by
      have := mul_nonneg (sub_nonneg.mpr qsq) (pow_nonneg qpos 4)
      nlinarith only [this, pow_nonneg qpos 4]
    have step : H ≤ 2*q*t := by
      by_contra! h
      have hpow := pow_lt_pow_left₀ h (by positivity : 0 ≤ 2*q*t) (by decide : 6 ≠ 0)
      have := mul_le_mul_of_nonneg_right coeff (pow_nonneg ht 6)
      nlinarith only [hpow, heron, this]
    exact step.trans (le_mul_of_one_le_right (by positivity) hr)
  · by_contra! h
    have hpow := pow_lt_pow_left₀ h (by positivity : 0 ≤ 2*q*t*r) (by decide : 2 ≠ 0)
    have := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 4*t^2*r^2)
    nlinarith only [hpow, product, this]

/-- The two-packet root inequality with the product of the
denominator budgets substituted for the squared height product. -/
theorem parallel_height_transfer {Z H₁ H₂ W : ℝ} (hW : 0 ≤ W)
    (pair : Z^3 < 12*(H₁*H₂)^6) (budget : (H₁*H₂)^2 ≤ 256*W) :
    Z < 587*W := by
  have cube : Z^3 < (587*W)^3 := by
    calc
      _ < 12*(H₁*H₂)^6 := pair
      _ = 12*((H₁*H₂)^2)^3 := by ring
      _ ≤ 12*(256*W)^3 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) budget 3) (by norm_num)
      _ ≤ _ := by
        have h := mul_nonneg (show (0 : ℝ) ≤ 587^3-12*256^3 by norm_num) (pow_nonneg hW 3)
        nlinarith only [h]
  by_contra! h
  exact (not_le_of_gt cube) (pow_le_pow_left₀ (by positivity) h 3)

/-- The all-unit equal-sum seed is a simple zero of the raw
discriminant along the top-left checkerboard deformation. -/
theorem all_unit_seed {K : Type*} [CommRing K] (e : K) :
    (2*((1+e)*(4-e))-16)^2-4*((1+e)*(4-e))^2 = 64*e*(e-3) := by
  ring

#print axioms forward_depth
#print axioms no_forward_gain
#print axioms heron_single_unit
#print axioms max_pair_exponent
#print axioms packet_depths
#print axioms packet_lcm
#print axioms packet_product_dvd
#print axioms packet_height
#print axioms ordinary_packet_lcm
#print axioms packet_uniform_height
#print axioms parallel_height_transfer
#print axioms all_unit_seed

end OMA.SemiMagicCubes.WholeSquareHeronPacketDenominators
