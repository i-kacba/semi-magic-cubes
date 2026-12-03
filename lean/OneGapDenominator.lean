import RationalGapDenominator

/-!
# One cube gap with non-split denominators

Positive rationals `x < y` with `y³ − x³ = H ∈ ℕ` share one reduced denominator `d`. Put
`u = d x`, `v = d y` and `w = v − u`. Suppose every prime of `d` is `≢ 1 (mod 3)`.

- The inert congruences give `d³/c ∣ w`, with `c = 3` if `3 ∣ d` and `c = 1` otherwise.
- `w³ < v³ − u³ = H d³ ≤ (t d)³` for any `t` with `H ≤ t³`. So `w < t d` and `d² < 3t`.
- `w · (3u² + 3uw + w²) = H d³`, so `u` is recovered from `w` by one square root.

`search H t` runs these finitely many `(d, w)` and returns every pair `(u, d)` found. It does not
filter `d` by its primes, so its output is a superset. `mem_search` proves that the pair
`(x.num, x.den)` of every such `x` is in it. The kernel evaluates `search` for the five gaps
below, which gives the complete lists of lower endpoints `x`.
-/

namespace OMA.SemiMagicCubes.OneGapDenominator

open OMA.SemiMagicCubes RationalGapDenominator

/-! ## Inert congruence for one pair -/

/-- Two integers whose cubes agree modulo `I³`, both units at every prime of `I`, agree
modulo `I³ / c`. This is `BoundedGapDenominators.Scaled.inert_congr` for one pair. -/
lemma inert_dvd {I : ℕ} (hI : ∀ q, q.Prime → q ∣ I → q % 3 ≠ 1) {u v : ℤ}
    (hunit : ∀ q : ℕ, q.Prime → q ∣ I → ¬ (q : ℤ) ∣ u ∧ ¬ (q : ℤ) ∣ v)
    (hI3 : (I : ℤ) ^ 3 ∣ u ^ 3 - v ^ 3) {c M : ℤ} (hcM : c * M = (I : ℤ) ^ 3)
    (hc : (c = 3 ∧ 3 ∣ I) ∨ (c = 1 ∧ ¬ 3 ∣ I)) : M ∣ u - v := by
  have fact : u ^ 3 - v ^ 3 = (u - v) * Q u v := by unfold Q; ring
  rw [fact] at hI3
  have loc : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (I : ℤ) ^ 3 →
      q ∣ I ∧ ¬ (q : ℤ) ∣ u ∧ ¬ (q : ℤ) ∣ v ∧ (q : ℤ) ∣ u - v ∧ (q % 3 = 2 ∨ q = 3) := by
    intro q hq hqI3
    have hqI : q ∣ I := by
      exact_mod_cast (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hqI3
    obtain ⟨hu, hv⟩ := hunit q hq hqI
    have hcube : (q : ℤ) ∣ u ^ 3 - v ^ 3 := by rw [fact]; exact hqI3.trans hI3
    have hcls : q % 3 = 2 ∨ q = 3 := by
      have := hI q hq hqI
      rcases (by omega : q % 3 = 0 ∨ q % 3 = 2) with h0 | h2
      · right
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm
      · exact Or.inl h2
    refine ⟨hqI, hu, hv, ?_, hcls⟩
    rcases hcls with h2 | h3
    · exact root_congr hq h2 hv hcube
    · subst h3; exact root_congr_three hcube
  rcases hc with ⟨rfl, h3I⟩ | ⟨rfl, h3I⟩
  · have h3 : (3 : ℤ) ∣ (I : ℤ) ^ 3 := dvd_pow (by exact_mod_cast h3I) (by norm_num)
    obtain ⟨_, h3u, _, h3uv, _⟩ := loc 3 Nat.prime_three (by exact_mod_cast h3)
    obtain ⟨k, hk, hk3⟩ := Q_three h3u h3uv
    have hcop : IsCoprime ((I : ℤ) ^ 3) k := by
      apply isCoprime_of_primes
      intro q hq hqI3 hqk
      obtain ⟨_, hqu, _, hquv, _⟩ := loc q hq hqI3
      by_cases hq3 : q = 3
      · subst hq3; exact hk3 (by exact_mod_cast hqk)
      · apply Q_not_dvd hq hq3 hqu hquv
        rw [hk]; exact hqk.mul_left 3
    rw [hk, show (u - v) * (3 * k) = 3 * (u - v) * k by ring] at hI3
    have h1 := hcop.dvd_of_dvd_mul_right hI3
    rw [← hcM] at h1
    exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp h1
  · have hcop : IsCoprime ((I : ℤ) ^ 3) (Q u v) := by
      apply isCoprime_of_primes
      intro q hq hqI3 hqQ
      obtain ⟨hqI, hqu, _, hquv, _⟩ := loc q hq hqI3
      have hq3 : q ≠ 3 := by rintro rfl; exact h3I hqI
      exact Q_not_dvd hq hq3 hqu hquv hqQ
    have h1 := hcop.dvd_of_dvd_mul_right hI3
    rw [← hcM, one_mul] at h1
    exact h1

/-! ## The finite search -/

/-- `c = 3` if `3 ∣ d`, else `1`. -/
def cN (d : ℕ) : ℕ := if d % 3 = 0 then 3 else 1

lemma cN_spec (d : ℕ) : cN d * (d ^ 3 / cN d) = d ^ 3 ∧ cN d ≤ 3 ∧
    (((cN d : ℤ) = 3 ∧ 3 ∣ d) ∨ ((cN d : ℤ) = 1 ∧ ¬ 3 ∣ d)) := by
  by_cases h : d % 3 = 0
  · have h3 : 3 ∣ d := Nat.dvd_of_mod_eq_zero h
    have hc : cN d = 3 := by simp [cN, h]
    rw [hc]
    exact ⟨Nat.mul_div_cancel' (dvd_pow h3 (by norm_num)), le_rfl, Or.inl ⟨rfl, h3⟩⟩
  · have hc : cN d = 1 := by simp [cN, h]
    rw [hc]
    exact ⟨by simp, by norm_num, Or.inr ⟨rfl, fun h3 => h (Nat.mod_eq_zero_of_dvd h3)⟩⟩

/-- The `u > 0` with `3u² + 3uw + w² = N`, found by one integer square root. -/
def rootOf (N w : ℕ) : Option ℕ :=
  let D := 3 * (4 * N - w ^ 2)
  let s := Nat.sqrt D
  if s * s = D ∧ 3 * w < s ∧ (s - 3 * w) % 6 = 0 then some ((s - 3 * w) / 6) else none

/-- Step `w = K·k` at denominator `d`. -/
def step (H d K k : ℕ) : Option (ℕ × ℕ) :=
  if 0 < K * k ∧ H * d ^ 3 % (K * k) = 0 then
    (rootOf (H * d ^ 3 / (K * k)) (K * k)).bind fun u =>
      if Nat.gcd u d = 1 then some (u, d) else none
  else none

/-- All candidate pairs `(u, d)` for `y³ − x³ = H`, given `H ≤ t³`. -/
def search (H t : ℕ) : List (ℕ × ℕ) :=
  (List.range (Nat.sqrt (3 * t) + 1)).flatMap fun d =>
    (List.range (t * d / (d ^ 3 / cN d) + 1)).filterMap fun k => step H d (d ^ 3 / cN d) k

lemma rootOf_eq {N w u : ℕ} (hu : 0 < u) (hN : N = 3 * u ^ 2 + 3 * u * w + w ^ 2) :
    rootOf N w = some u := by
  have h4 : 4 * N - w ^ 2 = 12 * u ^ 2 + 12 * u * w + 3 * w ^ 2 := by
    rw [hN]; apply Nat.sub_eq_of_eq_add; ring
  have hD : 3 * (4 * N - w ^ 2) = (6 * u + 3 * w) * (6 * u + 3 * w) := by rw [h4]; ring
  have hs : Nat.sqrt (3 * (4 * N - w ^ 2)) = 6 * u + 3 * w := by rw [hD, Nat.sqrt_eq]
  simp only [rootOf, hs]
  rw [if_pos ⟨hD.symm, by omega, by omega⟩]
  congr 1; omega

lemma step_eq {H d K k u N : ℕ} (hw : 0 < K * k) (hM : H * d ^ 3 = K * k * N) (hu : 0 < u)
    (hN : N = 3 * u ^ 2 + 3 * u * (K * k) + (K * k) ^ 2) (hg : Nat.gcd u d = 1) :
    step H d K k = some (u, d) := by
  have hdiv : H * d ^ 3 / (K * k) = N := by rw [hM, Nat.mul_div_cancel_left _ hw]
  have hmod : H * d ^ 3 % (K * k) = 0 := by rw [hM]; exact Nat.mul_mod_right _ _
  rw [step, if_pos ⟨hw, hmod⟩, hdiv, rootOf_eq hu hN]
  simp [hg]

lemma not_dvd_of_coprime {a : ℤ} {d q : ℕ} (h : a.natAbs.Coprime d) (hq : q.Prime)
    (hqd : q ∣ d) : ¬ (q : ℤ) ∣ a := by
  intro hqa
  have h1 : q ∣ Nat.gcd a.natAbs d := Nat.dvd_gcd (Int.ofNat_dvd_left.mp hqa) hqd
  rw [Nat.Coprime.gcd_eq_one h] at h1
  exact hq.one_lt.ne' (Nat.dvd_one.mp h1)

/-- **Reusable criterion.** Every positive rational `x < y` with `y³ − x³ = H` and denominator
built from primes `≢ 1 (mod 3)` appears in `search H t` as `(x.num, x.den)`. -/
theorem mem_search {H t : ℕ} (ht : H ≤ t ^ 3) {x y : ℚ} (hx : 0 < x) (hxy : x < y)
    (hH : y ^ 3 - x ^ 3 = (H : ℚ)) (hden : ∀ p : ℕ, p.Prime → p ∣ x.den → p % 3 ≠ 1) :
    (x.num.toNat, x.den) ∈ search H t := by
  set d := x.den with hd
  have hd0 : 0 < d := x.den_pos
  -- the same reduced denominator
  have hyd : y.den = d := by
    have e : (y ^ 3).den = (x ^ 3 + (H : ℚ)).den := by rw [← hH]; ring_nf
    rw [Rat.add_natCast_den, Rat.den_pow, Rat.den_pow] at e
    exact Nat.pow_left_injective (by norm_num : (3 : ℕ) ≠ 0) e
  have hxn : (x.num : ℚ) = x * d := (Rat.mul_den_eq_num x).symm
  have hyn : (y.num : ℚ) = y * d := by rw [← hyd]; exact (Rat.mul_den_eq_num y).symm
  have key : y.num ^ 3 - x.num ^ 3 = (H : ℤ) * (d : ℤ) ^ 3 := by
    have : ((y.num ^ 3 - x.num ^ 3 : ℤ) : ℚ) = (((H : ℤ) * (d : ℤ) ^ 3 : ℤ) : ℚ) := by
      push_cast; rw [hxn, hyn]; linear_combination (d : ℚ) ^ 3 * hH
    exact_mod_cast this
  -- natural numerators `u < v`
  have hu0 : 0 < x.num := Rat.num_pos.mpr hx
  have huv : x.num < y.num := by
    have : (x.num : ℚ) < y.num := by
      rw [hxn, hyn]; exact mul_lt_mul_of_pos_right hxy (by exact_mod_cast hd0)
    exact_mod_cast this
  obtain ⟨u, hu⟩ : ∃ u : ℕ, x.num = u := ⟨x.num.toNat, (Int.toNat_of_nonneg hu0.le).symm⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, y.num = u + w :=
    ⟨(y.num - u).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
  have hupos : 0 < u := by omega
  have hwpos : 0 < w := by omega
  -- `w · N = H d³`
  set N := 3 * u ^ 2 + 3 * u * w + w ^ 2 with hNdef
  have hM : H * d ^ 3 = w * N := by
    have : ((H * d ^ 3 : ℕ) : ℤ) = ((w * N : ℕ) : ℤ) := by
      push_cast; rw [← key, hu, hw, hNdef]; push_cast; ring
    exact_mod_cast this
  -- `w < t d`
  have hwt : w < t * d := by
    have h1 : w ^ 3 < H * d ^ 3 := by
      rw [hM, pow_succ' w 2]
      exact Nat.mul_lt_mul_of_pos_left (by rw [hNdef]; nlinarith) hwpos
    have h2 : w ^ 3 < (t * d) ^ 3 :=
      lt_of_lt_of_le h1 (by rw [mul_pow]; exact Nat.mul_le_mul_right _ ht)
    exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp h2
  -- `d³ / c ∣ w`
  obtain ⟨hcK, hc3, hcls⟩ := cN_spec d
  set K := d ^ 3 / cN d with hK
  have hKw : K ∣ w := by
    have hunit : ∀ q : ℕ, q.Prime → q ∣ d → ¬ (q : ℤ) ∣ (u + w : ℤ) ∧ ¬ (q : ℤ) ∣ (u : ℤ) := by
      intro q hq hqd
      refine ⟨?_, ?_⟩
      · rw [← hw]; exact not_dvd_of_coprime (hyd ▸ y.reduced) hq hqd
      · rw [← hu]; exact not_dvd_of_coprime x.reduced hq hqd
    have hI3 : ((d : ℕ) : ℤ) ^ 3 ∣ (u + w : ℤ) ^ 3 - (u : ℤ) ^ 3 :=
      ⟨H, by rw [← hw, ← hu, key]; ring⟩
    have hcM : (cN d : ℤ) * (K : ℤ) = (d : ℤ) ^ 3 := by exact_mod_cast hcK
    have := inert_dvd hden hunit hI3 hcM hcls
    rw [show (u + w : ℤ) - u = w by ring] at this
    exact_mod_cast this
  obtain ⟨k, hk⟩ := hKw
  -- `d ≤ √(3t)`
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, mul_zero] at hcK; exact absurd hcK.symm (by positivity)
    · exact h
  have hdd : d * d ≤ 3 * t := by
    have h1 : d ^ 3 ≤ 3 * w := by
      rw [← hcK]
      exact Nat.mul_le_mul hc3 (Nat.le_of_dvd hwpos ⟨k, hk⟩)
    have h2 : d * d * d < 3 * t * d := by
      calc d * d * d = d ^ 3 := by ring
        _ ≤ 3 * w := h1
        _ < 3 * (t * d) := by omega
        _ = 3 * t * d := by ring
    exact (Nat.lt_of_mul_lt_mul_right h2).le
  -- membership
  have hnum : x.num.toNat = u := by rw [hu]; simp
  rw [hnum]
  simp only [search, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨d, Nat.lt_succ_of_le (Nat.le_sqrt.mpr hdd), k, ?_, ?_⟩
  · rw [← hK]
    apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le hK0, mul_comm, ← hk]
    exact hwt.le
  · rw [← hK]
    have hN' : N = 3 * u ^ 2 + 3 * u * (K * k) + (K * k) ^ 2 := by rw [← hk]
    apply step_eq (hk ▸ hwpos) (hk ▸ hM) hupos hN'
    have := x.reduced
    rw [hu] at this
    simpa using this

/-! ## Complete lists -/

lemma eq_of_pair {x : ℚ} (hx : 0 < x) {a b : ℕ} (h : (x.num.toNat, x.den) = (a, b)) :
    x = (a : ℚ) / b := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hnum : x.num = a := by
    have := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx.le); omega
  conv_lhs => rw [← Rat.num_div_den x]
  rw [hnum, h2]; push_cast; rfl

theorem search_1147627 : search 1147627 105 = [(618, 1), (165, 1), (72, 1), (47, 10)] := by
  decide +kernel

theorem search_4118877 : search 4118877 161 = [(675, 1), (115, 1), (72, 1), (51, 1)] := by
  decide +kernel

theorem search_235655784 : search 235655784 618 = [(115, 1), (72, 1)] := by
  decide +kernel

theorem search_231536907 : search 231536907 615 = [(178, 1), (165, 1)] := by
  decide +kernel

theorem search_240597 : search 240597 63 = [(162, 1), (51, 1)] := by
  decide +kernel

theorem h1147627 {x y : ℚ} (hx : 0 < x) (hxy : x < y) (hH : y ^ 3 - x ^ 3 = 1147627)
    (hden : ∀ p : ℕ, p.Prime → p ∣ x.den → p % 3 ≠ 1) :
    x = 47 / 10 ∨ x = 72 ∨ x = 165 ∨ x = 618 := by
  have hm := mem_search (H := 1147627) (t := 105) (by norm_num) hx hxy (by rw [hH]; norm_num) hden
  rw [search_1147627] at hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with h | h | h | h <;> rw [eq_of_pair hx h] <;> norm_num

theorem h4118877 {x y : ℚ} (hx : 0 < x) (hxy : x < y) (hH : y ^ 3 - x ^ 3 = 4118877)
    (hden : ∀ p : ℕ, p.Prime → p ∣ x.den → p % 3 ≠ 1) :
    x = 51 ∨ x = 72 ∨ x = 115 ∨ x = 675 := by
  have hm := mem_search (H := 4118877) (t := 161) (by norm_num) hx hxy (by rw [hH]; norm_num) hden
  rw [search_4118877] at hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with h | h | h | h <;> rw [eq_of_pair hx h] <;> norm_num

theorem h235655784 {x y : ℚ} (hx : 0 < x) (hxy : x < y) (hH : y ^ 3 - x ^ 3 = 235655784)
    (hden : ∀ p : ℕ, p.Prime → p ∣ x.den → p % 3 ≠ 1) :
    x = 72 ∨ x = 115 := by
  have hm := mem_search (H := 235655784) (t := 618) (by norm_num) hx hxy
    (by rw [hH]; norm_num) hden
  rw [search_235655784] at hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with h | h <;> rw [eq_of_pair hx h] <;> norm_num

theorem h231536907 {x y : ℚ} (hx : 0 < x) (hxy : x < y) (hH : y ^ 3 - x ^ 3 = 231536907)
    (hden : ∀ p : ℕ, p.Prime → p ∣ x.den → p % 3 ≠ 1) :
    x = 165 ∨ x = 178 := by
  have hm := mem_search (H := 231536907) (t := 615) (by norm_num) hx hxy
    (by rw [hH]; norm_num) hden
  rw [search_231536907] at hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with h | h <;> rw [eq_of_pair hx h] <;> norm_num

theorem h240597 {x y : ℚ} (hx : 0 < x) (hxy : x < y) (hH : y ^ 3 - x ^ 3 = 240597)
    (hden : ∀ p : ℕ, p.Prime → p ∣ x.den → p % 3 ≠ 1) :
    x = 51 ∨ x = 162 := by
  have hm := mem_search (H := 240597) (t := 63) (by norm_num) hx hxy (by rw [hH]; norm_num) hden
  rw [search_240597] at hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with h | h <;> rw [eq_of_pair hx h] <;> norm_num

end OMA.SemiMagicCubes.OneGapDenominator

#print axioms OMA.SemiMagicCubes.OneGapDenominator.inert_dvd
#print axioms OMA.SemiMagicCubes.OneGapDenominator.mem_search
#print axioms OMA.SemiMagicCubes.OneGapDenominator.search_1147627
#print axioms OMA.SemiMagicCubes.OneGapDenominator.h1147627
#print axioms OMA.SemiMagicCubes.OneGapDenominator.h4118877
#print axioms OMA.SemiMagicCubes.OneGapDenominator.h235655784
#print axioms OMA.SemiMagicCubes.OneGapDenominator.h231536907
#print axioms OMA.SemiMagicCubes.OneGapDenominator.h240597
