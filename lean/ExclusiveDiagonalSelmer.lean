import ExclusiveDiagonalPhi

/-! # The φ-Selmer bound on `H : t³ − v³ = 56w³`

For a primitive point of `H` with `w ≠ 0`, `ExclusiveDiagonalPhi.cube_part56` gives
`X = t − ηv = ±η^k 2^{n₁} λ^{n₂} π₁^{n₃} π₂^{n₄} d³` (`pair_form`, in the pair model of `ℤ[η]`).
This file proves the local conditions on these exponents (`local7`), with no hypothesis:

* `t/v mod 7` is a cube root of unity: `1`, `2` or `4` (and `7 ∤ v` by primitivity).
* `t ≡ v`: `n₃ = n₄ = 0` and `k + 2n₂ ≡ 2 (mod 3)`;
  `t ≡ 4v`: `n₄ = 0`, `n₃ ≡ 1` and `k + 2n₂ ≡ 0`;
  `t ≡ 2v`: `n₃ = 0`, `n₄ ≡ 1` and `k + 2n₂ ≡ 1`.

The proof reduces the factorization at the two primes above 7 (`η ↦ 2` and `η ↦ 4` in `𝔽₇`) and
compares cubic characters `cc : 𝔽₇* → ℤ/3`. For `t ≢ v` it also uses the integer identity
`(t − v)·N(X) = 56w³` with `N(X) = 4^{n₁} 3^{n₂} 7^{n₃+n₄} N(d)³`, compared 7-adically (`val7`).

With `X/A = X²X̄/(56w³)`, `A = t − v`, the Kummer class of `f = (t − ηv)/(t − v)` is
`η^{k+2n₂} π₁^{2n₃+n₄−1} π₂^{n₃+2n₄−1}`. So the three cases give exactly the classes
`η²·7²`, `π₁` and `η·π₂` (`class_R`, `kummer_class`). Each is attained (`reps`): `π₁` by the
`H`-point `(−2, −4, 1)` of `S = G + T`, `η·π₂` by `(4, 2, 1)` of `−S`, and `η²·7²` by
`(73, 17, 19)` (the point `3G`, per PARI). -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalSelmer

open RectangleQuotientRankDual NumberField ExclusiveDiagonalPhi

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-! ## Products of pairs -/

/-- `x ^ n` in the pair model. -/
def zpw (x : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => zmul (zpw x n) x

def etaP : ℤ × ℤ := (0, 1)
def twoP : ℤ × ℤ := (2, 0)
def lamP : ℤ × ℤ := (-1, 1)

/-- `s η^k 2^{n₁} λ^{n₂} π₁^{n₃} π₂^{n₄} d³` in the pair model. -/
def form (s : ℤ) (k n1 n2 n3 n4 : ℕ) (d : ℤ × ℤ) : ℤ × ℤ :=
  zsmul s (zmul (zmul (zmul (zmul (zmul (zpw etaP k) (zpw twoP n1)) (zpw lamP n2)) (zpw pi1 n3))
    (zpw pi2 n4)) (zcube d))

section Eval

variable {R : Type*} [CommRing R] {z : R}

lemma ev_zpw (hz : z ^ 2 + z + 1 = 0) (x : ℤ × ℤ) (n : ℕ) : ev z (zpw x n) = ev z x ^ n := by
  induction n with
  | zero => simp [zpw, ev]
  | succ n ih => rw [zpw, ev_zmul hz, ih, pow_succ]

lemma ev_LX' (t v : ℤ) : ev z (LX t v) = (t : R) - v * z := by
  simp only [ev, LX]; push_cast; ring

lemma ev_form (hz : z ^ 2 + z + 1 = 0) (s : ℤ) (k n1 n2 n3 n4 : ℕ) (d : ℤ × ℤ) :
    ev z (form s k n1 n2 n3 n4 d) =
      s * ((z ^ k * 2 ^ n1 * (z - 1) ^ n2 * ev z pi1 ^ n3 * ev z pi2 ^ n4) * ev z d ^ 3) := by
  simp only [form, ev_zsmul, ev_zmul hz, ev_zpw hz, ev_zcube hz]
  have e1 : ev z etaP = z := by simp [ev, etaP]
  have e2 : ev z twoP = 2 := by simp [ev, twoP]
  have e3 : ev z lamP = z - 1 := by simp [ev, lamP]; ring
  rw [e1, e2, e3]

end Eval

lemma znorm_zpw (x : ℤ × ℤ) (n : ℕ) : znorm (zpw x n) = znorm x ^ n := by
  induction n with
  | zero => simp [zpw, znorm]
  | succ n ih => rw [zpw, znorm_zmul, ih, pow_succ]

lemma znorm_form (s : ℤ) (k n1 n2 n3 n4 : ℕ) (d : ℤ × ℤ) :
    znorm (form s k n1 n2 n3 n4 d) = s ^ 2 * (4 ^ n1 * 3 ^ n2 * 7 ^ (n3 + n4) * znorm d ^ 3) := by
  simp only [form, znorm_zsmul, znorm_zmul, znorm_zpw, znorm_zcube]
  have e1 : znorm etaP = 1 := by decide
  have e2 : znorm twoP = 4 := by decide
  have e3 : znorm lamP = 3 := by decide
  have e4 : znorm pi1 = 7 := by decide
  have e5 : znorm pi2 = 7 := by decide
  rw [e1, e2, e3, e4, e5]
  ring

/-! ## The pair form of the descent element -/

section Eisenstein

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

include hζ in
/-- `t − ηv = s η^k 2^{n₁} λ^{n₂} π₁^{n₃} π₂^{n₄} d³` with `s = ±1`, as an identity of pairs. -/
theorem pair_form {t v w : ℤ} (hprim : Primitive t v w) (hH : t ^ 3 - v ^ 3 = 56 * w ^ 3)
    (hw : w ≠ 0) :
    ∃ (s : ℤ) (k n1 n2 n3 n4 : ℕ) (d : ℤ × ℤ), (s = 1 ∨ s = -1) ∧
      LX t v = form s k n1 n2 n3 n4 d := by
  obtain ⟨n1, n2, n3, n4, u, dd, he⟩ := cube_part56 hζ hprim hH hw
  obtain ⟨s, k, hu⟩ := RectangleQuotientRankFactorization.unit_form hζ u
  have hs : s = 1 ∨ s = -1 := by
    have hunit : IsUnit (ev (η : 𝓞 K) ((s, 0) : ℤ × ℤ)) := by
      have h1 : IsUnit ((s : 𝓞 K) * η ^ k) := by rw [← hu]; exact u.isUnit
      have h2 : ev (η : 𝓞 K) ((s, 0) : ℤ × ℤ) = (s : 𝓞 K) := by simp [ev]
      rw [h2]; exact isUnit_of_mul_isUnit_left h1
    have h1 := RectangleQuotientRankFactorization.znorm_of_isUnit hζ hunit
    simp only [znorm] at h1
    have h2 : (s - 1) * (s + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h | h
    · left; linarith
    · right; linarith
  obtain ⟨dp, hdp⟩ := RectangleQuotientRankFactorization.ev_surj hζ dd
  refine ⟨s, k, n1, n2, n3, n4, dp, hs, RectangleQuotientRankFactorization.ev_inj hζ ?_⟩
  rw [ev_form (RectangleQuotientRankFactorization.eta_rel hζ), he, hu, hdp]
  ring

end Eisenstein

/-! ## Residues at the primes above 7 -/

/-- The cubic character of `𝔽₇*`, as an exponent of `2 = χ(3)`: `cc x = log₂ (x²)`. -/
def cc (x : ZMod 7) : ZMod 3 := if x ^ 2 = 1 then 0 else if x ^ 2 = 2 then 1 else 2

lemma cc_mul {x y : ZMod 7} (hx : x ≠ 0) (hy : y ≠ 0) : cc (x * y) = cc x + cc y := by
  revert x y; decide

lemma cc_pow {x : ZMod 7} (hx : x ≠ 0) (n : ℕ) : cc (x ^ n) = n * cc x := by
  induction n with
  | zero => simp [cc]
  | succ n ih => rw [pow_succ, cc_mul (pow_ne_zero _ hx) hx, ih]; push_cast; ring

lemma cc_rhs {s y d : ZMod 7} (hs : s = 1 ∨ s = -1) (hy : y ≠ 0) (hd : d ≠ 0) :
    cc (s * (y * d ^ 3)) = cc y := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
  have hcs : cc s = 0 := by rcases hs with rfl | rfl <;> decide
  rw [cc_mul hs0 (mul_ne_zero hy (pow_ne_zero _ hd)), cc_mul hy (pow_ne_zero _ hd), cc_pow hd,
    hcs]
  rw [show ((3 : ℕ) : ZMod 3) = 0 from rfl]
  ring

lemma r2 : (2 : ZMod 7) ^ 2 + 2 + 1 = 0 := by decide
lemma r4 : (4 : ZMod 7) ^ 2 + 4 + 1 = 0 := by decide

lemma ev2 : ev (2 : ZMod 7) pi1 = 4 ∧ ev (2 : ZMod 7) pi2 = 0 := by
  constructor <;> (simp only [ev, pi1, pi2]; push_cast; decide)

lemma ev4 : ev (4 : ZMod 7) pi1 = 0 ∧ ev (4 : ZMod 7) pi2 = 4 := by
  constructor <;> (simp only [ev, pi1, pi2]; push_cast; decide)

/-- The residue of the pair identity at a root `r` of `r² + r + 1` in `𝔽₇`. -/
lemma res {r : ZMod 7} (hr : r ^ 2 + r + 1 = 0) {t v s : ℤ} {k n1 n2 n3 n4 : ℕ} {d : ℤ × ℤ}
    (h : LX t v = form s k n1 n2 n3 n4 d) :
    (t : ZMod 7) - v * r =
      s * ((r ^ k * 2 ^ n1 * (r - 1) ^ n2 * ev r pi1 ^ n3 * ev r pi2 ^ n4) * ev r d ^ 3) := by
  have := congrArg (ev r) h
  rwa [ev_LX', ev_form hr] at this

lemma cube_roots (a b : ZMod 7) (hb : b ≠ 0) (h : a ^ 3 = b ^ 3) :
    a = b ∨ a = 2 * b ∨ a = 4 * b := by
  revert a b; decide

/-- `7 ∤ v` on a primitive point of `H`. -/
lemma v_ne_zero {t v w : ℤ} (hprim : Primitive t v w) (hH : t ^ 3 - v ^ 3 = 56 * w ^ 3) :
    (v : ZMod 7) ≠ 0 := by
  intro hv
  have hv7 : (7 : ℤ) ∣ v := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd v 7).mp hv
  have ht0 : (t : ZMod 7) = 0 := by
    have e := congrArg (Int.cast : ℤ → ZMod 7) hH
    push_cast at e
    rw [hv, show (56 : ZMod 7) = 0 by decide] at e
    have e3 : (t : ZMod 7) ^ 3 = 0 := by linear_combination e
    exact pow_eq_zero_iff (by norm_num) |>.mp e3
  have ht7 : (7 : ℤ) ∣ t := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd t 7).mp ht0
  obtain ⟨a, rfl⟩ := ht7
  obtain ⟨b, rfl⟩ := hv7
  have e0 : (7 : ℤ) * (8 * w ^ 3) = 7 * (49 * (a ^ 3 - b ^ 3)) := by linear_combination -hH
  have e := mul_left_cancel₀ (by norm_num : (7 : ℤ) ≠ 0) e0
  have hw7 : (w : ZMod 7) = 0 := by
    have e' := congrArg (Int.cast : ℤ → ZMod 7) e
    push_cast at e'
    rw [show (49 : ZMod 7) = 0 by decide, zero_mul, show (8 : ZMod 7) = 1 by decide,
      one_mul] at e'
    exact pow_eq_zero_iff (by norm_num) |>.mp e'
  have hw' : (7 : ℤ) ∣ w := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd w 7).mp hw7
  exact hprim 7 (by norm_num) ⟨by exact_mod_cast dvd_mul_right 7 a,
    by exact_mod_cast dvd_mul_right 7 b, by exact_mod_cast hw'⟩

/-! ## The 7-adic comparison of `(t − v)·N(X) = 56w³` -/

lemma uniq7 {a b : ℕ} {L R : ℤ} (h : 7 ^ a * L = 7 ^ b * R) (hL : (L : ZMod 7) ≠ 0)
    (hR : (R : ZMod 7) ≠ 0) : a = b ∧ L = R := by
  have h70 : (7 : ZMod 7) = 0 := by decide
  rcases lt_trichotomy a b with hab | rfl | hab
  · exfalso
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have : L = 7 ^ (c + 1) * R := by
      apply mul_left_cancel₀ (pow_ne_zero a (by norm_num : (7 : ℤ) ≠ 0))
      rw [h]; ring
    apply hL; rw [this]; push_cast; rw [h70]; simp
  · exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero a (by norm_num : (7 : ℤ) ≠ 0)) h⟩
  · exfalso
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have : R = 7 ^ (c + 1) * L := by
      apply mul_left_cancel₀ (pow_ne_zero b (by norm_num : (7 : ℤ) ≠ 0))
      rw [← h]; ring
    apply hR; rw [this]; push_cast; rw [h70]; simp

/-- If `A·4^{n₁}3^{n₂}7^m N³ = 56w³` with `7 ∤ A`, then `m ≡ 1 (mod 3)` and
`cc A + n₁ + n₂ = 0`. -/
lemma val7 {A N w : ℤ} {n1 n2 m : ℕ} (hA : (A : ZMod 7) ≠ 0) (hN : N ≠ 0) (hw : w ≠ 0)
    (h : A * (4 ^ n1 * 3 ^ n2 * 7 ^ m * N ^ 3) = 56 * w ^ 3) :
    m % 3 = 1 ∧ cc A + (n1 : ZMod 3) + n2 = 0 := by
  have h7 : ¬ IsUnit (7 : ℤ) := by rw [Int.isUnit_iff]; omega
  obtain ⟨f, D, hD, rfl⟩ := WfDvdMonoid.max_power_factor' hN h7
  obtain ⟨e, W, hW, rfl⟩ := WfDvdMonoid.max_power_factor' hw h7
  have hD7 : (D : ZMod 7) ≠ 0 := fun h0 =>
    hD (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd D 7).mp h0)
  have hW7 : (W : ZMod 7) ≠ 0 := fun h0 =>
    hW (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd W 7).mp h0)
  have key : 7 ^ (m + 3 * f) * (A * 4 ^ n1 * 3 ^ n2 * D ^ 3) =
      7 ^ (1 + 3 * e) * (8 * W ^ 3) := by
    rw [pow_add, pow_add, show (7 : ℤ) ^ (3 * f) = (7 ^ f) ^ 3 by ring,
      show (7 : ℤ) ^ (3 * e) = (7 ^ e) ^ 3 by ring]
    linear_combination h
  have n4 : (4 : ZMod 7) ≠ 0 := by decide
  have n3 : (3 : ZMod 7) ≠ 0 := by decide
  have hL : ((A * 4 ^ n1 * 3 ^ n2 * D ^ 3 : ℤ) : ZMod 7) ≠ 0 := by
    push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ n4)) (pow_ne_zero _ n3))
      (pow_ne_zero _ hD7)
  have hR : ((8 * W ^ 3 : ℤ) : ZMod 7) ≠ 0 := by
    push_cast
    exact mul_ne_zero (by decide) (pow_ne_zero _ hW7)
  obtain ⟨hexp, hLR⟩ := uniq7 key hL hR
  refine ⟨by omega, ?_⟩
  have e := congrArg (Int.cast : ℤ → ZMod 7) hLR
  push_cast at e
  have c := congrArg cc e
  rw [cc_mul (mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ n4)) (pow_ne_zero _ n3))
      (pow_ne_zero _ hD7), cc_mul (mul_ne_zero hA (pow_ne_zero _ n4)) (pow_ne_zero _ n3),
    cc_mul hA (pow_ne_zero _ n4), cc_pow n4, cc_pow n3, cc_pow hD7,
    cc_mul (by decide) (pow_ne_zero _ hW7), cc_pow hW7] at c
  rw [show cc 4 = 1 by decide, show cc 3 = 1 by decide, show cc 8 = 0 by decide,
    show ((3 : ℕ) : ZMod 3) = 0 from rfl] at c
  linear_combination c

/-! ## The local conditions -/

lemma cancel7 {c v : ZMod 7} (hc : c ≠ 0) (h : c * v = 0) : v = 0 := (mul_eq_zero.mp h).resolve_left hc

/-- **The local conditions at 7.** For a primitive point of `H` with `w ≠ 0` and any pair
factorization `t − ηv = s η^k 2^{n₁} λ^{n₂} π₁^{n₃} π₂^{n₄} d³`, `s = ±1`, exactly one of the three
cases holds. -/
theorem local7 {t v w s : ℤ} {k n1 n2 n3 n4 : ℕ} {d : ℤ × ℤ} (hprim : Primitive t v w)
    (hH : t ^ 3 - v ^ 3 = 56 * w ^ 3) (hw : w ≠ 0) (hs : s = 1 ∨ s = -1)
    (h : LX t v = form s k n1 n2 n3 n4 d) :
    (n3 = 0 ∧ n4 = 0 ∧ (k + 2 * n2) % 3 = 2) ∨ (n4 = 0 ∧ n3 % 3 = 1 ∧ (k + 2 * n2) % 3 = 0) ∨
      (n3 = 0 ∧ n4 % 3 = 1 ∧ (k + 2 * n2) % 3 = 1) := by
  have hs7 : (s : ZMod 7) = 1 ∨ (s : ZMod 7) = -1 := by
    rcases hs with rfl | rfl <;> simp
  have hV := v_ne_zero hprim hH
  have h3 : (t : ZMod 7) ^ 3 = (v : ZMod 7) ^ 3 := by
    have e := congrArg (Int.cast : ℤ → ZMod 7) hH
    push_cast at e
    rw [show (56 : ZMod 7) = 0 by decide, zero_mul] at e
    linear_combination e
  -- the norm identity `(t − v)·N(X) = 56w³`
  have hNX : t ^ 2 + t * v + v ^ 2 = 4 ^ n1 * 3 ^ n2 * 7 ^ (n3 + n4) * znorm d ^ 3 := by
    have e := congrArg znorm h
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [znorm_form, hs2, one_mul] at e
    rw [← e]; simp only [znorm, LX]; ring
  have hN : (t - v) * (4 ^ n1 * 3 ^ n2 * 7 ^ (n3 + n4) * znorm d ^ 3) = 56 * w ^ 3 := by
    rw [← hNX]; linear_combination hH
  have hd0 : znorm d ≠ 0 := by
    intro h0
    rw [h0] at hN
    have : (56 : ℤ) * w ^ 3 = 0 := by rw [← hN]; ring
    exact hw (pow_eq_zero_iff (by norm_num) |>.mp
      ((mul_eq_zero.mp this).resolve_left (by norm_num)))
  have e2 := res r2 h
  have e4 := res r4 h
  rw [ev2.1, ev2.2] at e2
  rw [ev4.1, ev4.2] at e4
  have n2' : (2 : ZMod 7) ≠ 0 := by decide
  have n4' : (4 : ZMod 7) ≠ 0 := by decide
  have n3' : (3 : ZMod 7) ≠ 0 := by decide
  have n1' : (2 - 1 : ZMod 7) ≠ 0 := by decide
  have n3'' : (4 - 1 : ZMod 7) ≠ 0 := by decide
  have dz : ∀ {x a d : ZMod 7}, x ≠ 0 → x = (s : ZMod 7) * (a * d ^ 3) → d ≠ 0 :=
    fun {x a d} hx e hd => by
      rw [hd, zero_pow (by norm_num), mul_zero, mul_zero] at e
      exact hx e
  have az : ∀ {x a d : ZMod 7}, x ≠ 0 → x = (s : ZMod 7) * (a * d ^ 3) → a ≠ 0 :=
    fun {x a d} hx e ha => by
      rw [ha, zero_mul, mul_zero] at e
      exact hx e
  rcases cube_roots _ _ hV h3 with hT | hT | hT
  · -- `t ≡ v`: both primes above 7 are prime to `X`
    have x2 : (t : ZMod 7) - v * 2 ≠ 0 := by
      rw [hT]; intro h0; exact hV (cancel7 (c := -1) (by decide) (by rw [← h0]; ring))
    have x4 : (t : ZMod 7) - v * 4 ≠ 0 := by
      rw [hT]; intro h0; exact hV (cancel7 (c := -3) (by decide) (by rw [← h0]; ring))
    have hn4 : n4 = 0 := by
      by_contra hn; apply az x2 e2; rw [zero_pow hn]; ring
    have hn3 : n3 = 0 := by
      by_contra hn; apply az x4 e4; rw [zero_pow hn]; ring
    subst hn3 hn4
    simp only [pow_zero, mul_one] at e2 e4
    have c2 := congrArg cc e2
    have c4 := congrArg cc e4
    rw [cc_rhs hs7 (az x2 e2) (dz x2 e2)] at c2
    rw [cc_rhs hs7 (az x4 e4) (dz x4 e4)] at c4
    rw [cc_mul (mul_ne_zero (pow_ne_zero _ n2') (pow_ne_zero _ n2')) (pow_ne_zero _ n1'),
      cc_mul (pow_ne_zero _ n2') (pow_ne_zero _ n2'), cc_pow n2', cc_pow n2', cc_pow n1'] at c2
    rw [cc_mul (mul_ne_zero (pow_ne_zero _ n4') (pow_ne_zero _ n2')) (pow_ne_zero _ n3''),
      cc_mul (pow_ne_zero _ n4') (pow_ne_zero _ n2'), cc_pow n4', cc_pow n2', cc_pow n3''] at c4
    rw [hT, show (v : ZMod 7) - v * 2 = -1 * v by ring,
      cc_mul (by decide) hV] at c2
    rw [hT, show (v : ZMod 7) - v * 4 = -3 * v by ring, cc_mul (by decide) hV] at c4
    rw [show cc (-1) = 0 by decide, show cc 2 = 2 by decide, show cc (2 - 1) = 0 by decide] at c2
    rw [show cc (-3) = 1 by decide, show cc 4 = 1 by decide, show cc 2 = 2 by decide,
      show cc (4 - 1) = 1 by decide] at c4
    left
    refine ⟨rfl, rfl, ?_⟩
    have key : ∀ a b c e : ZMod 3, 0 + e = a * 2 + b * 2 + c * 0 → 1 + e = a * 1 + b * 2 + c * 1 →
        a + 2 * c = 2 := by decide
    have := key _ _ _ _ c2 c4
    have h' : ((k + 2 * n2 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := by push_cast; exact this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h'
  · -- `t ≡ 2v`: `π₂ ∣ X`, `π₁ ∤ X`
    have x4 : (t : ZMod 7) - v * 4 ≠ 0 := by
      rw [hT]; intro h0; exact hV (cancel7 (c := -2) (by decide) (by rw [← h0]; ring))
    have hA : ((t - v : ℤ) : ZMod 7) ≠ 0 := by
      push_cast; rw [hT]; intro h0; exact hV (cancel7 (c := 1) (by decide) (by rw [← h0]; ring))
    have hn3 : n3 = 0 := by
      by_contra hn; apply az x4 e4; rw [zero_pow hn]; ring
    subst hn3
    obtain ⟨hm, hcc⟩ := val7 hA hd0 hw hN
    simp only [pow_zero, mul_one, zero_add] at e4 hm
    have c4 := congrArg cc e4
    rw [cc_rhs hs7 (az x4 e4) (dz x4 e4)] at c4
    rw [cc_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n4') (pow_ne_zero _ n2'))
        (pow_ne_zero _ n3'')) (pow_ne_zero _ n4'),
      cc_mul (mul_ne_zero (pow_ne_zero _ n4') (pow_ne_zero _ n2')) (pow_ne_zero _ n3''),
      cc_mul (pow_ne_zero _ n4') (pow_ne_zero _ n2'), cc_pow n4', cc_pow n2', cc_pow n3'',
      cc_pow n4'] at c4
    rw [hT, show (2 * v : ZMod 7) - v * 4 = -2 * v by ring, cc_mul (by decide) hV] at c4
    rw [show cc (-2) = 2 by decide, show cc 4 = 1 by decide, show cc 2 = 2 by decide,
      show cc (4 - 1) = 1 by decide] at c4
    push_cast at hcc
    rw [hT, show (2 * v : ZMod 7) - v = 1 * v by ring, cc_mul (by decide) hV,
      show cc 1 = 0 by decide] at hcc
    have hn4 : ((n4 : ℕ) : ZMod 3) = 1 := by
      have : ((n4 : ℕ) : ZMod 3) = ((n4 % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod n4 3).symm
      rw [this, hm]; rfl
    right; right
    refine ⟨rfl, hm, ?_⟩
    have key : ∀ a b c e f : ZMod 3, f = 1 → 2 + e = a * 1 + b * 2 + c * 1 + f * 1 →
        0 + e + b + c = 0 → a + 2 * c = 1 := by decide
    have := key _ _ _ _ _ hn4 c4 hcc
    have h' : ((k + 2 * n2 : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3) := by push_cast; exact this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h'
  · -- `t ≡ 4v`: `π₁ ∣ X`, `π₂ ∤ X`
    have x2 : (t : ZMod 7) - v * 2 ≠ 0 := by
      rw [hT]; intro h0; exact hV (cancel7 (c := 2) (by decide) (by rw [← h0]; ring))
    have hA : ((t - v : ℤ) : ZMod 7) ≠ 0 := by
      push_cast; rw [hT]; intro h0; exact hV (cancel7 (c := 3) (by decide) (by rw [← h0]; ring))
    have hn4 : n4 = 0 := by
      by_contra hn; apply az x2 e2; rw [zero_pow hn]; ring
    subst hn4
    obtain ⟨hm, hcc⟩ := val7 hA hd0 hw hN
    simp only [pow_zero, mul_one, add_zero] at e2 hm
    have c2 := congrArg cc e2
    rw [cc_rhs hs7 (az x2 e2) (dz x2 e2)] at c2
    rw [cc_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n2') (pow_ne_zero _ n2'))
        (pow_ne_zero _ n1')) (pow_ne_zero _ n4'),
      cc_mul (mul_ne_zero (pow_ne_zero _ n2') (pow_ne_zero _ n2')) (pow_ne_zero _ n1'),
      cc_mul (pow_ne_zero _ n2') (pow_ne_zero _ n2'), cc_pow n2', cc_pow n2', cc_pow n1',
      cc_pow n4'] at c2
    rw [hT, show (4 * v : ZMod 7) - v * 2 = 2 * v by ring, cc_mul (by decide) hV] at c2
    rw [show cc 2 = 2 by decide, show cc 4 = 1 by decide, show cc (2 - 1) = 0 by decide] at c2
    push_cast at hcc
    rw [hT, show (4 * v : ZMod 7) - v = 3 * v by ring, cc_mul (by decide) hV,
      show cc 3 = 1 by decide] at hcc
    have hn3 : ((n3 : ℕ) : ZMod 3) = 1 := by
      have : ((n3 : ℕ) : ZMod 3) = ((n3 % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod n3 3).symm
      rw [this, hm]; rfl
    right; left
    refine ⟨rfl, hm, ?_⟩
    have key : ∀ a b c e f : ZMod 3, f = 1 → 2 + e = a * 2 + b * 2 + c * 0 + f * 1 →
        1 + e + b + c = 0 → a + 2 * c = 0 := by decide
    have := key _ _ _ _ _ hn3 c2 hcc
    have h' : ((k + 2 * n2 : ℕ) : ZMod 3) = ((0 : ℕ) : ZMod 3) := by push_cast; exact this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h'


/-! ## The Kummer class of `f = (t − ηv)/(t − v)` -/

section Class

variable {R : Type*} [CommRing R] [IsDomain R] {z : R}

omit [IsDomain R] in
lemma conj_pi1 (hz : z ^ 2 + z + 1 = 0) : ev (z ^ 2) pi1 = ev z pi2 := by
  simp only [ev, pi1, pi2]; push_cast; linear_combination (-2 : R) * hz

omit [IsDomain R] in
lemma conj_pi2 (hz : z ^ 2 + z + 1 = 0) : ev (z ^ 2) pi2 = ev z pi1 := by
  simp only [ev, pi1, pi2]; push_cast; linear_combination (2 : R) * hz

omit [IsDomain R] in
lemma conj_lam (hz : z ^ 2 + z + 1 = 0) : z ^ 2 - 1 = -z ^ 2 * (z - 1) := by
  linear_combination (z - 1) * hz

omit [IsDomain R] in
lemma pi_mul (hz : z ^ 2 + z + 1 = 0) : ev z pi1 * ev z pi2 = 7 := by
  simp only [ev, pi1, pi2]; push_cast; linear_combination (-4 : R) * hz

/-- **The class bound.** Under the conclusion of `local7`, `(t − ηv)·δ³ = (t − v)·c·γ³` with
`c ∈ {η²·7², π₁, η·π₂}` and `δ ≠ 0`. -/
theorem class_R (hz : z ^ 2 + z + 1 = 0) (h7 : (7 : R) ≠ 0) (h2 : (2 : R) ≠ 0)
    {t v w s : ℤ} {k n1 n2 n3 n4 : ℕ} {d : ℤ × ℤ} (hs : s = 1 ∨ s = -1)
    (hH : t ^ 3 - v ^ 3 = 56 * w ^ 3) (hw : (w : R) ≠ 0) (h : LX t v = form s k n1 n2 n3 n4 d)
    (hc : (n3 = 0 ∧ n4 = 0 ∧ (k + 2 * n2) % 3 = 2) ∨ (n4 = 0 ∧ n3 % 3 = 1 ∧ (k + 2 * n2) % 3 = 0) ∨
      (n3 = 0 ∧ n4 % 3 = 1 ∧ (k + 2 * n2) % 3 = 1)) :
    ∃ c γ δ : R, (c = z ^ 2 * 49 ∨ c = ev z pi1 ∨ c = z * ev z pi2) ∧ δ ≠ 0 ∧
      ev z (LX t v) * δ ^ 3 = ((t - v : ℤ) : R) * c * γ ^ 3 := by
  have hX : ev z (LX t v) = s * ((z ^ k * 2 ^ n1 * (z - 1) ^ n2 * ev z pi1 ^ n3 *
      ev z pi2 ^ n4) * ev z d ^ 3) := by rw [h, ev_form hz]
  have hXb : ev (z ^ 2) (LX t v) = s * (((z ^ 2) ^ k * 2 ^ n1 *
      ((-1) ^ n2 * (z ^ 2) ^ n2 * (z - 1) ^ n2) * ev z pi2 ^ n3 * ev z pi1 ^ n4) *
      ev (z ^ 2) d ^ 3) := by
    rw [h, ev_form (root_sq hz), conj_pi1 hz, conj_pi2 hz, conj_lam hz, mul_pow, neg_pow]
  have hnorm : ((t - v : ℤ) : R) * (ev z (LX t v) * ev (z ^ 2) (LX t v)) = 56 * (w : R) ^ 3 := by
    rw [ev_norm hz]
    have e : (t - v) * znorm (LX t v) = 56 * w ^ 3 := by
      simp only [znorm, LX]; linear_combination hH
    have e' := congrArg (Int.cast : ℤ → R) e
    push_cast at e' ⊢
    exact e'
  have hs2 : (s : R) ^ 2 = 1 := by rcases hs with rfl | rfl <;> simp
  obtain ⟨σ, hσ⟩ : ∃ σ : R, σ = (s : R) ^ 3 * (-1) ^ n2 := ⟨_, rfl⟩
  have hσ3 : σ ^ 3 = σ := by
    have e2 : σ ^ 2 = 1 := by
      rw [hσ, mul_pow, ← pow_mul, ← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul, hs2,
        one_pow, one_mul, mul_comm n2 2, pow_mul]
      norm_num
    calc σ ^ 3 = σ * σ ^ 2 := by ring
      _ = σ := by rw [e2, mul_one]
  obtain ⟨M, hM⟩ : ∃ M : R, M = 2 ^ n1 * (z - 1) ^ n2 * ev z d ^ 2 * ev (z ^ 2) d := ⟨_, rfl⟩
  have hY : ev z (LX t v) * (56 * (w : R) ^ 3) = ((t - v : ℤ) : R) * (σ * z ^ (4 * k + 2 * n2) *
      ev z pi1 ^ (2 * n3 + n4) * ev z pi2 ^ (n3 + 2 * n4) * M ^ 3) := by
    rw [← hnorm, hσ, hM]
    rw [hX, hXb]
    ring
  rcases hc with ⟨rfl, rfl, hk⟩ | ⟨rfl, hn3, hk⟩ | ⟨rfl, hn4, hk⟩
  · obtain ⟨q, hq⟩ : ∃ q, 4 * k + 2 * n2 = 2 + 3 * q := ⟨(4 * k + 2 * n2 - 2) / 3, by omega⟩
    refine ⟨z ^ 2 * 49, σ * (z ^ q * M), 2 * 7 * w, Or.inl rfl,
      mul_ne_zero (mul_ne_zero h2 h7) hw, ?_⟩
    rw [mul_pow σ, hσ3, show ev z (LX t v) * (2 * 7 * (w : R)) ^ 3 =
      ev z (LX t v) * (56 * (w : R) ^ 3) * 49 by ring, hY, hq]
    ring
  · obtain ⟨q', rfl⟩ : ∃ q', n3 = 1 + 3 * q' := ⟨n3 / 3, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, 4 * k + 2 * n2 = 3 * q := ⟨(4 * k + 2 * n2) / 3, by omega⟩
    refine ⟨ev z pi1, σ * (z ^ q * ev z pi1 ^ (2 * q') * ev z pi2 ^ q' * M), 2 * w,
      Or.inr (Or.inl rfl), mul_ne_zero h2 hw, ?_⟩
    apply mul_left_cancel₀ h7
    rw [mul_pow σ, hσ3, show (7 : R) * (ev z (LX t v) * (2 * (w : R)) ^ 3) =
      ev z (LX t v) * (56 * (w : R) ^ 3) by ring, hY, hq, ← pi_mul hz]
    ring
  · obtain ⟨q', rfl⟩ : ∃ q', n4 = 1 + 3 * q' := ⟨n4 / 3, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, 4 * k + 2 * n2 = 1 + 3 * q := ⟨(4 * k + 2 * n2 - 1) / 3, by omega⟩
    refine ⟨z * ev z pi2, σ * (z ^ q * ev z pi1 ^ q' * ev z pi2 ^ (2 * q') * M), 2 * w,
      Or.inr (Or.inr rfl), mul_ne_zero h2 hw, ?_⟩
    apply mul_left_cancel₀ h7
    rw [mul_pow σ, hσ3, show (7 : R) * (ev z (LX t v) * (2 * (w : R)) ^ 3) =
      ev z (LX t v) * (56 * (w : R) ^ 3) by ring, hY, hq, ← pi_mul hz]
    ring

omit [IsDomain R] in
/-- **The representatives are attained.** `(t, v, w) = (−2, −4, 1)` (the point `S = G + T`),
`(4, 2, 1)` (the point `−S`) and `(73, 17, 19)` lie on `H` and have the classes `π₁`, `η·π₂`
and `η²·7²`. -/
theorem reps (hz : z ^ 2 + z + 1 = 0) :
    (-2 : ℤ) ^ 3 - (-4) ^ 3 = 56 * 1 ^ 3 ∧ (4 : ℤ) ^ 3 - 2 ^ 3 = 56 * 1 ^ 3 ∧
      (73 : ℤ) ^ 3 - 17 ^ 3 = 56 * 19 ^ 3 ∧
      ev z (LX (-2) (-4)) * 1 ^ 3 = (((-2) - (-4) : ℤ) : R) * ev z pi1 * (-1) ^ 3 ∧
      ev z (LX 4 2) * 1 ^ 3 = ((4 - 2 : ℤ) : R) * (z * ev z pi2) * (-1) ^ 3 ∧
      ev z (LX 73 17) * 14 ^ 3 = ((73 - 17 : ℤ) : R) * (z ^ 2 * 49) * (5 + 3 * z) ^ 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    simp only [ev, LX, pi1, pi2] <;> push_cast
  · ring
  · linear_combination (4 : R) * hz
  · linear_combination (2744 : R) * (-27 * z ^ 3 - 108 * z ^ 2 - 90 * z + 73) * hz

end Class

-- As in Mathlib's `fermatLastTheoremThree`: instance synthesis for `CyclotomicField 3 ℚ`.
set_option backward.isDefEq.respectTransparency false in
/-- **The φ-Kummer class of a point of `ker κ`.** Every rational point of `E` with `κ(P) = 0` is
`φ̂(t : v : w)` for a primitive point of `H` with `w ≠ 0` and `t ≠ v`, and in
`ℤ[η] = 𝓞(ℚ(ζ₃))` the class of `f = (t − ηv)/(t − v)` is `η²·7²`, `π₁` or `η·π₂`:
`(t − ηv)·δ³ = (t − v)·c·γ³` with `δ ≠ 0`. -/
theorem kummer_class {x y : ℚ} (h : ExclusiveDiagonalMW.E.Nonsingular x y)
    (hk : ExclusiveDiagonalKummer.kappa (.some x y h) = 0) :
    ∃ t v w : ℤ, Primitive t v w ∧ w ≠ 0 ∧ t ^ 3 - v ^ 3 = 56 * w ^ 3 ∧ t ≠ v ∧
      x = (t * v : ℚ) / w ^ 2 ∧ y = ((t : ℚ) ^ 3 + v ^ 3) / (2 * w ^ 3) ∧
      ∃ c γ δ : 𝓞 (CyclotomicField 3 ℚ),
        (c = (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger ^ 2 * 49 ∨
          c = ev (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger pi1 ∨
          c = (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger *
            ev (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger pi2) ∧
        δ ≠ 0 ∧
        ((t : 𝓞 (CyclotomicField 3 ℚ)) -
          v * (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger) * δ ^ 3 =
          ((t - v : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) * c * γ ^ 3 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  obtain ⟨t, v, w, hp, hw, hH, hx, hy⟩ := lift_H h hk
  have htv : t ≠ v := by
    rintro rfl
    have : (56 : ℤ) * w ^ 3 = 0 := by rw [← hH]; ring
    exact hw (pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left (by norm_num)))
  obtain ⟨s, k, n1, n2, n3, n4, d, hs, hf⟩ := pair_form hζ hp hH hw
  have hc := local7 hp hH hw hs hf
  obtain ⟨c, γ, δ, hcs, hδ, he⟩ := class_R (RectangleQuotientRankFactorization.eta_rel hζ)
    (by norm_num) (by norm_num) hs hH (by exact_mod_cast hw) hf hc
  refine ⟨t, v, w, hp, hw, hH, htv, hx, hy, c, γ, δ, hcs, hδ, ?_⟩
  rw [← he, ev_LX']

end OMA.SemiMagicCubes.ExclusiveDiagonalSelmer

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalSelmer.pair_form
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalSelmer.local7
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalSelmer.class_R
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalSelmer.reps
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalSelmer.kummer_class
