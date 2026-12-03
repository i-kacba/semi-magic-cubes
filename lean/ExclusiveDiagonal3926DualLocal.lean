import ExclusiveDiagonal3926Dual

/-! # Local conditions at 2 and 151 for the dual descent on `H : a³ − b³ = 31408 w³`

`ExclusiveDiagonal3926Dual.pair_form31408` writes, for a primitive point of `H` with `w ≠ 0`,
`a − ηb = s η^k 2^{n₁} λ^{n₂} π₁₃^{n₃} π̄₁₃^{n₄} π₁₅₁^{n₅} π̄₁₅₁^{n₆} d³` with `s = ±1` and `2 ∤ d`
(`LX a b = form6 s k n₁ … n₆ d`). This file proves, with no hypothesis:

* `local2`: `k + 2n₂ + 2n₃ + n₄ + 2n₅ + n₆ ≡ 2 (mod 3)`. The 2-free part of `a − ηb` has
  residue `η²` in `𝔽₄ = ℤ[η]/2`: either `a, b` are odd and `n₁ = 0`, or `a = 2a'`, `b = 2b'`
  with `a', b'` odd and `n₁ = 1`. The residues of `η, λ, π₁₃, π̄₁₃, π₁₅₁, π̄₁₅₁` are
  `η, η², η², η, η², η`, and `𝔽₄* = ⟨η⟩` has order 3 (`flog`).
* `local151`: `k + 2n₂ + n₃ + 2n₄ + n₅ + 2n₆ ≡ 2 (mod 3)`. Reduce at the two primes above 151
  (`η ↦ 32` and `η ↦ 118` in `𝔽₁₅₁`). Compare the cubic character `cc x = log (x⁵⁰)` of both
  sides, and also the 151-adic part of `(a − b)·N(a − ηb) = 31408 w³` (`val151`), in the three
  cases `a ≡ b`, `a ≡ 32b`, `a ≡ 118b`.

With `κ' = k + 2n₂`, `e₁₃ = n₄ − n₃`, `e₁₅₁ = n₆ − n₅` the conditions read
`κ' + e₁₃ + e₁₅₁ ≡ 2` and `κ' + 2e₁₃ + 2e₁₅₁ ≡ 2`, i.e. `κ' ≡ 2` and `e₁₃ + e₁₅₁ ≡ 0`
(the README rows `(1,1,1)` and `(2,1,1)`). -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal3926DualLocal

open RectangleQuotientRankDual ExclusiveDiagonalPhi ExclusiveDiagonalSelmer ExclusiveDiagonal3926Dual

/-! ## Pair identities -/

lemma zpw_twoP (n : ℕ) : zpw twoP n = (2 ^ n, 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zpw, ih]; ext <;> simp [zmul, twoP, pow_succ]

lemma zmul_scalar (x : ℤ × ℤ) (c : ℤ) : zmul x (c, 0) = zsmul c x := by
  ext <;> simp [zmul, zsmul] <;> ring

lemma zmul_zsmul_left (c : ℤ) (x y : ℤ × ℤ) : zmul (zsmul c x) y = zsmul c (zmul x y) := by
  ext <;> simp [zmul, zsmul] <;> ring

/-- The 2-power of `form6` splits off as a scalar. -/
lemma form6_two (s : ℤ) (k n1 n2 n3 n4 n5 n6 : ℕ) (d : ℤ × ℤ) :
    form6 s k n1 n2 n3 n4 n5 n6 d = zsmul (2 ^ n1) (form6 s k 0 n2 n3 n4 n5 n6 d) := by
  simp only [form6, zpw_twoP, zmul_scalar, zmul_zsmul_left, pow_zero]
  ext <;> simp [zsmul] <;> ring

/-! ## The residue field `𝔽₄` at the inert prime 2 -/

/-- Pairs modulo 2, multiplied as `x₁ + x₂η` with `η² = −1 − η`: the field `𝔽₄`. -/
def fmul (x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Reduction of a pair modulo 2. -/
def red2 (x : ℤ × ℤ) : ZMod 2 × ZMod 2 := ((x.1 : ZMod 2), (x.2 : ZMod 2))

lemma red2_zmul (x y : ℤ × ℤ) : red2 (zmul x y) = fmul (red2 x) (red2 y) := by
  simp only [red2, zmul, fmul]; push_cast; rfl

/-- The exponent of `η` of an element of `𝔽₄* = {1, η, η²}`; `η² = 1 + η` is the pair `(1, 1)`. -/
def flog (x : ZMod 2 × ZMod 2) : ZMod 3 :=
  if x = (0, 1) then 1 else if x = (1, 1) then 2 else 0

lemma flog_mul : ∀ x y : ZMod 2 × ZMod 2, x ≠ 0 → y ≠ 0 →
    fmul x y ≠ 0 ∧ flog (fmul x y) = flog x + flog y := by decide

/-- `fl x = flog (x mod 2)`, a homomorphism on pairs prime to 2. -/
def fl (x : ℤ × ℤ) : ZMod 3 := flog (red2 x)

lemma fl_mul {x y : ℤ × ℤ} (hx : red2 x ≠ 0) (hy : red2 y ≠ 0) :
    red2 (zmul x y) ≠ 0 ∧ fl (zmul x y) = fl x + fl y := by
  unfold fl; rw [red2_zmul]; exact flog_mul _ _ hx hy

lemma fl_pow {x : ℤ × ℤ} (hx : red2 x ≠ 0) (n : ℕ) :
    red2 (zpw x n) ≠ 0 ∧ fl (zpw x n) = n * fl x := by
  induction n with
  | zero => exact ⟨by show red2 ((1, 0) : ℤ × ℤ) ≠ 0; decide, by simp [fl, zpw, red2, flog]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := fl_mul ih.1 hx
    refine ⟨h1, ?_⟩
    rw [zpw, h2, ih.2]; push_cast; ring

lemma fl_cube {d : ℤ × ℤ} (hd : red2 d ≠ 0) : red2 (zcube d) ≠ 0 ∧ fl (zcube d) = 0 := by
  obtain ⟨h1, h2⟩ := fl_mul hd hd
  obtain ⟨h3, h4⟩ := fl_mul hd h1
  refine ⟨h3, ?_⟩
  rw [zcube, h4, h2]
  have : ∀ t : ZMod 3, t + (t + t) = 0 := by decide
  exact this _

lemma red2_d {d : ℤ × ℤ} (hd : ¬ ((2 : ℤ) ∣ d.1 ∧ (2 : ℤ) ∣ d.2)) : red2 d ≠ 0 := by
  intro h0
  apply hd
  have h1 : (d.1 : ZMod 2) = 0 := congrArg Prod.fst h0
  have h2 : (d.2 : ZMod 2) = 0 := congrArg Prod.snd h0
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2⟩

/-- The `𝔽₄`-logarithm of the 2-free part of `form6`. -/
lemma fl_form6 {s : ℤ} (hs : s = 1 ∨ s = -1) (k n2 n3 n4 n5 n6 : ℕ) {d : ℤ × ℤ}
    (hd : red2 d ≠ 0) :
    red2 (form6 s k 0 n2 n3 n4 n5 n6 d) ≠ 0 ∧
      fl (form6 s k 0 n2 n3 n4 n5 n6 d) = ((k + 2 * n2 + 2 * n3 + n4 + 2 * n5 + n6 : ℕ) : ZMod 3) := by
  have ne : red2 etaP ≠ 0 := by decide
  have nt : red2 (zpw twoP 0) ≠ 0 := by decide
  have nl : red2 lamP ≠ 0 := by decide
  have n13 : red2 p13 ≠ 0 := by decide
  have n13b : red2 p13b ≠ 0 := by decide
  have n151 : red2 p151 ≠ 0 := by decide
  have n151b : red2 p151b ≠ 0 := by decide
  obtain ⟨a1, b1⟩ := fl_pow ne k
  obtain ⟨a2, b2⟩ := fl_pow nl n2
  obtain ⟨a3, b3⟩ := fl_pow n13 n3
  obtain ⟨a4, b4⟩ := fl_pow n13b n4
  obtain ⟨a5, b5⟩ := fl_pow n151 n5
  obtain ⟨a6, b6⟩ := fl_pow n151b n6
  obtain ⟨a7, b7⟩ := fl_cube hd
  obtain ⟨c1, e1⟩ := fl_mul a1 nt
  obtain ⟨c2, e2⟩ := fl_mul c1 a2
  obtain ⟨c3, e3⟩ := fl_mul c2 a3
  obtain ⟨c4, e4⟩ := fl_mul c3 a4
  obtain ⟨c5, e5⟩ := fl_mul c4 a5
  obtain ⟨c6, e6⟩ := fl_mul c5 a6
  obtain ⟨c7, e7⟩ := fl_mul c6 a7
  have hs2 : ∀ x : ℤ × ℤ, red2 (zsmul s x) = red2 x := by
    intro x
    have : (s : ZMod 2) = 1 := by rcases hs with rfl | rfl <;> decide
    simp only [red2, zsmul]; push_cast; rw [this, one_mul, one_mul]
  have hz : form6 s k 0 n2 n3 n4 n5 n6 d = zsmul s (zmul (zmul (zmul (zmul (zmul (zmul (zmul
      (zpw etaP k) (zpw twoP 0)) (zpw lamP n2)) (zpw p13 n3)) (zpw p13b n4)) (zpw p151 n5))
      (zpw p151b n6)) (zcube d)) := rfl
  refine ⟨by rw [hz, hs2]; exact c7, ?_⟩
  rw [hz, fl, hs2, ← fl, e7, e6, e5, e4, e3, e2, e1, b1, b2, b3, b4, b5, b6, b7]
  have v1 : fl etaP = 1 := by decide
  have v0 : fl (zpw twoP 0) = 0 := by decide
  have vl : fl lamP = 2 := by decide
  have v13 : fl p13 = 2 := by decide
  have v13b : fl p13b = 1 := by decide
  have v151 : fl p151 = 2 := by decide
  have v151b : fl p151b = 1 := by decide
  rw [v1, v0, vl, v13, v13b, v151, v151b]
  push_cast; ring

/-! ## Parity on `H` -/

lemma par_ab {a b w : ℤ} (hH : a ^ 3 - b ^ 3 = 31408 * w ^ 3) : (a : ZMod 2) = b := by
  have e := congrArg (Int.cast : ℤ → ZMod 2) hH
  push_cast at e
  rw [show (31408 : ZMod 2) = 0 by decide, zero_mul] at e
  have key : ∀ x y : ZMod 2, x ^ 3 - y ^ 3 = 0 → x = y := by decide
  exact key _ _ e

lemma zmod2_eq_zero {x : ℤ} : (x : ZMod 2) = 0 ↔ (2 : ℤ) ∣ x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd x 2

/-- If `a` and `b` are even, then `a/2` and `b/2` are odd. -/
lemma half_odd {a' b' w : ℤ} (hprim : Primitive (2 * a') (2 * b') w)
    (hH : (2 * a') ^ 3 - (2 * b') ^ 3 = 31408 * w ^ 3) :
    (a' : ZMod 2) = 1 ∧ (b' : ZMod 2) = 1 := by
  have h' : a' ^ 3 - b' ^ 3 = 3926 * w ^ 3 := by
    have : (8 : ℤ) * (a' ^ 3 - b' ^ 3) = 8 * (3926 * w ^ 3) := by linear_combination hH
    exact mul_left_cancel₀ (by norm_num) this
  have hab : (a' : ZMod 2) = b' := by
    have e := congrArg (Int.cast : ℤ → ZMod 2) h'
    push_cast at e
    rw [show (3926 : ZMod 2) = 0 by decide, zero_mul] at e
    have key : ∀ x y : ZMod 2, x ^ 3 - y ^ 3 = 0 → x = y := by decide
    exact key _ _ e
  have odd : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  by_cases ha : (a' : ZMod 2) = 0
  · exfalso
    obtain ⟨a'', rfl⟩ := zmod2_eq_zero.mp ha
    obtain ⟨b'', rfl⟩ := zmod2_eq_zero.mp (hab ▸ ha)
    have h4 : (4 : ℤ) * (a'' ^ 3 - b'' ^ 3) = 1963 * w ^ 3 := by
      have : (2 : ℤ) * (4 * (a'' ^ 3 - b'' ^ 3)) = 2 * (1963 * w ^ 3) := by linear_combination h'
      exact mul_left_cancel₀ (by norm_num) this
    have hw : (w : ZMod 2) = 0 := by
      have e := congrArg (Int.cast : ℤ → ZMod 2) h4
      push_cast at e
      rw [show (4 : ZMod 2) = 0 by decide, zero_mul, show (1963 : ZMod 2) = 1 by decide,
        one_mul] at e
      exact pow_eq_zero_iff (by norm_num) |>.mp e.symm
    exact hprim 2 Nat.prime_two ⟨⟨2 * a'', by ring⟩, ⟨2 * b'', by ring⟩, zmod2_eq_zero.mp hw⟩
  · exact ⟨odd _ ha, hab ▸ odd _ ha⟩

/-- **The local condition at 2.** -/
theorem local2 {a b w s : ℤ} {k n1 n2 n3 n4 n5 n6 : ℕ} {d : ℤ × ℤ} (hprim : Primitive a b w)
    (hH : a ^ 3 - b ^ 3 = 31408 * w ^ 3) (hs : s = 1 ∨ s = -1)
    (hd : ¬ ((2 : ℤ) ∣ d.1 ∧ (2 : ℤ) ∣ d.2)) (h : LX a b = form6 s k n1 n2 n3 n4 n5 n6 d) :
    (k + 2 * n2 + 2 * n3 + n4 + 2 * n5 + n6) % 3 = 2 := by
  obtain ⟨hYnz, hYfl⟩ := fl_form6 hs k n2 n3 n4 n5 n6 (red2_d hd)
  set Y := form6 s k 0 n2 n3 n4 n5 n6 d with hYdef
  rw [form6_two, ← hYdef] at h
  have h1 : a = 2 ^ n1 * Y.1 := congrArg Prod.fst h
  have h2 : -b = 2 ^ n1 * Y.2 := congrArg Prod.snd h
  have hpar := par_ab hH
  have odd : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  -- the 2-free part has residue `(1, 1) = η²`
  have hY11 : red2 Y = (1, 1) := by
    rcases Nat.eq_zero_or_pos n1 with hn | hn
    · subst hn
      rw [pow_zero, one_mul] at h1 h2
      have ha : (a : ZMod 2) ≠ 0 := by
        intro ha
        apply hYnz
        have hb : (b : ZMod 2) = 0 := hpar ▸ ha
        simp only [red2, ← h1, ← h2]
        push_cast
        rw [ha, hb, neg_zero]; rfl
      have hb : (b : ZMod 2) ≠ 0 := hpar ▸ ha
      simp only [red2, ← h1, ← h2]
      push_cast
      rw [odd _ ha, odd _ hb]; rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
      have ha2 : a = 2 * (2 ^ m * Y.1) := by rw [h1]; ring
      have hb2 : b = 2 * (2 ^ m * -Y.2) := by linear_combination -h2
      have hprim' : Primitive (2 * (2 ^ m * Y.1)) (2 * (2 ^ m * -Y.2)) w := by
        rw [← ha2, ← hb2]; exact hprim
      have hH' : (2 * (2 ^ m * Y.1)) ^ 3 - (2 * (2 ^ m * -Y.2)) ^ 3 = 31408 * w ^ 3 := by
        rw [← ha2, ← hb2]; exact hH
      obtain ⟨oa, ob⟩ := half_odd hprim' hH'
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp only [pow_zero, one_mul] at oa ob
        simp only [red2]
        push_cast at ob ⊢
        rw [oa, show ((Y.2 : ℤ) : ZMod 2) = -(-(Y.2 : ZMod 2)) by ring, ob]; rfl
      · exfalso
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_lt hm
        have : ((2 ^ (0 + m' + 1) * Y.1 : ℤ) : ZMod 2) = 0 := by
          push_cast; rw [pow_succ, show (2 : ZMod 2) = 0 by decide]; ring
        rw [this] at oa
        exact absurd oa (by decide)
  rw [fl, hY11, show flog (1, 1) = 2 by decide] at hYfl
  have h' : ((k + 2 * n2 + 2 * n3 + n4 + 2 * n5 + n6 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := by
    rw [← hYfl]; rfl
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h'

/-! ## The cubic character of `𝔽₁₅₁` -/

instance fact151' : Fact (Nat.Prime 151) := ⟨by norm_num⟩

lemma mu3 : ∀ y : ZMod 151, y ^ 3 = 1 → y = 1 ∨ y = 32 ∨ y = 118 := by decide +kernel

lemma pow50_cases {x : ZMod 151} (hx : x ≠ 0) : x ^ 50 = 1 ∨ x ^ 50 = 32 ∨ x ^ 50 = 118 := by
  apply mu3
  rw [← pow_mul]
  exact ZMod.pow_card_sub_one_eq_one hx

/-- The cubic character `x ↦ log (x⁵⁰)` with `32 ↦ 1`, `118 ↦ 2`. -/
def cc (x : ZMod 151) : ZMod 3 := if x ^ 50 = 1 then 0 else if x ^ 50 = 32 then 1 else 2

lemma cc_mul {x y : ZMod 151} (hx : x ≠ 0) (hy : y ≠ 0) : cc (x * y) = cc x + cc y := by
  unfold cc
  rw [mul_pow]
  rcases pow50_cases hx with h | h | h <;> rcases pow50_cases hy with h' | h' | h' <;>
    rw [h, h'] <;> decide

lemma cc_pow {x : ZMod 151} (hx : x ≠ 0) (n : ℕ) : cc (x ^ n) = n * cc x := by
  induction n with
  | zero => simp [cc]
  | succ n ih => rw [pow_succ, cc_mul (pow_ne_zero _ hx) hx, ih]; push_cast; ring

lemma cc_rhs {s y d : ZMod 151} (hs : s = 1 ∨ s = -1) (hy : y ≠ 0) (hd : d ≠ 0) :
    cc (s * (y * d ^ 3)) = cc y := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
  have hcs : cc s = 0 := by rcases hs with rfl | rfl <;> decide
  rw [cc_mul hs0 (mul_ne_zero hy (pow_ne_zero _ hd)), cc_mul hy (pow_ne_zero _ hd), cc_pow hd,
    hcs]
  rw [show ((3 : ℕ) : ZMod 3) = 0 from rfl]
  ring

lemma r32 : (32 : ZMod 151) ^ 2 + 32 + 1 = 0 := by decide
lemma r118 : (118 : ZMod 151) ^ 2 + 118 + 1 = 0 := by decide

lemma ev32 : ev (32 : ZMod 151) p13 = 29 ∧ ev (32 : ZMod 151) p13b = 115 ∧
    ev (32 : ZMod 151) p151 = 0 ∧ ev (32 : ZMod 151) p151b = 128 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [ev, p13, p13b, p151, p151b]; push_cast; decide)

lemma ev118 : ev (118 : ZMod 151) p13 = 115 ∧ ev (118 : ZMod 151) p13b = 29 ∧
    ev (118 : ZMod 151) p151 = 128 ∧ ev (118 : ZMod 151) p151b = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [ev, p13, p13b, p151, p151b]; push_cast; decide)

/-- The residue of the pair identity at a root `r` of `r² + r + 1` in `𝔽₁₅₁`. -/
lemma res151 {r : ZMod 151} (hr : r ^ 2 + r + 1 = 0) {a b s : ℤ} {k n1 n2 n3 n4 n5 n6 : ℕ}
    {d : ℤ × ℤ} (h : LX a b = form6 s k n1 n2 n3 n4 n5 n6 d) :
    (a : ZMod 151) - b * r = s * ((r ^ k * 2 ^ n1 * (r - 1) ^ n2 * ev r p13 ^ n3 *
      ev r p13b ^ n4 * ev r p151 ^ n5 * ev r p151b ^ n6) * ev r d ^ 3) := by
  have := congrArg (ev r) h
  rwa [ev_LX', ev_form6 hr] at this

lemma cube_roots151 (a b : ZMod 151) (hb : b ≠ 0) (h : a ^ 3 = b ^ 3) :
    a = b ∨ a = 32 * b ∨ a = 118 * b := by
  have hy : (a * b⁻¹) ^ 3 = 1 := by rw [mul_pow, h, inv_pow, mul_inv_cancel₀ (pow_ne_zero 3 hb)]
  rcases mu3 _ hy with e | e | e
  · left; rw [← one_mul b, ← e, mul_assoc, inv_mul_cancel₀ hb, mul_one]
  · right; left; rw [← e, mul_assoc, inv_mul_cancel₀ hb, mul_one]
  · right; right; rw [← e, mul_assoc, inv_mul_cancel₀ hb, mul_one]

/-- `151 ∤ b` on a primitive point of `H`. -/
lemma b_ne_zero151 {a b w : ℤ} (hprim : Primitive a b w) (hH : a ^ 3 - b ^ 3 = 31408 * w ^ 3) :
    (b : ZMod 151) ≠ 0 := by
  intro hb
  have hb151 : (151 : ℤ) ∣ b := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd b 151).mp hb
  have ha0 : (a : ZMod 151) = 0 := by
    have e := congrArg (Int.cast : ℤ → ZMod 151) hH
    push_cast at e
    rw [hb, show (31408 : ZMod 151) = 0 by decide] at e
    have e3 : (a : ZMod 151) ^ 3 = 0 := by linear_combination e
    exact pow_eq_zero_iff (by norm_num) |>.mp e3
  have ha151 : (151 : ℤ) ∣ a := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 151).mp ha0
  obtain ⟨a', rfl⟩ := ha151
  obtain ⟨b', rfl⟩ := hb151
  have e0 : (151 : ℤ) * (208 * w ^ 3) = 151 * (22801 * (a' ^ 3 - b' ^ 3)) := by
    linear_combination -hH
  have e := mul_left_cancel₀ (by norm_num : (151 : ℤ) ≠ 0) e0
  have hw151 : (w : ZMod 151) = 0 := by
    have e' := congrArg (Int.cast : ℤ → ZMod 151) e
    push_cast at e'
    rw [show (22801 : ZMod 151) = 0 by decide, zero_mul] at e'
    have : (208 : ZMod 151) ≠ 0 := by decide
    exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp e').resolve_left this)
  have hw' : (151 : ℤ) ∣ w := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd w 151).mp hw151
  exact hprim 151 (by norm_num) ⟨by exact_mod_cast dvd_mul_right 151 a',
    by exact_mod_cast dvd_mul_right 151 b', by exact_mod_cast hw'⟩

/-! ## The 151-adic comparison of `(a − b)·N(X) = 31408 w³` -/

lemma uniq151 {a b : ℕ} {L R : ℤ} (h : 151 ^ a * L = 151 ^ b * R) (hL : (L : ZMod 151) ≠ 0)
    (hR : (R : ZMod 151) ≠ 0) : a = b ∧ L = R := by
  have h0 : (151 : ZMod 151) = 0 := by decide
  rcases lt_trichotomy a b with hab | rfl | hab
  · exfalso
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have : L = 151 ^ (c + 1) * R := by
      apply mul_left_cancel₀ (pow_ne_zero a (by norm_num : (151 : ℤ) ≠ 0))
      rw [h]; ring
    apply hL; rw [this]; push_cast; rw [h0]; simp
  · exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero a (by norm_num : (151 : ℤ) ≠ 0)) h⟩
  · exfalso
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have : R = 151 ^ (c + 1) * L := by
      apply mul_left_cancel₀ (pow_ne_zero b (by norm_num : (151 : ℤ) ≠ 0))
      rw [← h]; ring
    apply hR; rw [this]; push_cast; rw [h0]; simp

/-- If `A·4^{n₁}3^{n₂}13^{m₁₃}151^{m}N³ = 31408w³` with `151 ∤ A`, then `m ≡ 1 (mod 3)` and
`cc A + 2n₁ + 2m₁₃ = 0`. -/
lemma val151 {A N w : ℤ} {n1 n2 m13 m : ℕ} (hA : (A : ZMod 151) ≠ 0) (hN : N ≠ 0) (hw : w ≠ 0)
    (h : A * (4 ^ n1 * 3 ^ n2 * 13 ^ m13 * 151 ^ m * N ^ 3) = 31408 * w ^ 3) :
    m % 3 = 1 ∧ cc A + 2 * (n1 : ZMod 3) + 2 * m13 = 0 := by
  have h151 : ¬ IsUnit (151 : ℤ) := by rw [Int.isUnit_iff]; omega
  obtain ⟨f, D, hD, rfl⟩ := WfDvdMonoid.max_power_factor' hN h151
  obtain ⟨e, W, hW, rfl⟩ := WfDvdMonoid.max_power_factor' hw h151
  have hD7 : (D : ZMod 151) ≠ 0 := fun h0 =>
    hD (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd D 151).mp h0)
  have hW7 : (W : ZMod 151) ≠ 0 := fun h0 =>
    hW (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd W 151).mp h0)
  have key : 151 ^ (m + 3 * f) * (A * 4 ^ n1 * 3 ^ n2 * 13 ^ m13 * D ^ 3) =
      151 ^ (1 + 3 * e) * (208 * W ^ 3) := by
    rw [pow_add, pow_add, show (151 : ℤ) ^ (3 * f) = (151 ^ f) ^ 3 by ring,
      show (151 : ℤ) ^ (3 * e) = (151 ^ e) ^ 3 by ring]
    linear_combination h
  have n4 : (4 : ZMod 151) ≠ 0 := by decide
  have n3 : (3 : ZMod 151) ≠ 0 := by decide
  have n13 : (13 : ZMod 151) ≠ 0 := by decide
  have hL : ((A * 4 ^ n1 * 3 ^ n2 * 13 ^ m13 * D ^ 3 : ℤ) : ZMod 151) ≠ 0 := by
    push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ n4))
      (pow_ne_zero _ n3)) (pow_ne_zero _ n13)) (pow_ne_zero _ hD7)
  have hR : ((208 * W ^ 3 : ℤ) : ZMod 151) ≠ 0 := by
    push_cast
    exact mul_ne_zero (by decide) (pow_ne_zero _ hW7)
  obtain ⟨hexp, hLR⟩ := uniq151 key hL hR
  refine ⟨by omega, ?_⟩
  have e := congrArg (Int.cast : ℤ → ZMod 151) hLR
  push_cast at e
  have c := congrArg cc e
  rw [cc_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ n4)) (pow_ne_zero _ n3))
      (pow_ne_zero _ n13)) (pow_ne_zero _ hD7),
    cc_mul (mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ n4)) (pow_ne_zero _ n3))
      (pow_ne_zero _ n13),
    cc_mul (mul_ne_zero hA (pow_ne_zero _ n4)) (pow_ne_zero _ n3),
    cc_mul hA (pow_ne_zero _ n4), cc_pow n4, cc_pow n3, cc_pow n13, cc_pow hD7,
    cc_mul (by decide) (pow_ne_zero _ hW7), cc_pow hW7] at c
  rw [show cc 4 = 2 by decide, show cc 3 = 0 by decide, show cc 13 = 2 by decide,
    show cc 208 = 0 by decide, show ((3 : ℕ) : ZMod 3) = 0 from rfl] at c
  linear_combination c

/-! ## The local condition at 151 -/

lemma cancel151 {c v : ZMod 151} (hc : c ≠ 0) (h : c * v = 0) : v = 0 :=
  (mul_eq_zero.mp h).resolve_left hc

/-- **The local condition at 151.** -/
theorem local151 {a b w s : ℤ} {k n1 n2 n3 n4 n5 n6 : ℕ} {d : ℤ × ℤ} (hprim : Primitive a b w)
    (hH : a ^ 3 - b ^ 3 = 31408 * w ^ 3) (hw : w ≠ 0) (hs : s = 1 ∨ s = -1)
    (h : LX a b = form6 s k n1 n2 n3 n4 n5 n6 d) :
    (k + 2 * n2 + n3 + 2 * n4 + n5 + 2 * n6) % 3 = 2 := by
  have hs7 : (s : ZMod 151) = 1 ∨ (s : ZMod 151) = -1 := by
    rcases hs with rfl | rfl <;> simp
  have hV := b_ne_zero151 hprim hH
  have h3 : (a : ZMod 151) ^ 3 = (b : ZMod 151) ^ 3 := by
    have e := congrArg (Int.cast : ℤ → ZMod 151) hH
    push_cast at e
    rw [show (31408 : ZMod 151) = 0 by decide, zero_mul] at e
    linear_combination e
  -- the norm identity `(a − b)·N(X) = 31408 w³`
  have hNX : a ^ 2 + a * b + b ^ 2 =
      4 ^ n1 * 3 ^ n2 * 13 ^ (n3 + n4) * 151 ^ (n5 + n6) * znorm d ^ 3 := by
    have e := congrArg znorm h
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [znorm_form6, hs2, one_mul] at e
    rw [← e]; simp only [znorm, LX]; ring
  have hN : (a - b) * (4 ^ n1 * 3 ^ n2 * 13 ^ (n3 + n4) * 151 ^ (n5 + n6) * znorm d ^ 3) =
      31408 * w ^ 3 := by
    rw [← hNX]; linear_combination hH
  have hd0 : znorm d ≠ 0 := by
    intro h0
    rw [h0] at hN
    have : (31408 : ℤ) * w ^ 3 = 0 := by rw [← hN]; ring
    exact hw (pow_eq_zero_iff (by norm_num) |>.mp
      ((mul_eq_zero.mp this).resolve_left (by norm_num)))
  have e32 := res151 r32 h
  have e118 := res151 r118 h
  obtain ⟨a1, a2, a3, a4⟩ := ev32
  obtain ⟨b1, b2, b3, b4⟩ := ev118
  rw [a1, a2, a3, a4] at e32
  rw [b1, b2, b3, b4] at e118
  have dz : ∀ {x y d : ZMod 151}, x ≠ 0 → x = (s : ZMod 151) * (y * d ^ 3) → d ≠ 0 :=
    fun {x y d} hx e hd => by
      rw [hd, zero_pow (by norm_num), mul_zero, mul_zero] at e
      exact hx e
  have yz : ∀ {x y d : ZMod 151}, x ≠ 0 → x = (s : ZMod 151) * (y * d ^ 3) → y ≠ 0 :=
    fun {x y d} hx e hy => by
      rw [hy, zero_mul, mul_zero] at e
      exact hx e
  have n2' : (2 : ZMod 151) ≠ 0 := by decide
  have n32 : (32 : ZMod 151) ≠ 0 := by decide
  have n118 : (118 : ZMod 151) ≠ 0 := by decide
  have n31 : (32 - 1 : ZMod 151) ≠ 0 := by decide
  have n117 : (118 - 1 : ZMod 151) ≠ 0 := by decide
  have n29 : (29 : ZMod 151) ≠ 0 := by decide
  have n115 : (115 : ZMod 151) ≠ 0 := by decide
  have n128 : (128 : ZMod 151) ≠ 0 := by decide
  rcases cube_roots151 _ _ hV h3 with hT | hT | hT
  · -- `a ≡ b`: neither prime above 151 divides `X`
    have x32 : (a : ZMod 151) - b * 32 ≠ 0 := by
      rw [hT]; intro h0; exact hV (cancel151 (c := -31) (by decide) (by rw [← h0]; ring))
    have x118 : (a : ZMod 151) - b * 118 ≠ 0 := by
      rw [hT]; intro h0; exact hV (cancel151 (c := -117) (by decide) (by rw [← h0]; ring))
    have hn5 : n5 = 0 := by
      by_contra hn; apply yz x32 e32; rw [zero_pow hn]; ring
    have hn6 : n6 = 0 := by
      by_contra hn; apply yz x118 e118; rw [zero_pow hn]; ring
    subst hn5 hn6
    simp only [pow_zero, mul_one] at e32 e118
    have c32 := congrArg cc e32
    have c118 := congrArg cc e118
    rw [cc_rhs hs7 (yz x32 e32) (dz x32 e32)] at c32
    rw [cc_rhs hs7 (yz x118 e118) (dz x118 e118)] at c118
    rw [cc_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n32) (pow_ne_zero _ n2'))
        (pow_ne_zero _ n31)) (pow_ne_zero _ n29)) (pow_ne_zero _ n115),
      cc_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n32) (pow_ne_zero _ n2'))
        (pow_ne_zero _ n31)) (pow_ne_zero _ n29),
      cc_mul (mul_ne_zero (pow_ne_zero _ n32) (pow_ne_zero _ n2')) (pow_ne_zero _ n31),
      cc_mul (pow_ne_zero _ n32) (pow_ne_zero _ n2'), cc_pow n32, cc_pow n2', cc_pow n31,
      cc_pow n29, cc_pow n115] at c32
    rw [cc_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n118) (pow_ne_zero _ n2'))
        (pow_ne_zero _ n117)) (pow_ne_zero _ n115)) (pow_ne_zero _ n29),
      cc_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n118) (pow_ne_zero _ n2'))
        (pow_ne_zero _ n117)) (pow_ne_zero _ n115),
      cc_mul (mul_ne_zero (pow_ne_zero _ n118) (pow_ne_zero _ n2')) (pow_ne_zero _ n117),
      cc_mul (pow_ne_zero _ n118) (pow_ne_zero _ n2'), cc_pow n118, cc_pow n2', cc_pow n117,
      cc_pow n115, cc_pow n29] at c118
    rw [hT, show (b : ZMod 151) - b * 32 = -31 * b by ring, cc_mul (by decide) hV] at c32
    rw [hT, show (b : ZMod 151) - b * 118 = -117 * b by ring, cc_mul (by decide) hV] at c118
    rw [show cc (-31) = 1 by decide, show cc 32 = 2 by decide, show cc 2 = 1 by decide,
      show cc (32 - 1) = 1 by decide, show cc 29 = 0 by decide, show cc 115 = 2 by decide] at c32
    rw [show cc (-117) = 2 by decide, show cc 118 = 1 by decide, show cc 2 = 1 by decide,
      show cc (118 - 1) = 2 by decide, show cc 115 = 2 by decide, show cc 29 = 0 by decide] at c118
    have key : ∀ K N1 N2 N3 N4 B : ZMod 3,
        1 + B = K * 2 + N1 * 1 + N2 * 1 + N3 * 0 + N4 * 2 →
        2 + B = K * 1 + N1 * 1 + N2 * 2 + N3 * 2 + N4 * 0 →
        K + 2 * N2 + N3 + 2 * N4 = 2 := by decide
    have := key _ _ _ _ _ _ c32 c118
    have h' : ((k + 2 * n2 + n3 + 2 * n4 + 0 + 2 * 0 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := by
      push_cast; linear_combination this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h'
  · -- `a ≡ 32b`: `π₁₅₁ ∣ X`, `π̄₁₅₁ ∤ X`
    have x118 : (a : ZMod 151) - b * 118 ≠ 0 := by
      rw [hT]; intro h0; exact hV (cancel151 (c := -86) (by decide) (by rw [← h0]; ring))
    have hA : ((a - b : ℤ) : ZMod 151) ≠ 0 := by
      push_cast; rw [hT]; intro h0; exact hV (cancel151 (c := 31) (by decide) (by rw [← h0]; ring))
    have hn6 : n6 = 0 := by
      by_contra hn; apply yz x118 e118; rw [zero_pow hn]; ring
    subst hn6
    obtain ⟨hm, hcc⟩ := val151 hA hd0 hw hN
    simp only [pow_zero, mul_one, add_zero] at e118 hm
    have c118 := congrArg cc e118
    rw [cc_rhs hs7 (yz x118 e118) (dz x118 e118)] at c118
    rw [cc_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n118)
        (pow_ne_zero _ n2')) (pow_ne_zero _ n117)) (pow_ne_zero _ n115)) (pow_ne_zero _ n29))
        (pow_ne_zero _ n128),
      cc_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n118) (pow_ne_zero _ n2'))
        (pow_ne_zero _ n117)) (pow_ne_zero _ n115)) (pow_ne_zero _ n29),
      cc_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n118) (pow_ne_zero _ n2'))
        (pow_ne_zero _ n117)) (pow_ne_zero _ n115),
      cc_mul (mul_ne_zero (pow_ne_zero _ n118) (pow_ne_zero _ n2')) (pow_ne_zero _ n117),
      cc_mul (pow_ne_zero _ n118) (pow_ne_zero _ n2'), cc_pow n118, cc_pow n2', cc_pow n117,
      cc_pow n115, cc_pow n29, cc_pow n128] at c118
    rw [hT, show (32 * b : ZMod 151) - b * 118 = -86 * b by ring, cc_mul (by decide) hV] at c118
    rw [show cc (-86) = 0 by decide, show cc 118 = 1 by decide, show cc 2 = 1 by decide,
      show cc (118 - 1) = 2 by decide, show cc 115 = 2 by decide, show cc 29 = 0 by decide,
      show cc 128 = 1 by decide] at c118
    push_cast at hcc
    rw [hT, show (32 * b : ZMod 151) - b = 31 * b by ring, cc_mul (by decide) hV,
      show cc 31 = 1 by decide] at hcc
    have hn5 : ((n5 : ℕ) : ZMod 3) = 1 := by
      have : ((n5 : ℕ) : ZMod 3) = ((n5 % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod n5 3).symm
      rw [this, hm]; rfl
    have key : ∀ K N1 N2 N3 N4 N5 B : ZMod 3, N5 = 1 →
        0 + B = K * 1 + N1 * 1 + N2 * 2 + N3 * 2 + N4 * 0 + N5 * 1 →
        1 + B + 2 * N1 + 2 * (N3 + N4) = 0 →
        K + 2 * N2 + N3 + 2 * N4 + N5 = 2 := by decide
    have := key _ _ _ _ _ _ _ hn5 c118 hcc
    have h' : ((k + 2 * n2 + n3 + 2 * n4 + n5 + 2 * 0 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := by
      push_cast; linear_combination this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h'
  · -- `a ≡ 118b`: `π̄₁₅₁ ∣ X`, `π₁₅₁ ∤ X`
    have x32 : (a : ZMod 151) - b * 32 ≠ 0 := by
      rw [hT]; intro h0; exact hV (cancel151 (c := 86) (by decide) (by rw [← h0]; ring))
    have hA : ((a - b : ℤ) : ZMod 151) ≠ 0 := by
      push_cast; rw [hT]; intro h0
      exact hV (cancel151 (c := 117) (by decide) (by rw [← h0]; ring))
    have hn5 : n5 = 0 := by
      by_contra hn; apply yz x32 e32; rw [zero_pow hn]; ring
    subst hn5
    obtain ⟨hm, hcc⟩ := val151 hA hd0 hw hN
    simp only [pow_zero, mul_one, zero_add] at e32 hm
    have c32 := congrArg cc e32
    rw [cc_rhs hs7 (yz x32 e32) (dz x32 e32)] at c32
    rw [cc_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n32)
        (pow_ne_zero _ n2')) (pow_ne_zero _ n31)) (pow_ne_zero _ n29)) (pow_ne_zero _ n115))
        (pow_ne_zero _ n128),
      cc_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n32) (pow_ne_zero _ n2'))
        (pow_ne_zero _ n31)) (pow_ne_zero _ n29)) (pow_ne_zero _ n115),
      cc_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ n32) (pow_ne_zero _ n2'))
        (pow_ne_zero _ n31)) (pow_ne_zero _ n29),
      cc_mul (mul_ne_zero (pow_ne_zero _ n32) (pow_ne_zero _ n2')) (pow_ne_zero _ n31),
      cc_mul (pow_ne_zero _ n32) (pow_ne_zero _ n2'), cc_pow n32, cc_pow n2', cc_pow n31,
      cc_pow n29, cc_pow n115, cc_pow n128] at c32
    rw [hT, show (118 * b : ZMod 151) - b * 32 = 86 * b by ring, cc_mul (by decide) hV] at c32
    rw [show cc 86 = 0 by decide, show cc 32 = 2 by decide, show cc 2 = 1 by decide,
      show cc (32 - 1) = 1 by decide, show cc 29 = 0 by decide, show cc 115 = 2 by decide,
      show cc 128 = 1 by decide] at c32
    push_cast at hcc
    rw [hT, show (118 * b : ZMod 151) - b = 117 * b by ring, cc_mul (by decide) hV,
      show cc 117 = 2 by decide] at hcc
    have hn6 : ((n6 : ℕ) : ZMod 3) = 1 := by
      have : ((n6 : ℕ) : ZMod 3) = ((n6 % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod n6 3).symm
      rw [this, hm]; rfl
    have key : ∀ K N1 N2 N3 N4 N6 B : ZMod 3, N6 = 1 →
        0 + B = K * 2 + N1 * 1 + N2 * 1 + N3 * 0 + N4 * 2 + N6 * 1 →
        2 + B + 2 * N1 + 2 * (N3 + N4) = 0 →
        K + 2 * N2 + N3 + 2 * N4 + 2 * N6 = 2 := by decide
    have := key _ _ _ _ _ _ _ hn6 c32 hcc
    have h' : ((k + 2 * n2 + n3 + 2 * n4 + 0 + 2 * n6 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := by
      push_cast; linear_combination this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h'

end OMA.SemiMagicCubes.ExclusiveDiagonal3926DualLocal

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualLocal.form6_two
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualLocal.flog_mul
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualLocal.fl_form6
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualLocal.half_odd
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualLocal.local2
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualLocal.cc_mul
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualLocal.cube_roots151
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualLocal.b_ne_zero151
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualLocal.val151
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926DualLocal.local151
