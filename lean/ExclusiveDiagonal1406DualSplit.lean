import ExclusiveDiagonal1406Dual

/-! The local condition at the split prime 19 on `a³ − b³ = 11248 w³`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406DualSplit

open RectangleQuotientRankDual ExclusiveDiagonalPhi ExclusiveDiagonalSelmer ExclusiveDiagonal1406Dual

instance fact19' : Fact (Nat.Prime 19) := ⟨by norm_num⟩

lemma mu3 : ∀ y : ZMod 19, y ^ 3 = 1 → y = 1 ∨ y = 11 ∨ y = 7 := by decide +kernel

lemma pow6_cases {x : ZMod 19} (hx : x ≠ 0) : x ^ 6 = 1 ∨ x ^ 6 = 11 ∨ x ^ 6 = 7 := by
  apply mu3
  rw [← pow_mul]
  exact ZMod.pow_card_sub_one_eq_one hx

/-- The cubic character `x ↦ log (x⁵⁰)` with `11 ↦ 1`, `7 ↦ 2`. -/
def cc (x : ZMod 19) : ZMod 3 := if x ^ 6 = 1 then 0 else if x ^ 6 = 11 then 1 else 2

lemma cc_mul {x y : ZMod 19} (hx : x ≠ 0) (hy : y ≠ 0) : cc (x * y) = cc x + cc y := by
  unfold cc
  rw [mul_pow]
  rcases pow6_cases hx with h | h | h <;> rcases pow6_cases hy with h' | h' | h' <;>
    rw [h, h'] <;> decide

lemma cc_pow {x : ZMod 19} (hx : x ≠ 0) (n : ℕ) : cc (x ^ n) = n * cc x := by
  induction n with
  | zero => simp [cc]
  | succ n ih => rw [pow_succ, cc_mul (pow_ne_zero _ hx) hx, ih]; push_cast; ring

lemma cc_rhs {s y d : ZMod 19} (hs : s = 1 ∨ s = -1) (hy : y ≠ 0) (hd : d ≠ 0) :
    cc (s * (y * d ^ 3)) = cc y := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
  have hcs : cc s = 0 := by rcases hs with rfl | rfl <;> decide
  rw [cc_mul hs0 (mul_ne_zero hy (pow_ne_zero _ hd)), cc_mul hy (pow_ne_zero _ hd), cc_pow hd,
    hcs]
  rw [show ((3 : ℕ) : ZMod 3) = 0 from rfl]
  ring

lemma cube_roots19 (a b : ZMod 19) (hb : b ≠ 0) (h : a ^ 3 = b ^ 3) :
    a = b ∨ a = 11 * b ∨ a = 7 * b := by
  have hy : (a * b⁻¹) ^ 3 = 1 := by rw [mul_pow, h, inv_pow, mul_inv_cancel₀ (pow_ne_zero 3 hb)]
  rcases mu3 _ hy with e | e | e
  · left; rw [← one_mul b, ← e, mul_assoc, inv_mul_cancel₀ hb, mul_one]
  · right; left; rw [← e, mul_assoc, inv_mul_cancel₀ hb, mul_one]
  · right; right; rw [← e, mul_assoc, inv_mul_cancel₀ hb, mul_one]

/-- `19 ∤ b` on a primitive point of `H`. -/
lemma b_ne_zero19 {a b w : ℤ} (hprim : Primitive a b w) (hH : a ^ 3 - b ^ 3 = 11248 * w ^ 3) :
    (b : ZMod 19) ≠ 0 := by
  intro hb
  have hb19 : (19 : ℤ) ∣ b := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd b 19).mp hb
  have ha0 : (a : ZMod 19) = 0 := by
    have e := congrArg (Int.cast : ℤ → ZMod 19) hH
    push_cast at e
    rw [hb, show (11248 : ZMod 19) = 0 by decide] at e
    have e3 : (a : ZMod 19) ^ 3 = 0 := by linear_combination e
    exact pow_eq_zero_iff (by norm_num) |>.mp e3
  have ha19 : (19 : ℤ) ∣ a := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 19).mp ha0
  obtain ⟨a', rfl⟩ := ha19
  obtain ⟨b', rfl⟩ := hb19
  have e0 : (19 : ℤ) * (592 * w ^ 3) = 19 * (361 * (a' ^ 3 - b' ^ 3)) := by
    linear_combination -hH
  have e := mul_left_cancel₀ (by norm_num : (19 : ℤ) ≠ 0) e0
  have hw19 : (w : ZMod 19) = 0 := by
    have e' := congrArg (Int.cast : ℤ → ZMod 19) e
    push_cast at e'
    rw [show (361 : ZMod 19) = 0 by decide, zero_mul] at e'
    have : (592 : ZMod 19) ≠ 0 := by decide
    exact pow_eq_zero_iff (by norm_num) |>.mp ((mul_eq_zero.mp e').resolve_left this)
  have hw' : (19 : ℤ) ∣ w := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd w 19).mp hw19
  exact hprim 19 (by norm_num) ⟨by exact_mod_cast dvd_mul_right 19 a',
    by exact_mod_cast dvd_mul_right 19 b', by exact_mod_cast hw'⟩

/-! ## The 19-adic comparison of `(a − b)·N(X) = 11248 w³` -/

lemma uniq19 {a b : ℕ} {L R : ℤ} (h : 19 ^ a * L = 19 ^ b * R) (hL : (L : ZMod 19) ≠ 0)
    (hR : (R : ZMod 19) ≠ 0) : a = b ∧ L = R := by
  have h0 : (19 : ZMod 19) = 0 := by decide
  rcases lt_trichotomy a b with hab | rfl | hab
  · exfalso
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have : L = 19 ^ (c + 1) * R := by
      apply mul_left_cancel₀ (pow_ne_zero a (by norm_num : (19 : ℤ) ≠ 0))
      rw [h]; ring
    apply hL; rw [this]; push_cast; rw [h0]; simp
  · exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero a (by norm_num : (19 : ℤ) ≠ 0)) h⟩
  · exfalso
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have : R = 19 ^ (c + 1) * L := by
      apply mul_left_cancel₀ (pow_ne_zero b (by norm_num : (19 : ℤ) ≠ 0))
      rw [← h]; ring
    apply hR; rw [this]; push_cast; rw [h0]; simp

/-- If `A·4^{n₁}3^{n₂}37^{m₃₇}19^{m}N³ = 11248w³` with `19 ∤ A`, then `m ≡ 1 (mod 3)` and
`cc A + n₁ + 2n₂ = 2`. -/
lemma val19 {A N w : ℤ} {n1 n2 m37 m : ℕ} (hA : (A : ZMod 19) ≠ 0) (hN : N ≠ 0) (hw : w ≠ 0)
    (h : A * (4 ^ n1 * 3 ^ n2 * 37 ^ m37 * 19 ^ m * N ^ 3) = 11248 * w ^ 3) :
    m % 3 = 1 ∧ cc A + (n1 : ZMod 3) + 2 * n2 = 2 := by
  have h19 : ¬ IsUnit (19 : ℤ) := by rw [Int.isUnit_iff]; omega
  obtain ⟨f, D, hD, rfl⟩ := WfDvdMonoid.max_power_factor' hN h19
  obtain ⟨e, W, hW, rfl⟩ := WfDvdMonoid.max_power_factor' hw h19
  have hD19 : (D : ZMod 19) ≠ 0 := fun h0 =>
    hD (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd D 19).mp h0)
  have hW19 : (W : ZMod 19) ≠ 0 := fun h0 =>
    hW (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd W 19).mp h0)
  have key : 19 ^ (m + 3 * f) * (A * 4 ^ n1 * 3 ^ n2 * 37 ^ m37 * D ^ 3) =
      19 ^ (1 + 3 * e) * (592 * W ^ 3) := by
    rw [pow_add, pow_add, show (19 : ℤ) ^ (3 * f) = (19 ^ f) ^ 3 by ring,
      show (19 : ℤ) ^ (3 * e) = (19 ^ e) ^ 3 by ring]
    linear_combination h
  have n4 : (4 : ZMod 19) ≠ 0 := by decide
  have n3 : (3 : ZMod 19) ≠ 0 := by decide
  have n37 : (37 : ZMod 19) ≠ 0 := by decide
  have hL : ((A * 4 ^ n1 * 3 ^ n2 * 37 ^ m37 * D ^ 3 : ℤ) : ZMod 19) ≠ 0 := by
    push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ n4))
      (pow_ne_zero _ n3)) (pow_ne_zero _ n37)) (pow_ne_zero _ hD19)
  have hR : ((592 * W ^ 3 : ℤ) : ZMod 19) ≠ 0 := by
    push_cast
    exact mul_ne_zero (by decide) (pow_ne_zero _ hW19)
  obtain ⟨hexp, hLR⟩ := uniq19 key hL hR
  refine ⟨by omega, ?_⟩
  have e := congrArg (Int.cast : ℤ → ZMod 19) hLR
  push_cast at e
  have c := congrArg cc e
  rw [cc_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ n4)) (pow_ne_zero _ n3))
      (pow_ne_zero _ n37)) (pow_ne_zero _ hD19),
    cc_mul (mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ n4)) (pow_ne_zero _ n3))
      (pow_ne_zero _ n37),
    cc_mul (mul_ne_zero hA (pow_ne_zero _ n4)) (pow_ne_zero _ n3),
    cc_mul hA (pow_ne_zero _ n4), cc_pow n4, cc_pow n3, cc_pow n37, cc_pow hD19,
    cc_mul (by decide) (pow_ne_zero _ hW19), cc_pow hW19] at c
  rw [show cc 4 = 1 by decide, show cc 3 = 2 by decide, show cc 37 = 0 by decide,
    show cc 592 = 2 by decide, show ((3 : ℕ) : ZMod 3) = 0 from rfl] at c
  linear_combination c

lemma r11 : (11 : ZMod 19) ^ 2 + 11 + 1 = 0 := by decide
lemma r7 : (7 : ZMod 19) ^ 2 + 7 + 1 = 0 := by decide

lemma cc_mul_nz {x y : ZMod 19} (h : x * y ≠ 0) : cc (x * y) = cc x + cc y :=
  cc_mul (mul_ne_zero_iff.mp h).1 (mul_ne_zero_iff.mp h).2

lemma cc_pow_nz {x : ZMod 19} {n : ℕ} (h : x ^ n ≠ 0) : cc (x ^ n) = n * cc x := by
  by_cases hx : x = 0
  · subst x
    have hn : n = 0 := by
      by_contra hn
      exact h (zero_pow hn)
    subst n
    simp [cc]
  · exact cc_pow hx n

lemma cc_form19 {r : ZMod 19} (hr : r ^ 2 + r + 1 = 0)
    {a b s : ℤ} {k n1 n2 n3 n4 n5 n6 : ℕ} {d : ℤ × ℤ} (hs : s = 1 ∨ s = -1)
    (h : LX a b = form6 s k n1 n2 n3 n4 n5 n6 d) (hx : (a : ZMod 19) - b * r ≠ 0) :
    cc ((a : ZMod 19) - b * r) = k * cc r + n1 * cc 2 + n2 * cc (r - 1) +
      n3 * cc (ev r p19) + n4 * cc (ev r p19b) + n5 * cc (ev r p37) + n6 * cc (ev r p37b) := by
  have e := congrArg (ev r) h
  rw [ev_LX', ev_form6 hr] at e
  have hs' : (s : ZMod 19) = 1 ∨ (s : ZMod 19) = -1 := by
    rcases hs with rfl | rfl <;> simp
  have hy : r ^ k * 2 ^ n1 * (r - 1) ^ n2 * ev r p19 ^ n3 * ev r p19b ^ n4 *
      ev r p37 ^ n5 * ev r p37b ^ n6 ≠ 0 := fun h0 => hx (by rw [e, h0, zero_mul, mul_zero])
  have hd : ev r d ≠ 0 := fun h0 => hx (by rw [e, h0, zero_pow (by decide), mul_zero, mul_zero])
  have hy5 := (mul_ne_zero_iff.mp hy).1
  have hy4 := (mul_ne_zero_iff.mp hy5).1
  have hy3 := (mul_ne_zero_iff.mp hy4).1
  have hy2 := (mul_ne_zero_iff.mp hy3).1
  have hy1 := (mul_ne_zero_iff.mp hy2).1
  rw [e, cc_rhs hs' hy hd, cc_mul_nz hy, cc_mul_nz hy5, cc_mul_nz hy4, cc_mul_nz hy3,
    cc_mul_nz hy2, cc_mul_nz hy1, cc_pow_nz (mul_ne_zero_iff.mp hy1).1,
    cc_pow_nz (mul_ne_zero_iff.mp hy1).2, cc_pow_nz (mul_ne_zero_iff.mp hy2).2,
    cc_pow_nz (mul_ne_zero_iff.mp hy3).2, cc_pow_nz (mul_ne_zero_iff.mp hy4).2,
    cc_pow_nz (mul_ne_zero_iff.mp hy5).2, cc_pow_nz (mul_ne_zero_iff.mp hy).2]

lemma res11 {a b s : ℤ} {k n1 n2 n3 n4 n5 n6 : ℕ} {d : ℤ × ℤ} (hs : s = 1 ∨ s = -1)
    (h : LX a b = form6 s k n1 n2 n3 n4 n5 n6 d) (hx : (a : ZMod 19) - b * 11 ≠ 0) :
    n3 = 0 ∧ cc ((a : ZMod 19) - b * 11) = 2 * n1 + n2 + n5 + 2 * n6 := by
  have e := congrArg (ev (11 : ZMod 19)) h
  rw [ev_LX', ev_form6 r11] at e
  have hn : n3 = 0 := by
    by_contra hn
    apply hx
    rw [e, show ev (11 : ZMod 19) p19 = 0 by decide, zero_pow hn]
    ring
  refine ⟨hn, ?_⟩
  have c := cc_form19 r11 hs h hx
  rw [show cc 11 = 0 by decide, show cc 2 = 2 by decide, show cc (11 - 1) = 1 by decide,
    hn, show cc (ev (11 : ZMod 19) p19b) = 0 by decide,
    show cc (ev (11 : ZMod 19) p37) = 1 by decide, show cc (ev (11 : ZMod 19) p37b) = 2 by decide] at c
  linear_combination c

lemma res7 {a b s : ℤ} {k n1 n2 n3 n4 n5 n6 : ℕ} {d : ℤ × ℤ} (hs : s = 1 ∨ s = -1)
    (h : LX a b = form6 s k n1 n2 n3 n4 n5 n6 d) (hx : (a : ZMod 19) - b * 7 ≠ 0) :
    n4 = 0 ∧ cc ((a : ZMod 19) - b * 7) = 2 * n1 + n2 + 2 * n5 + n6 := by
  have e := congrArg (ev (7 : ZMod 19)) h
  rw [ev_LX', ev_form6 r7] at e
  have hn : n4 = 0 := by
    by_contra hn
    apply hx
    rw [e, show ev (7 : ZMod 19) p19b = 0 by decide, zero_pow hn]
    ring
  refine ⟨hn, ?_⟩
  have c := cc_form19 r7 hs h hx
  rw [show cc 7 = 0 by decide, show cc 2 = 2 by decide, show cc (7 - 1) = 1 by decide,
    hn, show cc (ev (7 : ZMod 19) p19) = 0 by decide,
    show cc (ev (7 : ZMod 19) p37) = 2 by decide, show cc (ev (7 : ZMod 19) p37b) = 1 by decide] at c
  linear_combination c

/-- The exponents of the two split primes in `X² X̄` agree modulo 3. -/
theorem local19 {a b w s : ℤ} {k n1 n2 n3 n4 n5 n6 : ℕ} {d : ℤ × ℤ}
    (hp : Primitive a b w) (hH : a ^ 3 - b ^ 3 = 11248 * w ^ 3) (hw : w ≠ 0)
    (hs : s = 1 ∨ s = -1) (h : LX a b = form6 s k n1 n2 n3 n4 n5 n6 d) :
    (2 * n3 + n4) % 3 = (2 * n5 + n6) % 3 := by
  have hb := b_ne_zero19 hp hH
  have h3 : (a : ZMod 19) ^ 3 = (b : ZMod 19) ^ 3 := by
    have e := congrArg (Int.cast : ℤ → ZMod 19) hH
    push_cast at e
    rw [show (11248 : ZMod 19) = 0 by decide, zero_mul] at e
    linear_combination e
  have hNorm : (a - b) * (4 ^ n1 * 3 ^ n2 * 37 ^ (n5 + n6) * 19 ^ (n3 + n4) * znorm d ^ 3) =
      11248 * w ^ 3 := by
    have en := congrArg znorm h
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [znorm_form6, hs2, one_mul] at en
    simp only [znorm, LX] at en ⊢
    linear_combination hH - (a - b) * en
  have hd : znorm d ≠ 0 := by
    intro h0
    have e : (11248 : ℤ) * w ^ 3 = 0 := by rw [← hNorm, h0]; ring
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hw) e
  have nz {t r : ZMod 19} (ha : (a : ZMod 19) = t * b) (htr : t - r ≠ 0) :
      (a : ZMod 19) - b * r ≠ 0 := by
    rw [ha, show t * (b : ZMod 19) - b * r = (t - r) * b by ring]
    exact mul_ne_zero htr hb
  have char {t r : ZMod 19} (ha : (a : ZMod 19) = t * b) (htr : t - r ≠ 0)
      (hc : cc (t - r) = 1) : cc ((a : ZMod 19) - b * r) = 1 + cc b := by
    rw [ha, show t * (b : ZMod 19) - b * r = (t - r) * b by ring, cc_mul htr hb, hc]
  have val {t : ZMod 19} (ha : (a : ZMod 19) = t * b) (ht : t - 1 ≠ 0) (hc : cc (t - 1) = 1) :
      (n3 + n4) % 3 = 1 ∧ 1 + cc b + (n1 : ZMod 3) + 2 * n2 = 2 := by
    have hA : ((a - b : ℤ) : ZMod 19) ≠ 0 := by
      push_cast
      simpa only [mul_one] using nz ha ht
    obtain ⟨hm, ec⟩ := val19 hA hd hw hNorm
    push_cast at ec
    rw [← mul_one (b : ZMod 19), char ha ht hc] at ec
    exact ⟨hm, ec⟩
  have mod3 {m n : ℕ} (e : (m : ZMod 3) = n) : m % 3 = n % 3 :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp e
  rcases cube_roots19 _ _ hb h3 with ha | ha | ha
  · have ha' : (a : ZMod 19) = (1 : ZMod 19) * b := by simpa only [one_mul] using ha
    obtain ⟨e3, c11⟩ := res11 hs h (nz ha' (by decide))
    obtain ⟨e4, c7⟩ := res7 hs h (nz ha' (by decide))
    rw [char ha' (by decide) (by decide)] at c11 c7
    have e : ((2 * n5 + n6 : ℕ) : ZMod 3) = ((0 : ℕ) : ZMod 3) := by
      push_cast
      linear_combination (norm := (ring_nf <;> simp [show (3 : ZMod 3) = 0 by decide])) c7 - c11
    simpa [e3, e4] using (mod3 e).symm
  · obtain ⟨e4, c7⟩ := res7 hs h (nz ha (by decide))
    rw [char ha (by decide) (by decide)] at c7
    obtain ⟨hm, ec⟩ := val ha (by decide) (by decide)
    have e : ((2 * n5 + n6 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := by
      push_cast
      linear_combination (norm := (ring_nf <;> simp [show (3 : ZMod 3) = 0 by decide])) ec - c7
    have := mod3 e
    omega
  · obtain ⟨e3, c11⟩ := res11 hs h (nz ha (by decide))
    rw [char ha (by decide) (by decide)] at c11
    obtain ⟨hm, ec⟩ := val ha (by decide) (by decide)
    have e : ((2 * n5 + n6 : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3) := by
      push_cast
      linear_combination (norm := (ring_nf <;> simp [show (3 : ZMod 3) = 0 by decide,
        show (6 : ZMod 3) = 0 by decide])) 2 * (ec - c11)
    have := mod3 e
    omega

end OMA.SemiMagicCubes.ExclusiveDiagonal1406DualSplit

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406DualSplit.val19
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406DualSplit.local19
