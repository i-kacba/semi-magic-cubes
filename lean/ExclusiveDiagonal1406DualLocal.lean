import ExclusiveDiagonal1406Dual
import ExclusiveDiagonal3926DualLocal

/-! The local condition at the inert prime 2 on `a³ − b³ = 11248 w³`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406DualLocal

open RectangleQuotientRankDual ExclusiveDiagonalPhi ExclusiveDiagonalSelmer ExclusiveDiagonal1406Dual
open ExclusiveDiagonal3926DualLocal (zpw_twoP zmul_scalar zmul_zsmul_left red2 fl flog fl_pow fl_mul
  fl_cube red2_d zmod2_eq_zero)

/-- The 2-power of `form6` splits off as a scalar. -/
lemma form6_two (s : ℤ) (k n1 n2 n3 n4 n5 n6 : ℕ) (d : ℤ × ℤ) :
    form6 s k n1 n2 n3 n4 n5 n6 d = zsmul (2 ^ n1) (form6 s k 0 n2 n3 n4 n5 n6 d) := by
  simp only [form6, zpw_twoP, zmul_scalar, zmul_zsmul_left, pow_zero]
  ext <;> simp [zsmul] <;> ring

/-- The `𝔽₄`-logarithm of the 2-free part of `form6`. -/
lemma fl_form6 {s : ℤ} (hs : s = 1 ∨ s = -1) (k n2 n3 n4 n5 n6 : ℕ) {d : ℤ × ℤ}
    (hd : red2 d ≠ 0) :
    red2 (form6 s k 0 n2 n3 n4 n5 n6 d) ≠ 0 ∧
      fl (form6 s k 0 n2 n3 n4 n5 n6 d) = ((k + 2 * n2 + n5 + 2 * n6 : ℕ) : ZMod 3) := by
  have ne : red2 etaP ≠ 0 := by decide
  have nt : red2 (zpw twoP 0) ≠ 0 := by decide
  have nl : red2 lamP ≠ 0 := by decide
  have n19 : red2 p19 ≠ 0 := by decide
  have n19b : red2 p19b ≠ 0 := by decide
  have n37 : red2 p37 ≠ 0 := by decide
  have n37b : red2 p37b ≠ 0 := by decide
  obtain ⟨a1, b1⟩ := fl_pow ne k
  obtain ⟨a2, b2⟩ := fl_pow nl n2
  obtain ⟨a3, b3⟩ := fl_pow n19 n3
  obtain ⟨a4, b4⟩ := fl_pow n19b n4
  obtain ⟨a5, b5⟩ := fl_pow n37 n5
  obtain ⟨a6, b6⟩ := fl_pow n37b n6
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
      (zpw etaP k) (zpw twoP 0)) (zpw lamP n2)) (zpw p19 n3)) (zpw p19b n4)) (zpw p37 n5))
      (zpw p37b n6)) (zcube d)) := rfl
  refine ⟨by rw [hz, hs2]; exact c7, ?_⟩
  rw [hz, fl, hs2, ← fl, e7, e6, e5, e4, e3, e2, e1, b1, b2, b3, b4, b5, b6, b7]
  have v1 : fl etaP = 1 := by decide
  have v0 : fl (zpw twoP 0) = 0 := by decide
  have vl : fl lamP = 2 := by decide
  have v19 : fl p19 = 0 := by decide
  have v19b : fl p19b = 0 := by decide
  have v37 : fl p37 = 1 := by decide
  have v37b : fl p37b = 2 := by decide
  rw [v1, v0, vl, v19, v19b, v37, v37b]
  push_cast; ring

/-! ## Parity on `H` -/

lemma par_ab {a b w : ℤ} (hH : a ^ 3 - b ^ 3 = 11248 * w ^ 3) : (a : ZMod 2) = b := by
  have e := congrArg (Int.cast : ℤ → ZMod 2) hH
  push_cast at e
  rw [show (11248 : ZMod 2) = 0 by decide, zero_mul] at e
  have key : ∀ x y : ZMod 2, x ^ 3 - y ^ 3 = 0 → x = y := by decide
  exact key _ _ e

lemma zmod2_eq_zero {x : ℤ} : (x : ZMod 2) = 0 ↔ (2 : ℤ) ∣ x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd x 2

/-- If `a` and `b` are even, then `a/2` and `b/2` are odd. -/
lemma half_odd {a' b' w : ℤ} (hprim : Primitive (2 * a') (2 * b') w)
    (hH : (2 * a') ^ 3 - (2 * b') ^ 3 = 11248 * w ^ 3) :
    (a' : ZMod 2) = 1 ∧ (b' : ZMod 2) = 1 := by
  have h' : a' ^ 3 - b' ^ 3 = 1406 * w ^ 3 := by
    have : (8 : ℤ) * (a' ^ 3 - b' ^ 3) = 8 * (1406 * w ^ 3) := by linear_combination hH
    exact mul_left_cancel₀ (by norm_num) this
  have hab : (a' : ZMod 2) = b' := by
    have e := congrArg (Int.cast : ℤ → ZMod 2) h'
    push_cast at e
    rw [show (1406 : ZMod 2) = 0 by decide, zero_mul] at e
    have key : ∀ x y : ZMod 2, x ^ 3 - y ^ 3 = 0 → x = y := by decide
    exact key _ _ e
  have odd : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  by_cases ha : (a' : ZMod 2) = 0
  · exfalso
    obtain ⟨a'', rfl⟩ := zmod2_eq_zero.mp ha
    obtain ⟨b'', rfl⟩ := zmod2_eq_zero.mp (hab ▸ ha)
    have h4 : (4 : ℤ) * (a'' ^ 3 - b'' ^ 3) = 703 * w ^ 3 := by
      have : (2 : ℤ) * (4 * (a'' ^ 3 - b'' ^ 3)) = 2 * (703 * w ^ 3) := by linear_combination h'
      exact mul_left_cancel₀ (by norm_num) this
    have hw : (w : ZMod 2) = 0 := by
      have e := congrArg (Int.cast : ℤ → ZMod 2) h4
      push_cast at e
      rw [show (4 : ZMod 2) = 0 by decide, zero_mul, show (703 : ZMod 2) = 1 by decide,
        one_mul] at e
      exact pow_eq_zero_iff (by norm_num) |>.mp e.symm
    exact hprim 2 Nat.prime_two ⟨⟨2 * a'', by ring⟩, ⟨2 * b'', by ring⟩, zmod2_eq_zero.mp hw⟩
  · exact ⟨odd _ ha, hab ▸ odd _ ha⟩

/-- **The local condition at 2.** -/
theorem local2 {a b w s : ℤ} {k n1 n2 n3 n4 n5 n6 : ℕ} {d : ℤ × ℤ} (hprim : Primitive a b w)
    (hH : a ^ 3 - b ^ 3 = 11248 * w ^ 3) (hs : s = 1 ∨ s = -1)
    (hd : ¬ ((2 : ℤ) ∣ d.1 ∧ (2 : ℤ) ∣ d.2)) (h : LX a b = form6 s k n1 n2 n3 n4 n5 n6 d) :
    (k + 2 * n2 + n5 + 2 * n6) % 3 = 2 := by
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
      have hH' : (2 * (2 ^ m * Y.1)) ^ 3 - (2 * (2 ^ m * -Y.2)) ^ 3 = 11248 * w ^ 3 := by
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
  have h' : ((k + 2 * n2 + n5 + 2 * n6 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := by
    rw [← hYfl]; rfl
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h'

end OMA.SemiMagicCubes.ExclusiveDiagonal1406DualLocal

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406DualLocal.local2
