import ExclusiveDiagonal1406DualLocal
import ExclusiveDiagonal1406DualSplit
import ExclusiveDiagonal1406TranslationWeak

/-! The three dual classes on `a³ − b³ = 11248 w³`. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406DualClass

open RectangleQuotientRankDual NumberField ExclusiveDiagonalPhi ExclusiveDiagonalSelmer
  ExclusiveDiagonal1406Dual ExclusiveDiagonal1406DualLocal ExclusiveDiagonal1406DualSplit

section Class

variable {R : Type*} [CommRing R] {z : R}

/-- The representative `η²·1406²`. -/
def c0 (z : R) : R := z ^ 2 * 1976836

/-- The representative `4(−7229 + 7357η)`. -/
def c1 (z : R) : R := 4 * (-7229 + 7357 * z)

/-- The representative `4(7357 − 7229η)`. -/
def c2 (z : R) : R := 4 * (7357 - 7229 * z)

lemma conj_p19 (hz : z ^ 2 + z + 1 = 0) : ev (z ^ 2) p19 = ev z p19b := by
  simp only [ev, p19, p19b]; push_cast; linear_combination (2 : R) * hz

lemma conj_p19b (hz : z ^ 2 + z + 1 = 0) : ev (z ^ 2) p19b = ev z p19 := by
  simp only [ev, p19, p19b]; push_cast; linear_combination (-2 : R) * hz

lemma conj_p37 (hz : z ^ 2 + z + 1 = 0) : ev (z ^ 2) p37 = ev z p37b := by
  simp only [ev, p37, p37b]; push_cast; linear_combination (3 : R) * hz

lemma conj_p37b (hz : z ^ 2 + z + 1 = 0) : ev (z ^ 2) p37b = ev z p37 := by
  simp only [ev, p37, p37b]; push_cast; linear_combination (-3 : R) * hz

lemma q19 (hz : z ^ 2 + z + 1 = 0) : ev z p19 * ev z p19b = 19 := by
  simp only [ev, p19, p19b]; push_cast; linear_combination (-4 : R) * hz

lemma q37 (hz : z ^ 2 + z + 1 = 0) : ev z p37 * ev z p37b = 37 := by
  simp only [ev, p37, p37b]; push_cast; linear_combination (-9 : R) * hz

lemma c1_equiv (hz : z ^ 2 + z + 1 = 0) :
    c1 z = 4 * ev z p19b * ev z p37b * (9 + 5 * z) ^ 3 := by
  have h : zmul (zmul p19b p37b) (zcube (9, 5)) = (-7229, 7357) := by decide
  have e := congrArg (ev z) h
  have hu : ev z (9, 5) = 9 + 5 * z := by norm_num [ev]
  have he : ev z (-7229, 7357) = -7229 + 7357 * z := by norm_num [ev]
  simp only [ev_zmul hz, ev_zcube hz, hu, he] at e
  unfold c1
  linear_combination (-4 : R) * e

lemma c2_equiv (hz : z ^ 2 + z + 1 = 0) :
    c2 z = 4 * z * ev z p19 * ev z p37 * (5 + 9 * z) ^ 3 := by
  have h : zmul (zmul (zmul etaP p19) p37) (zcube (5, 9)) = (7357, -7229) := by decide
  have e := congrArg (ev z) h
  have hη : ev z etaP = z := by simp [ev, etaP]
  have hu : ev z (5, 9) = 5 + 9 * z := by norm_num [ev]
  have he : ev z (7357, -7229) = 7357 - 7229 * z := by norm_num [ev] <;> ring
  simp only [ev_zmul hz, ev_zcube hz, hη, hu, he] at e
  unfold c2
  linear_combination (-4 : R) * e

variable [IsDomain R] [CharZero R]

/-- Local conditions at 2 and 19 give one of the three exact representatives. -/
theorem class3 (hz : z ^ 2 + z + 1 = 0)
    {a b w s : ℤ} {k n1 n2 n3 n4 n5 n6 : ℕ} {d : ℤ × ℤ}
    (hs : s = 1 ∨ s = -1) (hH : a ^ 3 - b ^ 3 = 11248 * w ^ 3) (hw : (w : R) ≠ 0)
    (h : LX a b = form6 s k n1 n2 n3 n4 n5 n6 d)
    (hc2 : (k + 2 * n2 + n5 + 2 * n6) % 3 = 2)
    (hc19 : (2 * n3 + n4) % 3 = (2 * n5 + n6) % 3) :
    ∃ c γ δ : R, (c = c0 z ∨ c = c1 z ∨ c = c2 z) ∧ δ ≠ 0 ∧
      ev z (LX a b) * δ ^ 3 = ((a - b : ℤ) : R) * c * γ ^ 3 := by
  have hX : ev z (LX a b) = s * ((z ^ k * 2 ^ n1 * (z - 1) ^ n2 * ev z p19 ^ n3 *
      ev z p19b ^ n4 * ev z p37 ^ n5 * ev z p37b ^ n6) * ev z d ^ 3) := by
    rw [h, ev_form6 hz]
  have hXb : ev (z ^ 2) (LX a b) = s * (((z ^ 2) ^ k * 2 ^ n1 *
      ((-1) ^ n2 * (z ^ 2) ^ n2 * (z - 1) ^ n2) * ev z p19b ^ n3 * ev z p19 ^ n4 *
      ev z p37b ^ n5 * ev z p37 ^ n6) * ev (z ^ 2) d ^ 3) := by
    rw [h, ev_form6 (root_sq hz), conj_p19 hz, conj_p19b hz, conj_p37 hz, conj_p37b hz,
      conj_lam hz, mul_pow, neg_pow]
  have hnorm : ((a - b : ℤ) : R) * (ev z (LX a b) * ev (z ^ 2) (LX a b)) =
      11248 * (w : R) ^ 3 := by
    rw [ev_norm hz]
    have e : (a - b) * znorm (LX a b) = 11248 * w ^ 3 := by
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
  have hY : ev z (LX a b) * (11248 * (w : R) ^ 3) = ((a - b : ℤ) : R) *
      (σ * z ^ (4 * k + 2 * n2) * ev z p19 ^ (2 * n3 + n4) * ev z p19b ^ (n3 + 2 * n4) *
        ev z p37 ^ (2 * n5 + n6) * ev z p37b ^ (n5 + 2 * n6) * M ^ 3) := by
    rw [← hnorm, hσ, hM, hX, hXb]
    ring
  have hres : (2 * n3 + n4) % 3 = 0 ∨ (2 * n3 + n4) % 3 = 1 ∨ (2 * n3 + n4) % 3 = 2 := by omega
  rcases hres with hr | hr | hr
  · obtain ⟨q, hq⟩ : ∃ q, 4 * k + 2 * n2 = 2 + 3 * q := ⟨(4 * k + 2 * n2) / 3, by omega⟩
    obtain ⟨m1, hm1⟩ : ∃ m, 2 * n3 + n4 = 3 * m := ⟨(2 * n3 + n4) / 3, by omega⟩
    obtain ⟨m2, hm2⟩ : ∃ m, n3 + 2 * n4 = 3 * m := ⟨(n3 + 2 * n4) / 3, by omega⟩
    obtain ⟨m3, hm3⟩ : ∃ m, 2 * n5 + n6 = 3 * m := ⟨(2 * n5 + n6) / 3, by omega⟩
    obtain ⟨m4, hm4⟩ : ∃ m, n5 + 2 * n6 = 3 * m := ⟨(n5 + 2 * n6) / 3, by omega⟩
    refine ⟨c0 z, σ * (z ^ q * ev z p19 ^ m1 * ev z p19b ^ m2 * ev z p37 ^ m3 *
      ev z p37b ^ m4 * M), 2812 * w, Or.inl rfl, mul_ne_zero (by norm_num) hw, ?_⟩
    rw [mul_pow σ, hσ3, show ev z (LX a b) * (2812 * (w : R)) ^ 3 =
      ev z (LX a b) * (11248 * (w : R) ^ 3) * 1976836 by ring, hY, hq, hm1, hm2, hm3, hm4, c0]
    ring
  · obtain ⟨q, hq⟩ : ∃ q, 4 * k + 2 * n2 = 3 * q := ⟨(4 * k + 2 * n2) / 3, by omega⟩
    obtain ⟨m1, hm1⟩ : ∃ m, 2 * n3 + n4 = 1 + 3 * m := ⟨(2 * n3 + n4) / 3, by omega⟩
    obtain ⟨m2, hm2⟩ : ∃ m, n3 + 2 * n4 = 2 + 3 * m := ⟨(n3 + 2 * n4) / 3, by omega⟩
    obtain ⟨m3, hm3⟩ : ∃ m, 2 * n5 + n6 = 1 + 3 * m := ⟨(2 * n5 + n6) / 3, by omega⟩
    obtain ⟨m4, hm4⟩ : ∃ m, n5 + 2 * n6 = 2 + 3 * m := ⟨(n5 + 2 * n6) / 3, by omega⟩
    have hu : (9 + 5 * z : R) ≠ 0 := by
      intro h0
      have e : (9 + 5 * z) * (4 - 5 * z) = 61 := by linear_combination (-25 : R) * hz
      rw [h0, zero_mul] at e
      exact (by norm_num : (61 : R) ≠ 0) e.symm
    refine ⟨c1 z, σ * (z ^ q * ev z p19 ^ m1 * ev z p19b ^ m2 * ev z p37 ^ m3 *
      ev z p37b ^ m4 * M), 4 * w * (9 + 5 * z), Or.inr (Or.inl rfl),
      mul_ne_zero (mul_ne_zero (by norm_num) hw) hu, ?_⟩
    apply mul_left_cancel₀ (by norm_num : (19 : R) * 37 ≠ 0)
    rw [mul_pow σ, hσ3, show (19 : R) * 37 * (ev z (LX a b) * (4 * (w : R) * (9 + 5 * z)) ^ 3) =
      4 * (ev z (LX a b) * (11248 * (w : R) ^ 3)) * (9 + 5 * z) ^ 3 by ring,
      hY, hq, hm1, hm2, hm3, hm4, ← q19 hz, ← q37 hz, c1_equiv hz]
    ring
  · obtain ⟨q, hq⟩ : ∃ q, 4 * k + 2 * n2 = 1 + 3 * q := ⟨(4 * k + 2 * n2) / 3, by omega⟩
    obtain ⟨m1, hm1⟩ : ∃ m, 2 * n3 + n4 = 2 + 3 * m := ⟨(2 * n3 + n4) / 3, by omega⟩
    obtain ⟨m2, hm2⟩ : ∃ m, n3 + 2 * n4 = 1 + 3 * m := ⟨(n3 + 2 * n4) / 3, by omega⟩
    obtain ⟨m3, hm3⟩ : ∃ m, 2 * n5 + n6 = 2 + 3 * m := ⟨(2 * n5 + n6) / 3, by omega⟩
    obtain ⟨m4, hm4⟩ : ∃ m, n5 + 2 * n6 = 1 + 3 * m := ⟨(n5 + 2 * n6) / 3, by omega⟩
    have hu : (5 + 9 * z : R) ≠ 0 := by
      intro h0
      have e : (5 + 9 * z) * (-4 - 9 * z) = 61 := by linear_combination (-81 : R) * hz
      rw [h0, zero_mul] at e
      exact (by norm_num : (61 : R) ≠ 0) e.symm
    refine ⟨c2 z, σ * (z ^ q * ev z p19 ^ m1 * ev z p19b ^ m2 * ev z p37 ^ m3 *
      ev z p37b ^ m4 * M), 4 * w * (5 + 9 * z), Or.inr (Or.inr rfl),
      mul_ne_zero (mul_ne_zero (by norm_num) hw) hu, ?_⟩
    apply mul_left_cancel₀ (by norm_num : (19 : R) * 37 ≠ 0)
    rw [mul_pow σ, hσ3, show (19 : R) * 37 * (ev z (LX a b) * (4 * (w : R) * (5 + 9 * z)) ^ 3) =
      4 * (ev z (LX a b) * (11248 * (w : R) ^ 3)) * (5 + 9 * z) ^ 3 by ring,
      hY, hq, hm1, hm2, hm3, hm4, ← q19 hz, ← q37 hz, c2_equiv hz]
    ring

end Class

set_option backward.isDefEq.respectTransparency false in
/-- The precise dual descent hypothesis used by `weak3_of_descent`. -/
theorem dual_classes : ExclusiveDiagonal1406TranslationWeak.DualClasses1406 := by
  intro a b w hp hw hH
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  obtain ⟨s, k, n1, n2, n3, n4, n5, n6, d, hs, hd, hf⟩ := pair_form11248 hζ hp hH hw
  have h2 := local2 hp hH hs hd hf
  have h19 := local19 hp hH hw hs hf
  obtain ⟨c, γ, δ, hc, hδ, he⟩ := class3 (RectangleQuotientRankFactorization.eta_rel hζ)
    hs hH (by exact_mod_cast hw) hf h2 h19
  exact ⟨c, γ, δ, hc, hδ, by rw [← he, ev_LX']⟩

end OMA.SemiMagicCubes.ExclusiveDiagonal1406DualClass

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406DualClass.c1_equiv
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406DualClass.c2_equiv
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406DualClass.class3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406DualClass.dual_classes
