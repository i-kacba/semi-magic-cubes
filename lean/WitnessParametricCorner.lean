import WitnessTwistedCubic

/-! Inverting Euler's rectangle chart and deriving the dominant mixed-secant family. -/

namespace OMA.WitnessParametricCorner

open WitnessTwistedCubic

/-- The sums and differences of the two pairs in a crossing satisfy a conic equation. -/
theorem crossing_shape (a b c d : ℚ) (ht : c + d ≠ 0)
    (hc : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    let s := (a + b) / (c + d)
    s ^ 3 * (c + d) ^ 2 + 3 * s * (a - b) ^ 2 = (c + d) ^ 2 + 3 * (c - d) ^ 2 := by
  dsimp
  have hs : (a + b) / (c + d) * (c + d) = a + b := div_mul_cancel₀ _ ht
  apply mul_right_cancel₀ ht
  calc
    _ = ((a + b) / (c + d) * (c + d)) ^ 3 +
        3 * ((a + b) / (c + d) * (c + d)) * (a - b) ^ 2 := by ring
    _ = ((c + d) ^ 2 + 3 * (c - d) ^ 2) * (c + d) := by
      rw [hs]
      linear_combination 4 * hc

/-- Euler's chart recovers every positive crossing with four distinct roots. -/
theorem inverse (a b c d : ℚ) (ht : c + d ≠ 0) (hac : a ≠ c) (had : a ≠ d)
    (hc : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    let s := (a + b) / (c + d)
    let den := (a - b) + s * (c - d)
    let k := 2 * (1 - s ^ 3) / den
    let p := (s ^ 2 * (a - b) + (c - d)) / den
    let q := k * (c + d) / 6
    k ≠ 0 ∧ mE p q = s ∧
      aE p q = k * a ∧ bE p q = k * b ∧ cE p q = k * c ∧ dE p q = k * d := by
  let s := (a + b) / (c + d)
  let x := a - b
  let y := c - d
  let t := c + d
  let den := x + s * y
  let k := 2 * (1 - s ^ 3) / den
  let p := (s ^ 2 * x + y) / den
  let q := k * t / 6
  change k ≠ 0 ∧ mE p q = s ∧
    aE p q = k * a ∧ bE p q = k * b ∧ cE p q = k * c ∧ dE p q = k * d
  have hshape : s ^ 3 * t ^ 2 + 3 * s * x ^ 2 = t ^ 2 + 3 * y ^ 2 := crossing_shape a b c d ht hc
  have hsum : s * t = a + b := div_mul_cancel₀ _ ht
  have hs : s ≠ 1 := by
    intro hs
    have hsum' : c + d = a + b := by simpa [hs, t] using hsum
    have hshape' : (x - y) * (x + y) = 0 := by
      rw [hs] at hshape
      linear_combination hshape / 3
    rcases mul_eq_zero.mp hshape' with h | h
    · apply hac
      dsimp [x, y] at h
      linarith
    · apply had
      dsimp [x, y] at h
      linarith
  have htpos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hs3 : s ^ 3 ≠ 1 := by
    intro h
    apply hs
    have hfac : (s - 1) * (s ^ 2 + s + 1) = 0 := by linear_combination h
    have hpos : 0 < s ^ 2 + s + 1 := by nlinarith [sq_nonneg (s + 1 / 2)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos))
  have hden : den ≠ 0 := by
    intro h
    have hx : x = -s * y := by dsimp [den] at h; linarith
    rw [hx] at hshape
    have hp : (s ^ 3 - 1) * (t ^ 2 + 3 * y ^ 2) = 0 := by linear_combination hshape
    have hpos : 0 < t ^ 2 + 3 * y ^ 2 := by positivity
    exact hs3 (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (ne_of_gt hpos)))
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hs3.symm)) hden
  have hkden : k * den = 2 * (1 - s ^ 3) := div_mul_cancel₀ _ hden
  have hpden : p * den = s ^ 2 * x + y := div_mul_cancel₀ _ hden
  have hqden : 3 * q * den = (1 - s ^ 3) * t := by
    dsimp [q]
    linear_combination t / 2 * hkden
  have hm : mE p q = s := by
    have hnum : 3 * (s ^ 2 * x + y) ^ 2 + ((1 - s ^ 3) * t) ^ 2 = 3 * s * den ^ 2 := by
      dsimp [den]
      linear_combination (s ^ 3 - 1) * hshape
    rw [← hpden, ← hqden] at hnum
    apply mul_right_cancel₀ (pow_ne_zero 2 hden)
    unfold mE
    linear_combination hnum / 3
  have hp : p = s ^ 2 + k * y / 2 := by
    apply mul_right_cancel₀ hden
    dsimp [den] at hpden hkden ⊢
    linear_combination hpden - y / 2 * hkden
  have hq : 6 * q = k * t := by dsimp [q]; ring
  have ha : 1 - s * p = k * x / 2 := by
    rw [hp]
    dsimp [den] at hkden
    linear_combination -hkden / 2
  have ha' : 6 * q * s = k * (a + b) := by
    rw [hq, ← hsum]
    ring
  refine ⟨hk, hm, ?_, ?_, ?_, ?_⟩
  · rw [aE, hm]; dsimp [x] at ha; linear_combination ha + ha' / 2
  · rw [bE, hm]; dsimp [x] at ha; linear_combination -ha + ha' / 2
  · rw [cE, hm]; dsimp [t, y] at hq hp; linear_combination hp + hq / 2
  · rw [dE, hm]; dsimp [t, y] at hq hp; linear_combination -hp + hq / 2


/-- Six times the first root of the mixed-secant row `M₀ + M₁` on the twisted cubic. -/
def rowNum (L s : ℚ) : ℚ :=
  -(L ^ 2 + 3) ^ 3 * s ^ 4 - 6 * L * (L ^ 2 + 3) ^ 2 * s ^ 3
    - (15 * L ^ 4 + 54 * L ^ 2 + 27) * s ^ 2 + (-18 * L ^ 3 - 18 * L + 36) * s
    + 9 - 9 * L ^ 2

/-- The numerator of the first root of the column `-M₀' + M₁'`, with denominator `s`. -/
def colNum (L s : ℚ) : ℚ :=
  2 * L * (L ^ 2 + 3) * s ^ 3 + 6 * (L ^ 2 + 1) * s ^ 2 + 6 * L * s + 3

def colNum' (L s : ℚ) : ℚ :=
  colNum L s + (L ^ 2 + 3) ^ 2 * s ^ 4 + 2 * L * (L ^ 2 + 3) * s ^ 3

theorem mixed_family (L s : ℚ) (hs : s ≠ 0) :
    aT L s ^ 3 + bT L s ^ 3 = cT L s ^ 3 + dT L s ^ 3 ∧
    (rowNum L s / 6 - 12 * s) ^ 3 - (rowNum L s / 6) ^ 3 = cT L s ^ 3 - aT L s ^ 3 ∧
    (colNum' L s / s) ^ 3 - (colNum L s / s) ^ 3 = dT L s ^ 3 - aT L s ^ 3 := by
  refine ⟨pencil_rect L s, ?_, ?_⟩
  · simp only [rowNum, cT, aT]
    ring
  · rw [div_pow, div_pow, div_sub_div_same, div_eq_iff (pow_ne_zero 3 hs)]
    simp only [colNum', colNum, dT, aT]
    ring

def cornerPoly (L s : ℚ) : ℚ :=
  (s * rowNum L s) ^ 3 + (6 * colNum L s) ^ 3 - (6 * s * aT L s) ^ 3

theorem mixed_corner (L s : ℚ) (hs : s ≠ 0) :
    (rowNum L s / 6) ^ 3 + (colNum L s / s) ^ 3 - aT L s ^ 3 =
      cornerPoly L s / (6 * s) ^ 3 := by
  unfold cornerPoly
  field_simp

/-- The positive column sign of the line `p = 1`, with all eight roots divided by three. -/
def cornerZero (s : ℚ) : ℚ := uX s ^ 3 + (-vY s / s) ^ 3 - a0 s ^ 3

theorem corner_zero (s : ℚ) (hs : s ≠ 0) :
    (rowNum 0 s / 6) ^ 3 + (colNum 0 s / s) ^ 3 - aT 0 s ^ 3 = 27 * cornerZero s := by
  unfold cornerZero rowNum colNum uX vY aT a0
  field_simp
  ring

theorem reciprocal_one_repeats : a0 (1 : ℚ) = -vY (1 : ℚ) / 1 := by
  norm_num [a0, vY]

/-- `reciprocalNum n = (2n⁴)³ · cornerZero(1/n)`. -/
def reciprocalNum (n : ℤ) : ℤ :=
  (n ^ 4 + 4 * n ^ 3 - 3 * n ^ 2 - 3) ^ 3 + (2 * n ^ 3 * (n ^ 2 + 2)) ^ 3
    - (2 * n ^ 2 * (n ^ 2 - n + 3)) ^ 3

theorem reciprocal_clear (n : ℤ) (hn : n ≠ 0) :
    (reciprocalNum n : ℚ) = (2 * (n : ℚ) ^ 4) ^ 3 * cornerZero (1 / (n : ℚ)) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  unfold reciprocalNum cornerZero uX vY a0
  push_cast
  field_simp
  ring

/-- Twelve times the polynomial part of the expansion of the cube root at infinity. -/
def approxNum (n : ℤ) : ℤ := 24 * n ^ 3 * (n ^ 2 + 2) - 7 * n ^ 2 + 36 * n - 29

theorem reciprocal_bracket (n : ℤ) (hn : 17 ≤ n) :
    (approxNum n - 1) ^ 3 < 12 ^ 3 * reciprocalNum n ∧
      12 ^ 3 * reciprocalNum n < approxNum n ^ 3 := by
  let d := n - 17
  let e := n - 2
  have hd : 0 ≤ d := by dsimp [d]; omega
  have he : 0 ≤ e := by dsimp [e]; omega
  constructor <;> apply sub_pos.mp
  · let P := 1728 * d ^ 10 + 290232 * d ^ 9 + 21509496 * d ^ 8 + 924533424 * d ^ 7
        + 25432820263 * d ^ 6 + 465005412030 * d ^ 5 + 5661745277703 * d ^ 4
        + 44422620742492 * d ^ 3 + 205688419535409 * d ^ 2 + 446239833359718 * d
        + 131718321760393
    calc
      0 < P := by dsimp only [P]; positivity
      _ = _ := by dsimp [P, d, approxNum, reciprocalNum]; ring
  · let P := 3528 * e ^ 9 + 493776 * e ^ 8 + 7335360 * e ^ 7 + 49914665 * e ^ 6
        + 196842624 * e ^ 5 + 488404077 * e ^ 4 + 777977504 * e ^ 3 + 774839403 * e ^ 2
        + 440111448 * e + 108993519
    calc
      0 < P := by dsimp only [P]; positivity
      _ = _ := by dsimp [P, e, approxNum, reciprocalNum]; ring

/-- The entire reciprocal-integer sequence with `n ≥ 2` fails the corner test. -/
theorem reciprocal_no_cube (n : ℤ) (hn : 2 ≤ n) : ¬ ∃ z : ℚ, cornerZero (1 / (n : ℚ)) = z ^ 3 := by
  rintro ⟨z, hz⟩
  have hc : (reciprocalNum n : ℚ) = (2 * (n : ℚ) ^ 4 * z) ^ 3 := by
    rw [reciprocal_clear n (by omega), hz]
    ring
  by_cases h : 17 ≤ n
  · obtain ⟨k, hk⟩ := int_cube_of_rat_cube hc
    obtain ⟨hl, hu⟩ := reciprocal_bracket n h
    rw [hk, ← mul_pow] at hl hu
    have hmono : StrictMono (fun x : ℤ => x ^ 3) := (show Odd 3 by decide).strictMono_pow
    have hkl := hmono.lt_iff_lt.mp hl
    have hku := hmono.lt_iff_lt.mp hu
    omega
  · have hs : certified (reciprocalNum n) = true := by
      interval_cases n <;> decide +kernel
    exact certified_spec hs ⟨_, hc⟩

end OMA.WitnessParametricCorner

#print axioms OMA.WitnessParametricCorner.crossing_shape
#print axioms OMA.WitnessParametricCorner.inverse

#print axioms OMA.WitnessParametricCorner.mixed_family
#print axioms OMA.WitnessParametricCorner.mixed_corner
#print axioms OMA.WitnessParametricCorner.corner_zero
#print axioms OMA.WitnessParametricCorner.reciprocal_one_repeats
#print axioms OMA.WitnessParametricCorner.reciprocal_clear
#print axioms OMA.WitnessParametricCorner.reciprocal_bracket
#print axioms OMA.WitnessParametricCorner.reciprocal_no_cube
