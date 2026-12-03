import RationalGapDenominator
import ResearchClaims
import SixGapProduct

/-!
# Edge characters when the split primes of a gap lie in {7, 13, 19}

Write `x = x.1 + x.2 ζ` in `ℤ[ζ]` with norm `x.1² − x.1 x.2 + x.2²`.  For a modulus `n`, a cube
root of unity `z ∈ ℤ/n` and an exponent `e`, an element is `Good` when
`(x.1 + x.2 z)^e = (x.1 + x.2 z²)^e`; this is multiplicative.

* `supported_good`: if `Good` holds for the six units and for the two elements of norm `3, 7, 13,
  19` (`2 + ζ, 1 − ζ, 3 + ζ, 2 − ζ, 4 + ζ, 3 − ζ, 5 + 2ζ, 3 − 2ζ`), it holds for every element of
  positive norm whose prime factors lie in `{3, 7, 13, 19}`.  The factorization step
  (`step`) is decided modulo each of the four primes.
* `edge_character`: for positive integers `x, y` whose cube gap has no split prime outside
  `{7, 13, 19}`, `(x − z y)^e = (x − z² y)^e`.
* Instances: `edge_102001` (`z = 90795`, `e = 5100`: the phase is a 20th power in `𝔽₁₀₂₀₀₁`)
  and `edge_1621_sq` (`z = 1436`, `e = 810`: the phase is a square in `𝔽₁₆₂₁`).
* `reduction_102001`: in a sorted grid whose six gaps have no split prime outside
  `{7, 13, 19}`, all eighteen axial pairs of residues mod `102001` have distinct cubes and pass the
  20th-power test.
-/

namespace OMA.SemiMagicCubes.FourthSplitEdge

open ResearchClaims

abbrev Coords := ℤ × ℤ

/-- The norm of `x.1 + x.2 ζ`. -/
def norm (x : Coords) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- The product in `ℤ[ζ]`, using `ζ² = −1 − ζ`. -/
def mul (x y : Coords) : Coords :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- The conjugate `x.1 + x.2 ζ²`. -/
def conj (x : Coords) : Coords := (x.1 - x.2, -x.2)

theorem norm_mul (x y : Coords) : norm (mul x y) = norm x * norm y := by
  simp only [norm, mul]
  ring

/-- If `N(π)` divides both coordinates of `x π̄`, then `π ∣ x`. -/
theorem factor_of_dvd (π x : Coords) (hq : norm π ≠ 0)
    (h1 : norm π ∣ (mul x (conj π)).1) (h2 : norm π ∣ (mul x (conj π)).2) :
    ∃ y, x = mul π y := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  refine ⟨(c1, c2), Prod.ext ?_ ?_⟩
  · apply mul_left_cancel₀ hq
    simp only [mul, conj, norm] at hc1 hc2 ⊢
    linear_combination π.1 * hc1 - π.2 * hc2
  · apply mul_left_cancel₀ hq
    simp only [mul, conj, norm] at hc1 hc2 ⊢
    linear_combination π.2 * hc1 + (π.1 - π.2) * hc2

/-- Modulo `q`, every zero of the norm form is a zero of `π` or of `σ`. -/
def Splits (q : ℕ) (π σ : Coords) : Prop :=
  ∀ a b : ZMod q, a ^ 2 - a * b + b ^ 2 = 0 →
    (a * ((π.1 : ZMod q) - π.2) + b * π.2 = 0 ∧ b * π.1 - a * π.2 = 0) ∨
    (a * ((σ.1 : ZMod q) - σ.2) + b * σ.2 = 0 ∧ b * σ.1 - a * σ.2 = 0)

theorem splits3 : Splits 3 (2, 1) (1, -1) := by unfold Splits; decide
theorem splits7 : Splits 7 (3, 1) (2, -1) := by unfold Splits; decide
theorem splits13 : Splits 13 (4, 1) (3, -1) := by unfold Splits; decide
theorem splits19 : Splits 19 (5, 2) (3, -2) := by unfold Splits; decide

/-- A prime `q` dividing a norm is divisible by `π` or `σ`. -/
theorem step {q : ℕ} [hq : Fact q.Prime] (π σ : Coords) (hπ : norm π = q) (hσ : norm σ = q)
    (hsplit : Splits q π σ) (x : Coords) (hx : (q : ℤ) ∣ norm x) : ∃ f y, x = mul f y ∧ norm f = q ∧ (f = π ∨ f = σ) := by
  obtain ⟨a, b⟩ := x
  have h0 : (a : ZMod q) ^ 2 - (a : ZMod q) * b + (b : ZMod q) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (norm (a, b)) q).mpr hx
    simpa [norm] using this
  have key (f : Coords) (hf : norm f = q)
      (h1 : (a : ZMod q) * ((f.1 : ZMod q) - f.2) + b * f.2 = 0)
      (h2 : (b : ZMod q) * f.1 - a * f.2 = 0) : ∃ y, (a, b) = mul f y := by
    apply factor_of_dvd f (a, b) (by rw [hf]; exact_mod_cast hq.out.ne_zero)
    · rw [hf]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
      simp only [mul, conj]
      push_cast
      linear_combination h1
    · rw [hf]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
      simp only [mul, conj]
      push_cast
      linear_combination h2
  rcases hsplit a b h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨y, hy⟩ := key π hπ h1 h2
    exact ⟨π, y, hy, hπ, Or.inl rfl⟩
  · obtain ⟨y, hy⟩ := key σ hσ h1 h2
    exact ⟨σ, y, hy, hσ, Or.inr rfl⟩

/-- Norms with prime factors in `{3, 7, 13, 19}`. -/
def Supported (x : Coords) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ norm x → p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 19

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- Each of `3, 7, 13, 19` dividing a norm splits off one of the eight generators. -/
theorem split_generator (x : Coords) {q : ℕ} (hq : q = 3 ∨ q = 7 ∨ q = 13 ∨ q = 19)
    (hx : (q : ℤ) ∣ norm x) : ∃ f y, x = mul f y ∧ norm f = q ∧
      (f = (2, 1) ∨ f = (1, -1) ∨ f = (3, 1) ∨ f = (2, -1) ∨ f = (4, 1) ∨ f = (3, -1) ∨
        f = (5, 2) ∨ f = (3, -2)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases hq with rfl | rfl | rfl | rfl
  · obtain ⟨f, y, h, n, hf⟩ := step (q := 3) (2, 1) (1, -1) (by decide) (by decide) splits3 x hx
    exact ⟨f, y, h, n, by rcases hf with rfl | rfl <;> simp⟩
  · obtain ⟨f, y, h, n, hf⟩ := step (q := 7) (3, 1) (2, -1) (by decide) (by decide) splits7 x hx
    exact ⟨f, y, h, n, by rcases hf with rfl | rfl <;> simp⟩
  · obtain ⟨f, y, h, n, hf⟩ := step (q := 13) (4, 1) (3, -1) (by decide) (by decide) splits13 x hx
    exact ⟨f, y, h, n, by rcases hf with rfl | rfl <;> simp⟩
  · obtain ⟨f, y, h, n, hf⟩ := step (q := 19) (5, 2) (3, -2) (by decide) (by decide) splits19 x hx
    exact ⟨f, y, h, n, by rcases hf with rfl | rfl <;> simp⟩

/-- A multiplicative property of the units and the eight generators holds on supported norms. -/
theorem supported_good {good : Coords → Prop} (hmul : ∀ x y, good x → good y → good (mul x y))
    (hunit : ∀ x, norm x = 1 → good x)
    (hgen : ∀ f : Coords, (f = (2, 1) ∨ f = (1, -1) ∨ f = (3, 1) ∨ f = (2, -1) ∨ f = (4, 1) ∨
      f = (3, -1) ∨ f = (5, 2) ∨ f = (3, -2)) → good f)
    (x : Coords) (hx : 0 < norm x) (hs : Supported x) : good x := by
  generalize eq : (norm x).natAbs = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have en : (n : ℤ) = norm x := by rw [← eq, Int.natAbs_of_nonneg hx.le]
    by_cases one : n = 1
    · exact hunit x (by omega)
    have prime := Nat.minFac_prime one
    have div : (n.minFac : ℤ) ∣ norm x := by rw [← en]; exact_mod_cast Nat.minFac_dvd n
    obtain ⟨f, y, ex, nf, gf⟩ := split_generator x (hs _ prime div) div
    have prod : norm x = (n.minFac : ℤ) * norm y := by rw [ex, norm_mul, nf]
    have big : (1 : ℤ) < n.minFac := by exact_mod_cast prime.one_lt
    have yp : 0 < norm y := pos_of_mul_pos_right (prod ▸ hx) (by omega)
    have ylt : (norm y).natAbs < n := by
      have lt : norm y < (n : ℤ) := by rw [en, prod]; simpa using mul_lt_mul_of_pos_right big yp
      exact_mod_cast (show ((norm y).natAbs : ℤ) < n by rw [Int.natAbs_of_nonneg yp.le]; exact lt)
    have ys : Supported y := fun p hp hy => hs p hp (hy.trans (prod ▸ dvd_mul_left ..))
    rw [ex]
    exact hmul _ _ (hgen f gf) (ih _ ylt y yp ys rfl)

section Modulus

variable {n : ℕ}

def ev (r : ZMod n) (x : Coords) : ZMod n := (x.1 : ZMod n) + (x.2 : ZMod n) * r

/-- The `e`-th power test for the phase `ev z x / ev z² x`. -/
def Good (z : ZMod n) (e : ℕ) (x : Coords) : Prop := ev z x ^ e = ev (z ^ 2) x ^ e

instance (z : ZMod n) (e : ℕ) (x : Coords) [NeZero n] : Decidable (Good z e x) :=
  inferInstanceAs (Decidable (ev z x ^ e = ev (z ^ 2) x ^ e))

theorem ev_mul {r : ZMod n} (h : r ^ 2 + r + 1 = 0) (x y : Coords) :
    ev r (mul x y) = ev r x * ev r y := by
  simp only [ev, mul]
  push_cast
  linear_combination -(x.2 : ZMod n) * (y.2 : ZMod n) * h

theorem good_mul {z : ZMod n} (hz : z ^ 2 + z + 1 = 0) {e : ℕ} (x y : Coords)
    (hx : Good z e x) (hy : Good z e y) : Good z e (mul x y) := by
  have hz2 : (z ^ 2) ^ 2 + z ^ 2 + 1 = 0 := by linear_combination (z ^ 2 - z + 1) * hz
  unfold Good at *
  rw [ev_mul hz, ev_mul hz2, mul_pow, mul_pow, hx, hy]

theorem units_good {z : ZMod n} {e : ℕ}
    (h : Good z e (1, 0) ∧ Good z e (-1, 0) ∧ Good z e (0, 1) ∧ Good z e (0, -1) ∧
      Good z e (1, 1) ∧ Good z e (-1, -1)) (x : Coords) (hx : norm x = 1) : Good z e x := by
  obtain ⟨a, b⟩ := x
  change a ^ 2 - a * b + b ^ 2 = 1 at hx
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * a - b)]
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * b - a)]
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := h
  interval_cases a <;> interval_cases b <;>
    first
    | (norm_num at hx <;> done)
    | exact u1 | exact u2 | exact u3 | exact u4 | exact u5 | exact u6

open RationalGapDenominator in
/-- The phase of an edge whose cube gap has split primes only in `{7, 13, 19}` passes the test. -/
theorem edge_character {z : ZMod n} (hz : z ^ 2 + z + 1 = 0) {e : ℕ}
    (hunit : ∀ x, norm x = 1 → Good z e x)
    (hgen : ∀ f : Coords, (f = (2, 1) ∨ f = (1, -1) ∨ f = (3, 1) ∨ f = (2, -1) ∨ f = (4, 1) ∨
      f = (3, -1) ∨ f = (5, 2) ∨ f = (3, -2)) → Good z e f)
    {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hs : ∀ p : ℕ, p.Prime → p % 3 = 1 → (p : ℤ) ∣ y ^ 3 - x ^ 3 → p = 7 ∨ p = 13 ∨ p = 19) :
    ((x : ZMod n) - z * y) ^ e = ((x : ZMod n) - z ^ 2 * y) ^ e := by
  obtain ⟨g, a, b, hg, hcop, ha, hb⟩ := Int.exists_gcd_one' (m := x) (n := y)
    (Int.gcd_pos_of_ne_zero_left _ hx.ne')
  have apos : 0 < a := pos_of_mul_pos_left (ha ▸ hx) (by positivity : 0 ≤ (g : ℤ))
  have bpos : 0 < b := pos_of_mul_pos_left (hb ▸ hy) (by positivity : 0 ≤ (g : ℤ))
  have hQ : norm (a, -b) = Q a b := by simp only [norm, Q]; ring
  have fac : y ^ 3 - x ^ 3 = norm (a, -b) * ((b - a) * g ^ 3) := by
    rw [ha, hb, hQ]; simp only [Q]; ring
  have hcube : Q a b ∣ b ^ 3 - a ^ 3 := ⟨b - a, by simp only [Q]; ring⟩
  have supp : Supported (a, -b) := by
    intro p prime div
    have dvd := div.trans (fac ▸ dvd_mul_right ..)
    by_cases hp3 : p = 3
    · exact Or.inl hp3
    by_cases sp : p % 3 = 1
    · exact Or.inr (hs p prime sp dvd)
    exfalso
    have hi : p % 3 = 2 := by
      have nd : ¬ 3 ∣ p := fun d =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d).symm
      omega
    rw [hQ] at div
    have hpa : ¬ (p : ℤ) ∣ a := by
      intro h1
      have h2 : (p : ℤ) ∣ b ^ 2 := by
        have e2 : b ^ 2 = Q a b - a * (a + b) := by simp only [Q]; ring
        rw [e2]
        exact dvd_sub div (dvd_mul_of_dvd_left h1 _)
      have hpb := (Nat.prime_iff_prime_int.mp prime).dvd_of_dvd_pow h2
      have d := Int.dvd_coe_gcd h1 hpb
      rw [hcop] at d
      exact prime.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) d)
    have hba : (p : ℤ) ∣ b - a := root_congr prime hi hpa (div.trans hcube)
    have hab : (p : ℤ) ∣ a - b := by
      rw [show a - b = -(b - a) by ring]
      exact hba.neg_right
    exact Q_not_dvd prime hp3 hpa hab div
  have npos : 0 < norm (a, -b) := by
    rw [hQ]; simp only [Q]; nlinarith [mul_pos apos bpos, sq_nonneg a, sq_nonneg b]
  have good := supported_good (good_mul hz) hunit hgen (a, -b) npos supp
  change ev z (a, -b) ^ e = ev (z ^ 2) (a, -b) ^ e at good
  simp only [ev, Int.cast_neg] at good
  rw [ha, hb]
  push_cast
  have pair (r : ZMod n) : (a : ZMod n) * g - r * ((b : ZMod n) * g) =
      ((a : ZMod n) + -(b : ZMod n) * r) * g := by ring
  rw [pair, pair, mul_pow, mul_pow, good]

end Modulus

-- The two instances

/-- `Good` at `102001`, with the power split as `(·^100)^51` for the kernel. -/
theorem good_102001 (f : Coords)
    (h : (ev (90795 : ZMod 102001) f ^ 100) ^ 51 = (ev ((90795 : ZMod 102001) ^ 2) f ^ 100) ^ 51) :
    Good (90795 : ZMod 102001) 5100 f := by
  unfold Good
  rw [show 5100 = 100 * 51 from rfl, pow_mul, pow_mul]
  exact h

theorem gen_102001 : ∀ f : Coords, (f = (2, 1) ∨ f = (1, -1) ∨ f = (3, 1) ∨ f = (2, -1) ∨
    f = (4, 1) ∨ f = (3, -1) ∨ f = (5, 2) ∨ f = (3, -2)) → Good (90795 : ZMod 102001) 5100 f := by
  rintro f (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact good_102001 _ (by decide +kernel)

theorem unit_102001 : ∀ x, norm x = 1 → Good (90795 : ZMod 102001) 5100 x :=
  units_good ⟨good_102001 _ (by decide +kernel), good_102001 _ (by decide +kernel),
    good_102001 _ (by decide +kernel), good_102001 _ (by decide +kernel),
    good_102001 _ (by decide +kernel), good_102001 _ (by decide +kernel)⟩

/-- The phase is a 20th power in `𝔽₁₀₂₀₀₁`. -/
theorem edge_102001 {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hs : ∀ p : ℕ, p.Prime → p % 3 = 1 → (p : ℤ) ∣ y ^ 3 - x ^ 3 → p = 7 ∨ p = 13 ∨ p = 19) :
    ((x : ZMod 102001) - 90795 * y) ^ 5100 = ((x : ZMod 102001) - 90795 ^ 2 * y) ^ 5100 :=
  edge_character (by decide) unit_102001 gen_102001 hx hy hs

/-- `Good` at `1621`, with the power split as `(·^30)^27` for the kernel. -/
theorem good_1621 (f : Coords)
    (h : (ev (1436 : ZMod 1621) f ^ 30) ^ 27 = (ev ((1436 : ZMod 1621) ^ 2) f ^ 30) ^ 27) :
    Good (1436 : ZMod 1621) 810 f := by
  unfold Good
  rw [show 810 = 30 * 27 from rfl, pow_mul, pow_mul]
  exact h

theorem gen_1621 : ∀ f : Coords, (f = (2, 1) ∨ f = (1, -1) ∨ f = (3, 1) ∨ f = (2, -1) ∨
    f = (4, 1) ∨ f = (3, -1) ∨ f = (5, 2) ∨ f = (3, -2)) → Good (1436 : ZMod 1621) 810 f := by
  rintro f (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact good_1621 _ (by decide +kernel)

/-- The phase is a square in `𝔽₁₆₂₁`. -/
theorem edge_1621_sq {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hs : ∀ p : ℕ, p.Prime → p % 3 = 1 → (p : ℤ) ∣ y ^ 3 - x ^ 3 → p = 7 ∨ p = 13 ∨ p = 19) :
    ((x : ZMod 1621) - 1436 * y) ^ 810 = ((x : ZMod 1621) - 1436 ^ 2 * y) ^ 810 :=
  edge_character (by decide)
    (units_good ⟨good_1621 _ (by decide +kernel), good_1621 _ (by decide +kernel),
      good_1621 _ (by decide +kernel), good_1621 _ (by decide +kernel),
      good_1621 _ (by decide +kernel), good_1621 _ (by decide +kernel)⟩) gen_1621 hx hy hs

-- The grid

private theorem axis_factor (f : Grid ℤ) {j k : Fin 3} (hn : j ≠ k) :
    f k 0 ^ 3 - f j 0 ^ 3 ∣ ∏ t, SixGaps.gap f t := by
  have gap (t : Fin 3) : SixGaps.gap f t ∣ ∏ t, SixGaps.gap f t :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
  have neg (t : Fin 3) : -SixGaps.gap f t ∣ ∏ t, SixGaps.gap f t := by simpa using gap t
  fin_cases j <;> fin_cases k <;> first | contradiction | exact gap 0 | exact gap 1 | exact gap 2 |
    simpa [SixGaps.gap,indexPair] using neg 0 | simpa [SixGaps.gap,indexPair] using neg 1 |
    simpa [SixGaps.gap,indexPair] using neg 2

private theorem row_factor {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) {j k : Fin 3}
    (hn : j ≠ k) : g i k ^ 3 - g i j ^ 3 ∣ SixGaps.gapProduct g := by
  have e : g i k ^ 3 - g i j ^ 3 = g 0 k ^ 3 - g 0 j ^ 3 := by
    linarith only [hg.2.2.2.2 i k, hg.2.2.2.2 i j]
  rw [e]
  exact dvd_mul_of_dvd_right (axis_factor (SixGaps.transpose g) hn) _

private theorem col_factor {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) {i k : Fin 3}
    (hn : i ≠ k) : g k j ^ 3 - g i j ^ 3 ∣ SixGaps.gapProduct g := by
  have e : g k j ^ 3 - g i j ^ 3 = g k 0 ^ 3 - g i 0 ^ 3 := by
    linarith only [hg.2.2.2.2 k j, hg.2.2.2.2 i j]
  rw [e]
  exact dvd_mul_of_dvd_left (axis_factor g hn) _

/-- With split support in `{7, 13, 19}`, all eighteen axial pairs pass the test mod `102001`. -/
theorem reduction_102001 {g : Grid ℤ} (hg : SortedRootGrid g)
    (hs : ∀ p : ℕ, p.Prime → p % 3 = 1 → (p : ℤ) ∣ SixGaps.gapProduct g →
      p = 7 ∨ p = 13 ∨ p = 19) :
    let G : Grid (ZMod 102001) := fun i j => (g i j : ZMod 102001)
    let E (u v : ZMod 102001) :=
      u ^ 3 ≠ v ^ 3 ∧ (u - 90795 * v) ^ 5100 = (u - 90795 ^ 2 * v) ^ 5100
    (∀ i j, G i j ^ 3 + G 0 0 ^ 3 = G i 0 ^ 3 + G 0 j ^ 3) ∧
      (∀ i j k, j ≠ k → E (G i j) (G i k)) ∧ (∀ i j k, i ≠ k → E (G i j) (G k j)) := by
  have edge {u v : ℤ} (hu : 0 < u) (hv : 0 < v) (hd : v ^ 3 - u ^ 3 ∣ SixGaps.gapProduct g) :
      (u : ZMod 102001) ^ 3 ≠ (v : ZMod 102001) ^ 3 ∧
        ((u : ZMod 102001) - 90795 * v) ^ 5100 = ((u : ZMod 102001) - 90795 ^ 2 * v) ^ 5100 := by
    refine ⟨?_, edge_102001 hu hv (fun p prime h1 d => hs p prime h1 (d.trans hd))⟩
    intro same
    have eq : ((v ^ 3 - u ^ 3 : ℤ) : ZMod 102001) = 0 := by push_cast; rw [same, sub_self]
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 102001).mp eq
    have alt := hs 102001 (by norm_num) (by decide) (d.trans hd)
    omega
  refine ⟨fun i j => ?_, fun i j k hn => edge (hg.2.1 i j) (hg.2.1 i k) (row_factor hg i hn),
    fun i j k hn => edge (hg.2.1 i j) (hg.2.1 k j) (col_factor hg j hn)⟩
  simpa only [Int.cast_add, Int.cast_pow] using
    congrArg (fun m : ℤ => (m : ZMod 102001)) (hg.2.2.2.2 i j)

#print axioms supported_good
#print axioms edge_character
#print axioms edge_102001
#print axioms edge_1621_sq
#print axioms reduction_102001

end OMA.SemiMagicCubes.FourthSplitEdge

/- ## Status (2026-11-30)

Checked with pinned Lean 4.33.1 (formal-conjectures 9097e2f9) in import order
`ResearchClaims CubeRectangle RationalGapDenominator SixGapProduct FourthSplitEdge`: exit 0, no
warnings; every axiom report lists only `propext`, `Classical.choice` and `Quot.sound`; no
`sorry`, `native_decide` or new axioms.

Proved: `supported_good`, `edge_character` (any modulus), `edge_102001`, `edge_1621_sq` and
`reduction_102001`.  Not proved here: that no grid over `𝔽₁₀₂₀₀₁` passes all eighteen tests.  It
does not hold: `fourth_split_search.py` finds 48 such grids with `g₀₀ = 1`, each with three zero
entries on a transversal (`fourth_split.md`).
-/
