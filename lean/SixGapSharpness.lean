import Mathlib

/-!
# Local sharpness of the six-gap divisor `2^6 · 3^6 · 7^4 · 13^2`

`SixGapProduct.lean` proves that this number divides the product of the six axial cube gaps
of every integer cube grid. Here, for each of the four primes, an explicit grid shows the
exponent cannot be raised over the corresponding local field: a positive additive integer
value grid with nine distinct cells, every cell a `p`-adic cube (an actual cube root in `ℤ_[p]`
is constructed by Hensel's lemma), whose gap product has `p`-adic valuation exactly
`6, 6, 4, 2` at `p = 2, 3, 7, 13` (`sharp_two`, `sharp_three`, `sharp_seven`, `sharp_thirteen`).

`gapProduct y` multiplies the three column-0 value gaps and the three row-0 value gaps, pairs in
the order `01, 02, 12`. On cube values `g i j ^ 3` of an integer root grid, `gapProduct_cubes`
unfolds it to six cube differences written the same way as `SixGaps.gapProduct g` in
`SixGapProduct.lean`. This file does not import that declaration; the cross-file
identification is separate.

The claim that no further prime is forced (for every other prime a local grid with nine
distinct nonzero cube cells and unit gap product) is the proposition `NoFurtherForcedPrime`,
proved in `SixGapUnforced.lean`.
-/

namespace OMA.SemiMagicCubes.SixGapSharpness

/-- Row or column pair number `0, 1, 2` in increasing index order (as in `CubeRectangle.lean`). -/
def indexPair : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

/-- Additive value grid: every cell is a row offset plus a column offset. -/
def IsAdditive (y : Fin 3 → Fin 3 → ℤ) : Prop := ∀ i j, y i j + y 0 0 = y i 0 + y 0 j

/-- The six axial value gaps: column-0 gaps over row pairs and row-0 gaps over column pairs.
In an additive grid every column (row) has the same three gaps. -/
def gapProduct (y : Fin 3 → Fin 3 → ℤ) : ℤ :=
  (∏ s, (y (indexPair s).2 0 - y (indexPair s).1 0)) *
    ∏ s, (y 0 (indexPair s).2 - y 0 (indexPair s).1)

/-- On cube values of an integer root grid: the six cube differences, in the same form as the
expression defining `SixGaps.gapProduct` (that declaration is not imported here). -/
theorem gapProduct_cubes (g : Fin 3 → Fin 3 → ℤ) :
    gapProduct (fun i j => g i j ^ 3) =
      (∏ s, (g (indexPair s).2 0 ^ 3 - g (indexPair s).1 0 ^ 3)) *
        ∏ s, (g 0 (indexPair s).2 ^ 3 - g 0 (indexPair s).1 ^ 3) := rfl

/-- Exact `p`-adic valuation from two divisibility facts. -/
theorem padicValInt_eq {p : ℕ} [Fact p.Prime] {z : ℤ} {n : ℕ} (h1 : (p : ℤ) ^ n ∣ z)
    (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ z) : padicValInt p z = n := by
  have hz : z ≠ 0 := by rintro rfl; exact h2 (dvd_zero _)
  have hle := (padicValInt_dvd_iff (p := p) n z).mp h1
  have hlt : ¬ n + 1 ≤ padicValInt p z := fun h =>
    h2 ((padicValInt_dvd_iff (p := p) (n + 1) z).mpr (Or.inr h))
  omega

/-- Hensel for `X³ - u`. -/
theorem hensel_cube {p : ℕ} [Fact p.Prime] {u a : ℤ_[p]} (h : ‖a ^ 3 - u‖ < ‖3 * a ^ 2‖ ^ 2) :
    ∃ ρ : ℤ_[p], ρ ^ 3 = u := by
  generalize hu : u = c at h
  set F : Polynomial ℤ_[p] := Polynomial.X ^ 3 - Polynomial.C c with hF
  have hev : ∀ z : ℤ_[p], Polynomial.aeval z F = z ^ 3 - c := by intro z; simp [F]
  have hder : ∀ z : ℤ_[p], Polynomial.aeval z (Polynomial.derivative F) = 3 * z ^ 2 := by
    intro z; simp [F]; left; norm_num
  have hnorm : ‖Polynomial.aeval a F‖ < ‖Polynomial.aeval a (Polynomial.derivative F)‖ ^ 2 := by
    rw [hev, hder]; exact h
  obtain ⟨ρ, hρ, -⟩ := hensels_lemma hnorm
  exact ⟨ρ, by rw [hev, sub_eq_zero] at hρ; exact hρ⟩

lemma norm_int_eq_one {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : ¬ (p : ℤ) ∣ z) : ‖(z : ℤ_[p])‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => hz ((PadicInt.norm_int_lt_one_iff_dvd z).mp h))

/-- A unit `u` with `a³ ≡ u (mod p)`, `p ∤ 3a`, is a cube in `ℤ_[p]`. -/
theorem cube_of_mod_p {p : ℕ} [Fact p.Prime] {u a : ℤ} (h3 : ¬ (p : ℤ) ∣ 3 * a ^ 2)
    (hd : (p : ℤ) ∣ a ^ 3 - u) : ∃ ρ : ℤ_[p], ρ ^ 3 = u := by
  refine hensel_cube (a := (a : ℤ_[p])) ?_
  have h1 : ‖((3 * a ^ 2 : ℤ) : ℤ_[p])‖ = 1 := norm_int_eq_one h3
  have h2 : ‖((a ^ 3 - u : ℤ) : ℤ_[p])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd _).mpr hd
  push_cast at h1 h2
  rw [h1, one_pow]; exact h2

/-- At 3: a unit `u` with `a³ ≡ u (mod 27)`, `3 ∤ a`, is a cube in `ℤ_[3]`. -/
theorem cube_of_mod_27 {u a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (hd : (27 : ℤ) ∣ a ^ 3 - u) :
    ∃ ρ : ℤ_[3], ρ ^ 3 = u := by
  refine hensel_cube (a := (a : ℤ_[3])) ?_
  have ha1 : ‖((a ^ 2 : ℤ) : ℤ_[3])‖ = 1 := norm_int_eq_one (p := 3) (by
    intro h; exact ha (Int.Prime.dvd_mul' (by norm_num) (by simpa [sq] using h) |>.elim id id))
  have h3 : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 3)
  have hsmall : ‖((a ^ 3 - u : ℤ) : ℤ_[3])‖ ≤ (3 : ℝ) ^ (-(3 : ℕ) : ℤ) :=
    PadicInt.norm_int_le_pow_iff_dvd.mpr (by norm_num; exact hd)
  push_cast at ha1 hsmall
  rw [norm_mul, h3, ha1, mul_one]
  calc ‖(a : ℤ_[3]) ^ 3 - u‖ ≤ (3 : ℝ) ^ (-(3 : ℤ)) := hsmall
    _ < ((3 : ℝ)⁻¹) ^ 2 := by norm_num

/-- A cell `p^(3k) u` whose unit part has a cube root in `ℤ_[p]` has one too. -/
theorem cell_cube {p : ℕ} [Fact p.Prime] {y u : ℤ} (k : ℕ) (hy : y = (p : ℤ) ^ (3 * k) * u)
    (hu : ∃ ρ : ℤ_[p], ρ ^ 3 = u) : ∃ x : ℤ_[p], x ^ 3 = y := by
  obtain ⟨ρ, hρ⟩ := hu
  exact ⟨(p : ℤ_[p]) ^ k * ρ, by rw [mul_pow, hρ, hy, ← pow_mul, mul_comm k 3]; push_cast; ring⟩

/-- The certified properties of one sharpness grid. -/
def Sharp (p : ℕ) [Fact p.Prime] (e : ℕ) (y : Fin 3 → Fin 3 → ℤ) : Prop :=
  IsAdditive y ∧ (∀ i j, 0 < y i j) ∧ (∀ i j i' j', y i j = y i' j' → i = i' ∧ j = j') ∧
    (∀ i j, ∃ x : ℤ_[p], x ^ 3 = (y i j : ℤ_[p])) ∧ padicValInt p (gapProduct y) = e

def gridTwo : Fin 3 → Fin 3 → ℤ := ![![513, 521, 504], ![457, 465, 448], ![576, 584, 567]]
def kTwo : Fin 3 → Fin 3 → ℕ := ![![0, 0, 1], ![0, 0, 2], ![2, 1, 0]]
def uTwo : Fin 3 → Fin 3 → ℤ := ![![513, 521, 63], ![457, 465, 7], ![9, 73, 567]]
def aTwo : Fin 3 → Fin 3 → ℤ := ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1]]

def gridThree : Fin 3 → Fin 3 → ℤ := ![![19898, 19682, 19656], ![19952, 19736, 19710], ![20412, 20196, 20170]]
def kThree : Fin 3 → Fin 3 → ℕ := ![![0, 0, 1], ![0, 0, 1], ![2, 1, 0]]
def uThree : Fin 3 → Fin 3 → ℤ := ![![19898, 19682, 728], ![19952, 19736, 730], ![28, 748, 20170]]
def aThree : Fin 3 → Fin 3 → ℤ := ![![8, 8, 8], ![8, 8, 1], ![1, 7, 1]]

def gridSeven : Fin 3 → Fin 3 → ℤ := ![![330, 351, 349], ![337, 358, 356], ![323, 344, 342]]
def kSeven : Fin 3 → Fin 3 → ℕ := ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]
def uSeven : Fin 3 → Fin 3 → ℤ := ![![330, 351, 349], ![337, 358, 356], ![323, 344, 342]]
def aSeven : Fin 3 → Fin 3 → ℤ := ![![1, 1, 3], ![1, 1, 3], ![1, 1, 3]]

def gridThirteen : Fin 3 → Fin 3 → ℤ := ![![2179, 2192, 2183], ![2205, 2218, 2209], ![2198, 2211, 2202]]
def kThirteen : Fin 3 → Fin 3 → ℕ := ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]
def uThirteen : Fin 3 → Fin 3 → ℤ := ![![2179, 2192, 2183], ![2205, 2218, 2209], ![2198, 2211, 2202]]
def aThirteen : Fin 3 → Fin 3 → ℤ := ![![2, 2, 4], ![2, 2, 4], ![1, 1, 7]]


instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- 2: the exponent 6 is attained. -/
theorem sharp_two : Sharp 2 6 gridTwo := by
  refine ⟨by unfold IsAdditive; decide, by decide, by decide, fun i j => ?_, ?_⟩
  · refine cell_cube (kTwo i j) (u := uTwo i j) (by revert i j; decide) ?_
    exact cube_of_mod_p (a := aTwo i j) (by revert i j; decide) (by revert i j; decide)
  · exact padicValInt_eq (by decide) (by decide)

/-- 3: the exponent 6 is attained. -/
theorem sharp_three : Sharp 3 6 gridThree := by
  refine ⟨by unfold IsAdditive; decide, by decide, by decide, fun i j => ?_, ?_⟩
  · refine cell_cube (kThree i j) (u := uThree i j) (by revert i j; decide) ?_
    exact cube_of_mod_27 (a := aThree i j) (by revert i j; decide) (by revert i j; decide)
  · exact padicValInt_eq (by decide) (by decide)

/-- 7: the exponent 4 is attained. -/
theorem sharp_seven : Sharp 7 4 gridSeven := by
  refine ⟨by unfold IsAdditive; decide, by decide, by decide, fun i j => ?_, ?_⟩
  · refine cell_cube (kSeven i j) (u := uSeven i j) (by revert i j; decide) ?_
    exact cube_of_mod_p (a := aSeven i j) (by revert i j; decide) (by revert i j; decide)
  · exact padicValInt_eq (by decide) (by decide)

/-- 13: the exponent 2 is attained. -/
theorem sharp_thirteen : Sharp 13 2 gridThirteen := by
  refine ⟨by unfold IsAdditive; decide, by decide, by decide, fun i j => ?_, ?_⟩
  · refine cell_cube (kThirteen i j) (u := uThirteen i j) (by revert i j; decide) ?_
    exact cube_of_mod_p (a := aThirteen i j) (by revert i j; decide) (by revert i j; decide)
  · exact padicValInt_eq (by decide) (by decide)

/-- No prime other than 2, 3, 7, 13 is forced into the gap product: for every other prime `p`
there is an additive integer value grid with nine distinct nonzero `p`-adic cube cells whose gap
product is a `p`-adic unit. Proved as `noFurtherForcedPrime` in `SixGapUnforced.lean`. -/
def NoFurtherForcedPrime : Prop :=
  ∀ p : ℕ, ∀ _ : Fact p.Prime, p ≠ 2 → p ≠ 3 → p ≠ 7 → p ≠ 13 →
    ∃ y : Fin 3 → Fin 3 → ℤ, IsAdditive y ∧
      (∀ i j i' j', y i j = y i' j' → i = i' ∧ j = j') ∧
      (∀ i j, y i j ≠ 0 ∧ ∃ x : ℤ_[p], x ^ 3 = (y i j : ℤ_[p])) ∧
      ¬ (p : ℤ) ∣ gapProduct y

end OMA.SemiMagicCubes.SixGapSharpness

#print axioms OMA.SemiMagicCubes.SixGapSharpness.gapProduct_cubes
#print axioms OMA.SemiMagicCubes.SixGapSharpness.padicValInt_eq
#print axioms OMA.SemiMagicCubes.SixGapSharpness.hensel_cube
#print axioms OMA.SemiMagicCubes.SixGapSharpness.cube_of_mod_p
#print axioms OMA.SemiMagicCubes.SixGapSharpness.cube_of_mod_27
#print axioms OMA.SemiMagicCubes.SixGapSharpness.sharp_two
#print axioms OMA.SemiMagicCubes.SixGapSharpness.sharp_three
#print axioms OMA.SemiMagicCubes.SixGapSharpness.sharp_seven
#print axioms OMA.SemiMagicCubes.SixGapSharpness.sharp_thirteen
