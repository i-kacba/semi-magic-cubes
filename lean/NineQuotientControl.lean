import RectangleQuotient

/-!
# Controls for the nine rectangle quotients

For positive axis gaps `H = (h₁, h₂, h₁+h₂)` and `V = (v₁, v₂, v₁+v₂)` every rectangle of a grid
gives a point with `X > 0` on `Y² = X³ + (3HX + 4HV²)²` (`RectangleQuotient.grid_ratio_point`,
vertical gap `m = V`, horizontal gap `n = H`).  This file checks explicit points for three shapes,
so the nine-curve test alone cannot exclude them:

* `kacperA` (H = 3, 228, 231; V = 60, 70, 130) and `kacperB` (H = 1, 13, 14; V = 45, 60, 105):
  the supplied points on the nine reduced face curves, nine distinct offsets without a three-term
  progression, the split primes of the axis product, and for every point a doubling certificate:
  on the integral short model `y² = x³ + A x + B` (`x = X + 3n²`) the point has `y ≠ 0` and `2P`
  has non-integral `x`, so under the Nagell–Lutz theorem (`NagellLutz`, a hypothesis here) the
  point has infinite order.
* `shape18` (h = 5, 53; v = 34, 47): explicit points with `X > 0` on all nine face curves and on
  all nine transposed curves (gaps exchanged), nine distinct offsets without a three-term
  progression.

Which supplied points come from rectangles (the lift and common-`t` conditions) is treated
elsewhere.
-/

namespace OMA.SemiMagicCubes.NineQuotientControl

open RectangleQuotient WeierstrassCurve WeierstrassCurve.Affine

/-- The curve only depends on the ratio `m/n`. -/
theorem scale {m n g M N : ℚ} (hg : 0 < g) (hM : g * m = M) (hN : g * n = N)
    (h : PositivePoint m n) : PositivePoint M N := by
  obtain ⟨X, Y, hX, hY⟩ := h
  subst hM hN
  exact ⟨g ^ 2 * X, g ^ 3 * Y, by positivity, by linear_combination g ^ 6 * hY⟩

/-- The integral short model `y² = x³ + A x + B`. -/
def W (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

/-- The translation `x = X + 3n²` takes the face curve to the short model. -/
theorem short_model (m n X Y : ℚ) : Y ^ 2 = X ^ 3 + (3 * n * X + 4 * n * m ^ 2) ^ 2 ↔
    Y ^ 2 = (X + 3 * n ^ 2) ^ 3 + (24 * n ^ 2 * m ^ 2 - 27 * n ^ 4) * (X + 3 * n ^ 2) +
      (54 * n ^ 6 - 72 * n ^ 4 * m ^ 2 + 16 * n ^ 2 * m ^ 4) := by
  constructor <;> intro h <;> linear_combination h

/-- The Nagell–Lutz theorem for the short model, used as a hypothesis: a point of finite order
has integral `x`. -/
def NagellLutz (A B : ℤ) : Prop :=
  ∀ (x y : ℚ) (h : (W A B).toAffine.Nonsingular x y),
    IsOfFinAddOrder (Point.some x y h) → ∃ k : ℤ, x = k

theorem nonsingular {A B : ℤ} {x y : ℚ} (he : y ^ 2 = x ^ 3 + A * x + B) (hy : y ≠ 0) :
    (W A B).toAffine.Nonsingular x y := by
  rw [nonsingular_iff']
  refine ⟨by rw [equation_iff]; simp only [W]; linear_combination he, Or.inr ?_⟩
  simp only [W]
  intro h
  exact hy (by linarith)

/-- Doubling certificate: `y ≠ 0` and `x(2P)` is not an integer, so `P` has infinite order
under Nagell–Lutz. -/
theorem nontorsion_of_double {A B : ℤ} (hNL : NagellLutz A B) {x y : ℚ}
    (h : (W A B).toAffine.Nonsingular x y) (hy : y ≠ 0)
    (hint : ∀ k : ℤ, ((3 * x ^ 2 + A) / (2 * y)) ^ 2 - 2 * x ≠ k) :
    ¬ IsOfFinAddOrder (Point.some x y h : (W A B).toAffine.Point) := by
  intro hP
  have hne : y ≠ (W A B).toAffine.negY x y := by
    simp only [negY, W]
    intro e
    exact hy (by linarith)
  have h2 := hP.add hP
  rw [Point.add_self_of_Y_ne hne] at h2
  obtain ⟨k, hk⟩ := hNL _ _ _ h2
  apply hint k
  rw [← hk, slope_of_Y_ne rfl hne]
  simp only [addX, negY, W]
  ring

/-- An explicit non-integer: `e = num/den` with `den ∤ num`. -/
theorem not_int_of_eq {e c : ℚ} (he : e = c) (num : ℤ) (den : ℕ) (hc : c * den = num)
    (hnd : ¬ (den : ℤ) ∣ num) : ∀ k : ℤ, e ≠ k := by
  intro k hk
  apply hnd
  refine ⟨k, ?_⟩
  have : (num : ℚ) = (den : ℚ) * k := by rw [← hc, ← he, hk]; ring
  exact_mod_cast this

/-- The certificate from the face-curve point `(X, Y)` of ratio `m/n`. -/
theorem nontorsion {A B : ℤ} (hNL : NagellLutz A B) {X Y m n : ℚ}
    (hA : (A : ℚ) = 24 * n ^ 2 * m ^ 2 - 27 * n ^ 4)
    (hB : (B : ℚ) = 54 * n ^ 6 - 72 * n ^ 4 * m ^ 2 + 16 * n ^ 2 * m ^ 4)
    (he : Y ^ 2 = X ^ 3 + (3 * n * X + 4 * n * m ^ 2) ^ 2) (hy : Y ≠ 0)
    (hint : ∀ k : ℤ, ((3 * (X + 3 * n ^ 2) ^ 2 + A) / (2 * Y)) ^ 2 - 2 * (X + 3 * n ^ 2) ≠ k) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (X + 3 * n ^ 2) Y h : (W A B).toAffine.Point) := by
  have he' : Y ^ 2 = (X + 3 * n ^ 2) ^ 3 + A * (X + 3 * n ^ 2) + B := by
    rw [hA, hB]
    exact (short_model m n X Y).mp he
  exact ⟨nonsingular he' hy, nontorsion_of_double hNL (nonsingular he' hy) hy hint⟩

/-- A point whose own `x` is not an integer has infinite order under Nagell–Lutz. -/
theorem nontorsion_direct {A B : ℤ} (hNL : NagellLutz A B) {X Y m n : ℚ}
    (hA : (A : ℚ) = 24 * n ^ 2 * m ^ 2 - 27 * n ^ 4)
    (hB : (B : ℚ) = 54 * n ^ 6 - 72 * n ^ 4 * m ^ 2 + 16 * n ^ 2 * m ^ 4)
    (he : Y ^ 2 = X ^ 3 + (3 * n * X + 4 * n * m ^ 2) ^ 2) (hy : Y ≠ 0)
    (hint : ∀ k : ℤ, X + 3 * n ^ 2 ≠ k) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (X + 3 * n ^ 2) Y h : (W A B).toAffine.Point) := by
  have he' : Y ^ 2 = (X + 3 * n ^ 2) ^ 3 + A * (X + 3 * n ^ 2) + B := by
    rw [hA, hB]
    exact (short_model m n X Y).mp he
  refine ⟨nonsingular he' hy, fun hP => ?_⟩
  obtain ⟨k, hk⟩ := hNL _ _ _ hP
  exact hint k hk


/-! ### Control `kacperA`: H = (3, 228, 231), V = (60, 70, 130) -/

def kacperACells : List ℕ := [0, 3, 231, 60, 63, 291, 130, 133, 361]

theorem kacperA_distinct : kacperACells.Nodup := by decide

theorem kacperA_apFree : ∀ a ∈ kacperACells, ∀ b ∈ kacperACells, ∀ c ∈ kacperACells,
    a + c = 2 * b → a = c := by decide

/-- Split primes of the axis product `3·228·231·60·70·130`. -/
theorem kacperA_split_support (p : ℕ) (hp : p.Prime) (h1 : p % 3 = 1)
    (hd : p ∣ 3*228*231*60*70*130) : p = 7 ∨ p = 13 ∨ p = 19 := by
  have hm := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hd⟩
  rw [show (3*228*231*60*70*130 : ℕ) = 86270184000 by norm_num] at hm
  simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

/-- The supplied points on the nine reduced face curves `m/n = V/H`, row-major. -/
theorem kacperA_points :
    PositivePoint 20 1 ∧
    PositivePoint 5 19 ∧
    PositivePoint 20 77 ∧
    PositivePoint 70 3 ∧
    PositivePoint 35 114 ∧
    PositivePoint 10 33 ∧
    PositivePoint 130 3 ∧
    PositivePoint 65 114 ∧
    PositivePoint 130 231 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(120 : ℚ), (2360 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(7980 : ℚ), (846640 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(960 : ℚ), (346240 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(1960 : ℚ), (115640 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(11172 : ℚ), (4535832 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(2200 : ℚ), (253000 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(6760 : ℚ), (615160 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(14725 : ℚ), (7188175 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(270400 : ℚ), (246942800 : ℚ), by norm_num, by norm_num⟩

/-- All nine face curves of the shape, at the actual gaps, have a point with `X > 0`. -/
theorem kacperA_faces :
    PositivePoint 60 3 ∧
    PositivePoint 60 228 ∧
    PositivePoint 60 231 ∧
    PositivePoint 70 3 ∧
    PositivePoint 70 228 ∧
    PositivePoint 70 231 ∧
    PositivePoint 130 3 ∧
    PositivePoint 130 228 ∧
    PositivePoint 130 231 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := kacperA_points
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact scale (g := 3) (by norm_num) (by norm_num) (by norm_num) p0
  · exact scale (g := 12) (by norm_num) (by norm_num) (by norm_num) p1
  · exact scale (g := 3) (by norm_num) (by norm_num) (by norm_num) p2
  · exact p3
  · exact scale (g := 2) (by norm_num) (by norm_num) (by norm_num) p4
  · exact scale (g := 7) (by norm_num) (by norm_num) (by norm_num) p5
  · exact p6
  · exact scale (g := 2) (by norm_num) (by norm_num) (by norm_num) p7
  · exact p8

/-- `2P` on the short model of `m/n = 20/1` has `x = -384357/3481`, not an integer. -/
theorem kacperA_nontorsion_0 (hNL : NagellLutz (9573) (2531254)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((120 : ℚ) + 3 * (1 : ℚ) ^ 2) (2360 : ℚ) h :
      (W (9573) (2531254)).toAffine.Point) :=
  nontorsion hNL (m := 20) (n := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((-384357 : ℚ) / 3481)) (by norm_num) (-384357)
      3481 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 5/19` has `x = 771787467/310249`, not an integer. -/
theorem kacperA_nontorsion_1 (hNL : NagellLutz (-3302067) (2309509774)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((7980 : ℚ) + 3 * (19 : ℚ) ^ 2) (846640 : ℚ) h :
      (W (-3302067) (2309509774)).toAffine.Point) :=
  nontorsion hNL (m := 5) (n := 19) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((771787467 : ℚ) / 310249)) (by norm_num) (771787467)
      310249 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 20/77` has `x = 5071254147/292681`, not an integer. -/
theorem kacperA_nontorsion_2 (hNL : NagellLutz (-892213707) (10257579184006)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((960 : ℚ) + 3 * (77 : ℚ) ^ 2) (346240 : ℚ) h :
      (W (-892213707) (10257579184006)).toAffine.Point) :=
  nontorsion hNL (m := 20) (n := 77) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((5071254147 : ℚ) / 292681)) (by norm_num) (5071254147)
      292681 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 70/3` has `x = -3002813/3481`, not an integer. -/
theorem kacperA_nontorsion_3 (hNL : NagellLutz (1056213) (3428902566)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((1960 : ℚ) + 3 * (3 : ℚ) ^ 2) (115640 : ℚ) h :
      (W (1056213) (3428902566)).toAffine.Point) :=
  nontorsion hNL (m := 70) (n := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((-3002813 : ℚ) / 3481)) (by norm_num) (-3002813)
      3481 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 35/114` has `x = 31688409/841`, not an integer. -/
theorem kacperA_nontorsion_4 (hNL : NagellLutz (-4178110032) (103943927041344)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((11172 : ℚ) + 3 * (114 : ℚ) ^ 2) (4535832 : ℚ) h :
      (W (-4178110032) (103943927041344)).toAffine.Point) :=
  nontorsion hNL (m := 35) (n := 114) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((31688409 : ℚ) / 841)) (by norm_num) (31688409)
      841 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 10/33` has `x = 1718035/529`, not an integer. -/
theorem kacperA_nontorsion_5 (hNL : NagellLutz (-29406267) (61374879126)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((2200 : ℚ) + 3 * (33 : ℚ) ^ 2) (253000 : ℚ) h :
      (W (-29406267) (61374879126)).toAffine.Point) :=
  nontorsion hNL (m := 10) (n := 33) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((1718035 : ℚ) / 529)) (by norm_num) (1718035)
      529 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 130/3` has `x = -13877/49`, not an integer. -/
theorem kacperA_nontorsion_6 (hNL : NagellLutz (3648213) (41029318566)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((6760 : ℚ) + 3 * (3 : ℚ) ^ 2) (615160 : ℚ) h :
      (W (3648213) (41029318566)).toAffine.Point) :=
  nontorsion hNL (m := 130) (n := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((-13877 : ℚ) / 49)) (by norm_num) (-13877)
      49 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 65/114` has `x = 31451831882953/916030756`, not an integer. -/
theorem kacperA_nontorsion_7 (hNL : NagellLutz (-3242398032) (70862141185344)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((14725 : ℚ) + 3 * (114 : ℚ) ^ 2) (7188175 : ℚ) h :
      (W (-3242398032) (70862141185344)).toAffine.Point) :=
  nontorsion hNL (m := 65) (n := 114) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((31451831882953 : ℚ) / 916030756)) (by norm_num) (31451831882953)
      916030756 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 130/231` has `x = 13175587363/78961`, not an integer. -/
theorem kacperA_nontorsion_8 (hNL : NagellLutz (-55236479067) (4983890534550774)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((270400 : ℚ) + 3 * (231 : ℚ) ^ 2) (246942800 : ℚ) h :
      (W (-55236479067) (4983890534550774)).toAffine.Point) :=
  nontorsion hNL (m := 130) (n := 231) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((13175587363 : ℚ) / 78961)) (by norm_num) (13175587363)
      78961 (by norm_num) (by norm_num))

/-! ### Control `kacperB`: H = (1, 13, 14), V = (45, 60, 105) -/

def kacperBCells : List ℕ := [0, 1, 14, 45, 46, 59, 105, 106, 119]

theorem kacperB_distinct : kacperBCells.Nodup := by decide

theorem kacperB_apFree : ∀ a ∈ kacperBCells, ∀ b ∈ kacperBCells, ∀ c ∈ kacperBCells,
    a + c = 2 * b → a = c := by decide

/-- Split primes of the axis product `1·13·14·45·60·105`. -/
theorem kacperB_split_support (p : ℕ) (hp : p.Prime) (h1 : p % 3 = 1)
    (hd : p ∣ 1*13*14*45*60*105) : p = 7 ∨ p = 13 := by
  have hm := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hd⟩
  rw [show (1*13*14*45*60*105 : ℕ) = 51597000 by norm_num] at hm
  simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

/-- The supplied points on the nine reduced face curves `m/n = V/H`, row-major. -/
theorem kacperB_points :
    PositivePoint 45 1 ∧
    PositivePoint 45 13 ∧
    PositivePoint 45 14 ∧
    PositivePoint 60 1 ∧
    PositivePoint 60 13 ∧
    PositivePoint 30 7 ∧
    PositivePoint 105 1 ∧
    PositivePoint 105 13 ∧
    PositivePoint 15 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(675 : ℚ), (20250 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(1404 : ℚ), (168480 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(8100 : ℚ), (858600 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(360 : ℚ), (16920 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(3600 : ℚ), (392400 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(1800 : ℚ), (99000 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(1260 : ℚ), (65520 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(441000 : ℚ), (293397300 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨(1800 : ℚ), (77400 : ℚ), by norm_num, by norm_num⟩

/-- All nine face curves of the shape, at the actual gaps, have a point with `X > 0`. -/
theorem kacperB_faces :
    PositivePoint 45 1 ∧
    PositivePoint 45 13 ∧
    PositivePoint 45 14 ∧
    PositivePoint 60 1 ∧
    PositivePoint 60 13 ∧
    PositivePoint 60 14 ∧
    PositivePoint 105 1 ∧
    PositivePoint 105 13 ∧
    PositivePoint 105 14 := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := kacperB_points
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact scale (g := 2) (by norm_num) (by norm_num) (by norm_num) p5
  · exact p6
  · exact p7
  · exact scale (g := 7) (by norm_num) (by norm_num) (by norm_num) p8

/-- `2P` on the short model of `m/n = 45/1` has `x = -1815/16`, not an integer. -/
theorem kacperB_nontorsion_0 (hNL : NagellLutz (48573) (65464254)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((675 : ℚ) + 3 * (1 : ℚ) ^ 2) (20250 : ℚ) h :
      (W (48573) (65464254)).toAffine.Point) :=
  nontorsion hNL (m := 45) (n := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((-1815 : ℚ) / 16)) (by norm_num) (-1815)
      16 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 45/13` has `x = -21021/25`, not an integer. -/
theorem kacperB_nontorsion_1 (hNL : NagellLutz (7442253) (7184543886)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((1404 : ℚ) + 3 * (13 : ℚ) ^ 2) (168480 : ℚ) h :
      (W (7442253) (7184543886)).toAffine.Point) :=
  nontorsion hNL (m := 45) (n := 13) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((-21021 : ℚ) / 25)) (by norm_num) (-21021)
      25 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 45/14` has `x = 3767817/2809`, not an integer. -/
theorem kacperB_nontorsion_2 (hNL : NagellLutz (8488368) (7665102144)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((8100 : ℚ) + 3 * (14 : ℚ) ^ 2) (858600 : ℚ) h :
      (W (8488368) (7665102144)).toAffine.Point) :=
  nontorsion hNL (m := 45) (n := 14) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((3767817 : ℚ) / 2809)) (by norm_num) (3767817)
      2809 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 60/1` has `x = -1156173/2209`, not an integer. -/
theorem kacperB_nontorsion_3 (hNL : NagellLutz (86373) (207100854)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((360 : ℚ) + 3 * (1 : ℚ) ^ 2) (16920 : ℚ) h :
      (W (86373) (207100854)).toAffine.Point) :=
  nontorsion hNL (m := 60) (n := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((-1156173 : ℚ) / 2209)) (by norm_num) (-1156173)
      2209 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 60/13` has `x = -17505933/11881`, not an integer. -/
theorem kacperB_nontorsion_4 (hNL : NagellLutz (13830453) (27901476486)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((3600 : ℚ) + 3 * (13 : ℚ) ^ 2) (392400 : ℚ) h :
      (W (13830453) (27901476486)).toAffine.Point) :=
  nontorsion hNL (m := 60) (n := 13) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((-17505933 : ℚ) / 11881)) (by norm_num) (-17505933)
      11881 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 30/7` has `x = 795/121`, not an integer. -/
theorem kacperB_nontorsion_5 (hNL : NagellLutz (993573) (485808246)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((1800 : ℚ) + 3 * (7 : ℚ) ^ 2) (99000 : ℚ) h :
      (W (993573) (485808246)).toAffine.Point) :=
  nontorsion hNL (m := 30) (n := 7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((795 : ℚ) / 121)) (by norm_num) (795)
      121 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 105/1` has `x = -175893/169`, not an integer. -/
theorem kacperB_nontorsion_6 (hNL : NagellLutz (264573) (1944016254)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((1260 : ℚ) + 3 * (1 : ℚ) ^ 2) (65520 : ℚ) h :
      (W (264573) (1944016254)).toAffine.Point) :=
  nontorsion hNL (m := 105) (n := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((-175893 : ℚ) / 169)) (by norm_num) (-175893)
      169 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 105/13` has `x = 4882081113363/44262409`, not an integer. -/
theorem kacperB_nontorsion_7 (hNL : NagellLutz (43946253) (306261815886)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((441000 : ℚ) + 3 * (13 : ℚ) ^ 2) (293397300 : ℚ) h :
      (W (43946253) (306261815886)).toAffine.Point) :=
  nontorsion hNL (m := 105) (n := 13) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((4882081113363 : ℚ) / 44262409)) (by norm_num) (4882081113363)
      44262409 (by norm_num) (by norm_num))

/-- `2P` on the short model of `m/n = 15/2` has `x = 817788/1849`, not an integer. -/
theorem kacperB_nontorsion_8 (hNL : NagellLutz (21168) (2984256)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((1800 : ℚ) + 3 * (2 : ℚ) ^ 2) (77400 : ℚ) h :
      (W (21168) (2984256)).toAffine.Point) :=
  nontorsion hNL (m := 15) (n := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((817788 : ℚ) / 1849)) (by norm_num) (817788)
      1849 (by norm_num) (by norm_num))

/-! ### Control `shape18`: H = (5, 53, 58), V = (34, 47, 81), both orientations -/

def shape18Cells : List ℕ := [0, 5, 58, 34, 39, 92, 81, 86, 139]

theorem shape18_distinct : shape18Cells.Nodup := by decide

theorem shape18_apFree : ∀ a ∈ shape18Cells, ∀ b ∈ shape18Cells, ∀ c ∈ shape18Cells,
    a + c = 2 * b → a = c := by decide

/-- The axis product `5·53·58·34·47·81` has no prime `≡ 1 (mod 3)`. -/
theorem shape18_no_split (p : ℕ) (hp : p.Prime) (h1 : p % 3 = 1)
    (hd : p ∣ 5*53*58*34*47*81) : False := by
  have hm := (Nat.mem_primeFactorsList (by norm_num)).mpr ⟨hp, hd⟩
  rw [show (5*53*58*34*47*81 : ℕ) = 1989462060 by norm_num] at hm
  simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

/-- Points with `X > 0` on the nine face curves and the nine transposed curves. -/
theorem shape18_points :
    PositivePoint 34 5 ∧
    PositivePoint 34 53 ∧
    PositivePoint 34 58 ∧
    PositivePoint 47 5 ∧
    PositivePoint 47 53 ∧
    PositivePoint 47 58 ∧
    PositivePoint 81 5 ∧
    PositivePoint 81 53 ∧
    PositivePoint 81 58 ∧
    PositivePoint 5 34 ∧
    PositivePoint 53 34 ∧
    PositivePoint 58 34 ∧
    PositivePoint 5 47 ∧
    PositivePoint 53 47 ∧
    PositivePoint 58 47 ∧
    PositivePoint 5 81 ∧
    PositivePoint 53 81 ∧
    PositivePoint 58 81 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨((166464 : ℚ) / 529), ((-345472912 : ℚ) / 12167), by norm_num, by norm_num⟩
  · exact ⟨((57340645657643235559995100800 : ℚ) / 149635692942201680920489), ((14179969367421403899109225123264347092888336 : ℚ) / 57883235475243412095335003211765013), by norm_num, by norm_num⟩
  · exact ⟨((932640 : ℚ) / 121), ((-2323692512 : ℚ) / 1331), by norm_num, by norm_num⟩
  · exact ⟨((14871617565 : ℚ) / 4813636), ((2050133240597005 : ℚ) / 10561117384), by norm_num, by norm_num⟩
  · exact ⟨((14943301824 : ℚ) / 863041), ((3163469335882220 : ℚ) / 801765089), by norm_num, by norm_num⟩
  · exact ⟨((15038872 : ℚ) / 35721), ((-3954942722312 : ℚ) / 6751269), by norm_num, by norm_num⟩
  · exact ⟨(3240 : ℚ), (-257580 : ℚ), by norm_num, by norm_num⟩
  · exact ⟨((8161714674765 : ℚ) / 31651876), ((-24508421815308852933 : ℚ) / 178073454376), by norm_num, by norm_num⟩
  · exact ⟨((62507376 : ℚ) / 25), ((497197286424 : ℚ) / 125), by norm_num, by norm_num⟩
  · exact ⟨((9239568 : ℚ) / 49), ((-28849867544 : ℚ) / 343), by norm_num, by norm_num⟩
  · exact ⟨((24413572596523927800 : ℚ) / 41769500734526161), ((-3772078979082789896298952873784 : ℚ) / 8536678511548931271922841), by norm_num, by norm_num⟩
  · exact ⟨((17496295330560 : ℚ) / 7384480489), ((449671893304551821408 : ℚ) / 634570561861237), by norm_num, by norm_num⟩
  · exact ⟨((13347972508588300979522773708425 : ℚ) / 4037618578874666578042206784), ((130268817849501223458464062671573008157124384325 : ℚ) / 256559402306592033275884843434474602173952), by norm_num, by norm_num⟩
  · exact ⟨((60489 : ℚ) / 16), ((-69524045 : ℚ) / 64), by norm_num, by norm_num⟩
  · exact ⟨((233461228966509648 : ℚ) / 14335666345009), ((194920237596417076396832704 : ℚ) / 54278373691791291223), by norm_num, by norm_num⟩
  · exact ⟨((51568435648 : ℚ) / 40284409), ((-82442081033805716 : ℚ) / 255685143923), by norm_num, by norm_num⟩
  · exact ⟨((303809022248324315271833507852702822666518411228096 : ℚ) / 299058609039904081998829549674199670167887723225), ((-189290492669285769180921206567864860443098837045778155950618351876413741935444 : ℚ) / 163543942724098655801634684430846522945331278405483478689734226883995875), by norm_num, by norm_num⟩
  · exact ⟨((7756301646509824 : ℚ) / 49352844025), ((807522096547168416430768 : ℚ) / 10963981064373875), by norm_num, by norm_num⟩

theorem shape18_nontorsion_0 (hNL : NagellLutz (676725) (483358150)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((166464 : ℚ) / 529) + 3 * (5 : ℚ) ^ 2) ((-345472912 : ℚ) / 12167) h :
      (W (676725) (483358150)).toAffine.Point) :=
  nontorsion_direct hNL (m := 34) (n := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((206139 : ℚ) / 529)) (by norm_num) (206139)
      529 (by norm_num) (by norm_num))

theorem shape18_nontorsion_1 (hNL : NagellLutz (-135110091) (600195271558)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((57340645657643235559995100800 : ℚ) / 149635692942201680920489) + 3 * (53 : ℚ) ^ 2) ((14179969367421403899109225123264347092888336 : ℚ) / 57883235475243412095335003211765013) h :
      (W (-135110091) (600195271558)).toAffine.Point) :=
  nontorsion_direct hNL (m := 34) (n := 53) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((58601625642067169125112061603 : ℚ) / 149635692942201680920489)) (by norm_num) (58601625642067169125112061603)
      149635692942201680920489 (by norm_num) (by norm_num))

theorem shape18_nontorsion_2 (hNL : NagellLutz (-212214576) (1185741751168)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((932640 : ℚ) / 121) + 3 * (58 : ℚ) ^ 2) ((-2323692512 : ℚ) / 1331) h :
      (W (-212214576) (1185741751168)).toAffine.Point) :=
  nontorsion_direct hNL (m := 34) (n := 58) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((2153772 : ℚ) / 121)) (by norm_num) (2153772)
      121 (by norm_num) (by norm_num))

theorem shape18_nontorsion_3 (hNL : NagellLutz (1308525) (1853311150)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((14871617565 : ℚ) / 4813636) + 3 * (5 : ℚ) ^ 2) ((2050133240597005 : ℚ) / 10561117384) h :
      (W (1308525) (1853311150)).toAffine.Point) :=
  nontorsion_direct hNL (m := 47) (n := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((15232640265 : ℚ) / 4813636)) (by norm_num) (15232640265)
      4813636 (by norm_num) (by norm_num))

theorem shape18_nontorsion_4 (hNL : NagellLutz (-64121043) (161222661742)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((14943301824 : ℚ) / 863041) + 3 * (53 : ℚ) ^ 2) ((3163469335882220 : ℚ) / 801765089) h :
      (W (-64121043) (161222661742)).toAffine.Point) :=
  nontorsion_direct hNL (m := 47) (n := 53) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((22216148331 : ℚ) / 863041)) (by norm_num) (22216148331)
      863041 (by norm_num) (by norm_num))

theorem shape18_nontorsion_5 (hNL : NagellLutz (-127199568) (518487291712)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((15038872 : ℚ) / 35721) + 3 * (58 : ℚ) ^ 2) ((-3954942722312 : ℚ) / 6751269) h :
      (W (-127199568) (518487291712)).toAffine.Point) :=
  nontorsion_direct hNL (m := 47) (n := 58) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((375535204 : ℚ) / 35721)) (by norm_num) (375535204)
      35721 (by norm_num) (by norm_num))

theorem shape18_nontorsion_6 (hNL : NagellLutz (3919725) (16924287150)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some ((3240 : ℚ) + 3 * (5 : ℚ) ^ 2) (-257580 : ℚ) h :
      (W (3919725) (16924287150)).toAffine.Point) :=
  nontorsion hNL (m := 81) (n := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((-4221645 : ℚ) / 2809)) (by norm_num) (-4221645)
      2809 (by norm_num) (by norm_num))

theorem shape18_nontorsion_7 (hNL : NagellLutz (229273389) (-595832770962)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((8161714674765 : ℚ) / 31651876) + 3 * (53 : ℚ) ^ 2) ((-24508421815308852933 : ℚ) / 178073454376) h :
      (W (229273389) (-595832770962)).toAffine.Point) :=
  nontorsion_direct hNL (m := 81) (n := 53) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((8428445033817 : ℚ) / 31651876)) (by norm_num) (8428445033817)
      31651876 (by norm_num) (by norm_num))

theorem shape18_nontorsion_8 (hNL : NagellLutz (224163504) (-973166069952)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((62507376 : ℚ) / 25) + 3 * (58 : ℚ) ^ 2) ((497197286424 : ℚ) / 125) h :
      (W (224163504) (-973166069952)).toAffine.Point) :=
  nontorsion_direct hNL (m := 81) (n := 58) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((62759676 : ℚ) / 25)) (by norm_num) (62759676)
      25 (by norm_num) (by norm_num))

theorem shape18_nontorsion_9 (hNL : NagellLutz (-35387472) (81025593664)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((9239568 : ℚ) / 49) + 3 * (34 : ℚ) ^ 2) ((-28849867544 : ℚ) / 343) h :
      (W (-35387472) (81025593664)).toAffine.Point) :=
  nontorsion_direct hNL (m := 5) (n := 34) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((9409500 : ℚ) / 49)) (by norm_num) (9409500)
      49 (by norm_num) (by norm_num))

theorem shape18_nontorsion_10 (hNL : NagellLutz (41851824) (-40909508288)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((24413572596523927800 : ℚ) / 41769500734526161) + 3 * (34 : ℚ) ^ 2) ((-3772078979082789896298952873784 : ℚ) / 8536678511548931271922841) h :
      (W (41851824) (-40909508288)).toAffine.Point) :=
  nontorsion_direct hNL (m := 53) (n := 34) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((169270201143860654148 : ℚ) / 41769500734526161)) (by norm_num) (169270201143860654148)
      41769500734526161 (by norm_num) (by norm_num))

theorem shape18_nontorsion_11 (hNL : NagellLutz (57249744) (-30941921408)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((17496295330560 : ℚ) / 7384480489) + 3 * (34 : ℚ) ^ 2) ((449671893304551821408 : ℚ) / 634570561861237) h :
      (W (57249744) (-30941921408)).toAffine.Point) :=
  nontorsion_direct hNL (m := 58) (n := 34) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((43105673666412 : ℚ) / 7384480489)) (by norm_num) (43105673666412)
      7384480489 (by norm_num) (by norm_num))

theorem shape18_nontorsion_12 (hNL : NagellLutz (-130425987) (573316291966)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((13347972508588300979522773708425 : ℚ) / 4037618578874666578042206784) + 3 * (47 : ℚ) ^ 2) ((130268817849501223458464062671573008157124384325 : ℚ) / 256559402306592033275884843434474602173952) h :
      (W (-130425987) (573316291966)).toAffine.Point) :=
  nontorsion_direct hNL (m := 5) (n := 47) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((40105270830790716392208478065993 : ℚ) / 4037618578874666578042206784)) (by norm_num) (40105270830790716392208478065993)
      4037618578874666578042206784 (by norm_num) (by norm_num))

theorem shape18_nontorsion_13 (hNL : NagellLutz (17170557) (-125946934658)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((60489 : ℚ) / 16) + 3 * (47 : ℚ) ^ 2) ((-69524045 : ℚ) / 64) h :
      (W (17170557) (-125946934658)).toAffine.Point) :=
  nontorsion_direct hNL (m := 53) (n := 47) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((166521 : ℚ) / 16)) (by norm_num) (166521)
      16 (by norm_num) (by norm_num))

theorem shape18_nontorsion_14 (hNL : NagellLutz (46594437) (-199849913258)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((233461228966509648 : ℚ) / 14335666345009) + 3 * (47 : ℚ) ^ 2) ((194920237596417076396832704 : ℚ) / 54278373691791291223) h :
      (W (46594437) (-199849913258)).toAffine.Point) :=
  nontorsion_direct hNL (m := 58) (n := 47) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((328463689834884291 : ℚ) / 14335666345009)) (by norm_num) (328463689834884291)
      14335666345009 (by norm_num) (by norm_num))

theorem shape18_nontorsion_15 (hNL : NagellLutz (-1158324867) (15173776482174)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((51568435648 : ℚ) / 40284409) + 3 * (81 : ℚ) ^ 2) ((-82442081033805716 : ℚ) / 255685143923) h :
      (W (-1158324867) (15173776482174)).toAffine.Point) :=
  nontorsion_direct hNL (m := 5) (n := 81) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((844486457995 : ℚ) / 40284409)) (by norm_num) (844486457995)
      40284409 (by norm_num) (by norm_num))

theorem shape18_nontorsion_16 (hNL : NagellLutz (-719945091) (7373392874622)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((303809022248324315271833507852702822666518411228096 : ℚ) / 299058609039904081998829549674199670167887723225) + 3 * (81 : ℚ) ^ 2) ((-189290492669285769180921206567864860443098837045778155950618351876413741935444 : ℚ) / 163543942724098655801634684430846522945331278405483478689734226883995875) h :
      (W (-719945091) (7373392874622)).toAffine.Point) :=
  nontorsion_direct hNL (m := 53) (n := 81) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((6190179623980756361254795534089974930581052467465771 : ℚ) / 299058609039904081998829549674199670167887723225)) (by norm_num) (6190179623980756361254795534089974930581052467465771)
      299058609039904081998829549674199670167887723225 (by norm_num) (by norm_num))

theorem shape18_nontorsion_17 (hNL : NagellLutz (-632552571) (6012895254102)) :
    ∃ h, ¬ IsOfFinAddOrder (Point.some (((7756301646509824 : ℚ) / 49352844025) + 3 * (81 : ℚ) ^ 2) ((807522096547168416430768 : ℚ) / 10963981064373875) h :
      (W (-632552571) (6012895254102)).toAffine.Point) :=
  nontorsion_direct hNL (m := 58) (n := 81) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (not_int_of_eq (c := ((8727713675453899 : ℚ) / 49352844025)) (by norm_num) (8727713675453899)
      49352844025 (by norm_num) (by norm_num))

#print axioms kacperA_faces
#print axioms kacperB_faces
#print axioms kacperA_nontorsion_0
#print axioms kacperB_nontorsion_0
#print axioms kacperA_split_support
#print axioms kacperB_split_support
#print axioms shape18_points
#print axioms shape18_nontorsion_0
#print axioms shape18_no_split

end OMA.SemiMagicCubes.NineQuotientControl

/- ## Status (2026-11-30)

Generated by `nine_quotient_control_gen.py`.  Checked with pinned Lean 4.33.1 (formal-conjectures
9097e2f9) in import order `ResearchClaims RectangleQuotient NineQuotientControl`: exit 0, no
warnings; every axiom report lists only `propext`, `Classical.choice` and `Quot.sound`; no
`sorry`, `native_decide` or new axioms.  `NagellLutz A B` is a hypothesis of the non-torsion
theorems, not an axiom.  Ranks, and the rank-zero reciprocal curves of the supplied tables, are
PARI computations (`nine_quotient_control.log`), not checked here.
-/
