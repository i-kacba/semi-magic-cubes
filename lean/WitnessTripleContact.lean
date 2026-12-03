import Mathlib

/-!
# Designed families: the ellipse family of Euler's plane

Statements behind `witness_search_triple_contact*.py` (see `witness_search.md` §9).  Build from the publication repository with `lake build +WitnessTripleContact`.

Proved here.

1. `chord_third_point`: the chord construction on `Y³ − X³ = D` (the group law used by the
   searches) gives a point of the curve.
2. `ellipse_rect`, `ellipse_sums`: Euler's rectangle at `(p, q)` with `m = p² + 3q²` satisfies
   `a + b = m (c + d)` and `c + d = 6q`; on the ellipse `p² + 3q² = m` it is linear.
3. `ellipse_family_eight_cube`: with new row `M0 − M1` and new column `M0' − M1'` (chords), every
   `(p, q)` with `q ≠ 0`, `m³ ≠ 1` gives an eight-cube grid: a two-parameter eight-cube family.
4. The fiber `μ = 3/4`: explicit quadratic cells (`fiber_eight_cube`), ninth value a sextic
   (`fiber_ninth`), a positive point (`fiber_positive_at_one`), and the bounded exclusion
   `fiber_no_cube_box`: the ninth value is not a rational cube for any rational `t` with
   numerator and denominator at most 40 (1959 points; completeness by kernel reflection).
5. `degenerate_point_9_16`: a fiber (`μ = 9/16`) with a rational point of its cover, a full
   additive cube grid with repeated cells; such points rule out congruence obstructions.
6. The `μ = 3/4` fiber's involution `sigmaF` (`sigmaF_involutive`, `fF_sigma`), the map to the
   plane cubic `Z³ = 1369 P₁(w)` (`fF_quotient`, `fiber_to_quotient`), the lifting condition
   `lift_square` and a rational point of the cubic (`quotient_point`).  The involution is the
   transposition of the grid (`fiber_transpose`): `t` and `σ t` give the same square, so the
   quotient cubic parametrizes squares up to transposition.
7. The global form (`tau_rect`, `tau_transpose_grid`): the birational involution
   `τ(p, q) = (m² + λ(m² − p), λq)`, `λ = (1 − m³)/(1 + m³ − 2pm)`, of Euler's plane preserves every
   ellipse `p² + 3q² = m`, fixes `a, b`, swaps `c ↔ d` up to the scale `λ`, swaps the new row and the
   new column, and multiplies the ninth value by `λ³`.  So every fiber has the involution of 6.

Not proved here (exact statements; computer algebra or open): the genus of the fiber covers (4,
by Riemann–Hurwitz on six simple branch points), the discriminant statement that no rational
`μ ∉ {0, 1}` makes two branch points meet, and `FiberOpenGoal` (no rational point at all on the
`μ = 3/4` fiber).
-/

namespace OMA.WitnessTripleContact

/- ## 1. The chord construction -/

section Chord

variable {K : Type*} [Field K]

def lam (x1 y1 x2 y2 : K) : K :=
  3 * (y1 ^ 2 * (y2 - y1) - x1 ^ 2 * (x2 - x1)) / ((y2 - y1) ^ 3 - (x2 - x1) ^ 3)

/-- Third intersection of the line through `(x1, y1)` and `(x2, y2)` with `Y³ − X³ = D`. -/
def chordX (x1 y1 x2 y2 : K) : K := x1 + lam x1 y1 x2 y2 * (x2 - x1)
def chordY (x1 y1 x2 y2 : K) : K := y1 + lam x1 y1 x2 y2 * (y2 - y1)

theorem chord_third_point {x1 y1 x2 y2 D : K} (h1 : y1 ^ 3 - x1 ^ 3 = D)
    (h2 : y2 ^ 3 - x2 ^ 3 = D) (hΔ : (y2 - y1) ^ 3 - (x2 - x1) ^ 3 ≠ 0) :
    chordY x1 y1 x2 y2 ^ 3 - chordX x1 y1 x2 y2 ^ 3 = D := by
  -- For every `l`: `Y³ − X³ = E₁ + l²(E₂ − E₁) + l(1 − l)(3T − lΔ)`, and `lam` makes `lΔ = 3T`.
  have hlam : lam x1 y1 x2 y2 * ((y2 - y1) ^ 3 - (x2 - x1) ^ 3) =
      3 * (y1 ^ 2 * (y2 - y1) - x1 ^ 2 * (x2 - x1)) := by
    rw [lam, div_mul_cancel₀ _ hΔ]
  simp only [chordX, chordY]
  linear_combination (1 - lam x1 y1 x2 y2 ^ 2) * h1 + lam x1 y1 x2 y2 ^ 2 * h2 -
    lam x1 y1 x2 y2 * (1 - lam x1 y1 x2 y2) * hlam

end Chord

/- ## 2. Euler's rectangle and the ellipse family -/

section Ellipse

def mE (p q : ℚ) : ℚ := p ^ 2 + 3 * q ^ 2
def aE (p q : ℚ) : ℚ := 1 - (p - 3 * q) * mE p q
def bE (p q : ℚ) : ℚ := -1 + (p + 3 * q) * mE p q
def cE (p q : ℚ) : ℚ := (p + 3 * q) - mE p q ^ 2
def dE (p q : ℚ) : ℚ := -(p - 3 * q) + mE p q ^ 2

theorem ellipse_rect (p q : ℚ) : aE p q ^ 3 + bE p q ^ 3 = cE p q ^ 3 + dE p q ^ 3 := by
  simp only [aE, bE, cE, dE, mE]
  ring

/-- On the ellipse `p² + 3q² = m` the rectangle is linear in `(p, q)` and `a + b = m (c + d)`. -/
theorem ellipse_sums (p q : ℚ) :
    aE p q + bE p q = mE p q * (cE p q + dE p q) ∧ cE p q + dE p q = 6 * q := by
  constructor <;> simp only [aE, bE, cE, dE] <;> ring

/-- New row `M0 − M1` on `Y³ − X³ = c³ − a³` and new column `M0' − M1'` on `Y³ − X³ = d³ − a³`. -/
def uE (p q : ℚ) : ℚ := -chordY (aE p q) (cE p q) (-bE p q) (-dE p q)
def u2E (p q : ℚ) : ℚ := -chordX (aE p q) (cE p q) (-bE p q) (-dE p q)
def sE (p q : ℚ) : ℚ := -chordY (aE p q) (dE p q) (-bE p q) (-cE p q)
def s2E (p q : ℚ) : ℚ := -chordX (aE p q) (dE p q) (-bE p q) (-cE p q)

lemma chord_denominator (p q : ℚ) :
    (-dE p q - cE p q) ^ 3 - (-bE p q - aE p q) ^ 3 = 216 * q ^ 3 * (mE p q ^ 3 - 1) ∧
      (-cE p q - dE p q) ^ 3 - (-bE p q - aE p q) ^ 3 = 216 * q ^ 3 * (mE p q ^ 3 - 1) := by
  constructor <;> simp only [aE, bE, cE, dE] <;> ring

/-- **The ellipse family is an eight-cube family.** -/
theorem ellipse_family_eight_cube {p q : ℚ} (hq : q ≠ 0) (hm : mE p q ^ 3 ≠ 1) :
    aE p q ^ 3 + bE p q ^ 3 = cE p q ^ 3 + dE p q ^ 3 ∧
      u2E p q ^ 3 - uE p q ^ 3 = cE p q ^ 3 - aE p q ^ 3 ∧
      s2E p q ^ 3 - sE p q ^ 3 = dE p q ^ 3 - aE p q ^ 3 := by
  have hrect := ellipse_rect p q
  have hne : (216 : ℚ) * q ^ 3 * (mE p q ^ 3 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hq)) (sub_ne_zero.mpr hm)
  obtain ⟨hd1, hd2⟩ := chord_denominator p q
  refine ⟨hrect, ?_, ?_⟩
  · have hc := chord_third_point (x1 := aE p q) (y1 := cE p q) (x2 := -bE p q) (y2 := -dE p q)
      (D := cE p q ^ 3 - aE p q ^ 3) rfl (by linear_combination hrect) (by rw [hd1]; exact hne)
    simp only [uE, u2E]
    linear_combination hc
  · have hc := chord_third_point (x1 := aE p q) (y1 := dE p q) (x2 := -bE p q) (y2 := -cE p q)
      (D := dE p q ^ 3 - aE p q ^ 3) rfl (by linear_combination hrect) (by rw [hd2]; exact hne)
    simp only [sE, s2E]
    linear_combination hc

end Ellipse

/- ## 3. The fiber `μ = 3/4` -/

section Fiber

/-- The ellipse `p² + 3q² = 3/4` parametrized by `t` (cells of `witness_search_triple_contact.py`,
bundle C, new row `M0 − M1`, new column `M0' − M1'`). -/
def aF (t : ℚ) : ℚ := -37 / 4 + 59 / 2 * t - 37 / 4 * t ^ 2
def bF (t : ℚ) : ℚ := 197 / 32 + 509 / 16 * t + 629 / 32 * t ^ 2
def cF (t : ℚ) : ℚ := -555 / 64 + 1197 / 32 * t + 1221 / 64 * t ^ 2
def dF (t : ℚ) : ℚ := 291 / 64 + 1419 / 32 * t - 333 / 64 * t ^ 2
def uF (t : ℚ) : ℚ := -333 / 64 - 357 / 32 * t + 5955 / 64 * t ^ 2
def u2F (t : ℚ) : ℚ := -37 / 32 - 157 / 16 * t + 2987 / 32 * t ^ 2
def sF (t : ℚ) : ℚ := 118809 / 2368 + 573 / 32 * t - 555 / 64 * t ^ 2
def s2F (t : ℚ) : ℚ := 59543 / 1184 + 275 / 16 * t - 37 / 32 * t ^ 2
/-- `1659797504 ·` the ninth value. -/
def fF (t : ℚ) : ℚ :=
  210712070571029 + 210375916609998 * t + 24747729560715 * t ^ 2 - 84321881134652 * t ^ 3 -
    117675907324197 * t ^ 4 - 486811393011186 * t ^ 5 + 1337320749354533 * t ^ 6
def fFh (m n : ℤ) : ℤ :=
  210712070571029 * n ^ 6 + 210375916609998 * m * n ^ 5 + 24747729560715 * m ^ 2 * n ^ 4 -
    84321881134652 * m ^ 3 * n ^ 3 - 117675907324197 * m ^ 4 * n ^ 2 -
    486811393011186 * m ^ 5 * n + 1337320749354533 * m ^ 6

theorem fiber_eight_cube (t : ℚ) :
    aF t ^ 3 + bF t ^ 3 = cF t ^ 3 + dF t ^ 3 ∧ u2F t ^ 3 - uF t ^ 3 = cF t ^ 3 - aF t ^ 3 ∧
      s2F t ^ 3 - sF t ^ 3 = dF t ^ 3 - aF t ^ 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [aF, bF, cF, dF, uF, u2F, sF, s2F] <;> ring

theorem fiber_ninth (t : ℚ) : uF t ^ 3 + sF t ^ 3 - aF t ^ 3 = fF t / 1659797504 := by
  simp only [uF, sF, aF, fF]
  ring

theorem fiber_on_ellipse : aF 1 + bF 1 = 3 / 4 * (cF 1 + dF 1) := by
  norm_num [aF, bF, cF, dF]

/-- At `t = 1` all eight roots and the ninth value are positive. -/
theorem fiber_positive_at_one :
    0 < aF 1 ∧ 0 < bF 1 ∧ 0 < cF 1 ∧ 0 < dF 1 ∧ 0 < uF 1 ∧ 0 < u2F 1 ∧ 0 < sF 1 ∧
      0 < s2F 1 ∧ 0 < fF 1 := by
  norm_num [aF, bF, cF, dF, uF, u2F, sF, s2F, fF]

theorem fFh_hom (m : ℤ) {n : ℕ} (hn : n ≠ 0) : fF ((m : ℚ) / n) * (n : ℚ) ^ 6 = (fFh m n : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simp only [fF, fFh]
  push_cast
  field_simp
  try ring

/- Kernel-checked certificates (proof by reflection, `decide +kernel`). -/

def primesL : List ℕ :=
  [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199]

def nonCubeRes (p r : ℕ) : Bool := (List.range p).all fun x => x * x * x % p != r

def certified (v : ℤ) : Bool :=
  primesL.any fun p => (v % (p : ℤ)).toNat != 0 && nonCubeRes p (v % (p : ℤ)).toNat

/-- `K = 1659797504²`; the ninth value at `m/n` is a cube iff `K · fFh m n` is. -/
def checkBoxF (H : ℕ) : Bool :=
  (List.range (2 * H + 1)).all fun i => (List.range H).all fun j =>
    (Int.gcd ((i : ℤ) - H) ((j : ℤ) + 1) != 1) ||
      certified (1659797504 ^ 2 * fFh ((i : ℤ) - H) ((j : ℤ) + 1))

theorem checkBoxF_40 : checkBoxF 40 = true := by decide +kernel

/-- An integer that is a rational cube is an integer cube. -/
theorem int_cube_of_rat_cube {M : ℤ} {r : ℚ} (h : (M : ℚ) = r ^ 3) : ∃ k : ℤ, M = k ^ 3 := by
  have hden : r.den ^ 3 = 1 := by rw [← Rat.den_pow, ← h, Rat.den_intCast]
  have h1 : r.den = 1 := by
    rcases Nat.pow_eq_one.mp hden with h1 | h1
    · exact h1
    · omega
  refine ⟨r.num, ?_⟩
  have hr : (r.num : ℚ) = r := Rat.coe_int_num_of_den_eq_one h1
  have hM : (M : ℚ) = (r.num : ℚ) ^ 3 := by rw [hr]; exact h
  exact_mod_cast hM

theorem not_rat_cube_of_zmod {p : ℕ} {M : ℤ} (hnc : ∀ x : ZMod p, x ^ 3 ≠ (M : ZMod p)) :
    ¬ ∃ r : ℚ, (M : ℚ) = r ^ 3 := by
  rintro ⟨r, hr⟩
  obtain ⟨k, rfl⟩ := int_cube_of_rat_cube hr
  exact hnc k (by push_cast; ring)

theorem certified_spec {v : ℤ} (h : certified v = true) : ¬ ∃ r : ℚ, (v : ℚ) = r ^ 3 := by
  obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hpv
  obtain ⟨-, hres⟩ := hpv
  have hp0 : 0 < p := by
    simp only [primesL, List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  have : NeZero p := ⟨hp0.ne'⟩
  have hvp : 0 ≤ v % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp0.ne')
  have hvlt : v % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp0)
  apply not_rat_cube_of_zmod (p := p)
  intro x hx
  have hval := List.all_eq_true.mp hres x.val (List.mem_range.mpr (ZMod.val_lt x))
  simp only [bne_iff_ne, ne_eq] at hval
  apply hval
  have key : ((x.val * x.val * x.val : ℕ) : ZMod p) = (((v % (p : ℤ)).toNat : ℕ) : ZMod p) := by
    have e : ((((v % (p : ℤ)).toNat : ℕ) : ℤ) : ZMod p) = ((v % (p : ℤ) : ℤ) : ZMod p) := by
      rw [Int.toNat_of_nonneg hvp]
    rw [Int.cast_natCast] at e
    rw [e, ZMod.intCast_mod, ← hx]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [ZMod.natCast_eq_natCast_iff'] at key
  rw [key, Nat.mod_eq_of_lt (by omega)]

lemma gcd_num_den (t : ℚ) : Int.gcd t.num t.den = 1 := by
  simpa [Int.gcd, Int.natAbs_natCast] using t.reduced

/-- **Bounded exclusion on the `μ = 3/4` fiber.** For every rational `t` whose numerator and
denominator are at most 40 in absolute value, the ninth value is not a rational cube. -/
theorem fiber_no_cube_box (t : ℚ) (hnum : t.num.natAbs ≤ 40) (hden : t.den ≤ 40) :
    ¬ ∃ Z : ℚ, uF t ^ 3 + sF t ^ 3 - aF t ^ 3 = Z ^ 3 := by
  rintro ⟨Z, hZ⟩
  rw [fiber_ninth] at hZ
  have hn := t.den_pos
  have hrow := List.all_eq_true.mp checkBoxF_40 (t.num + 40).toNat
    (List.mem_range.mpr (by omega))
  have hcell := List.all_eq_true.mp hrow (t.den - 1) (List.mem_range.mpr (by omega))
  have e1 : (((t.num + 40).toNat : ℕ) : ℤ) - (40 : ℕ) = t.num := by omega
  have e2 : (((t.den - 1 : ℕ) : ℕ) : ℤ) + 1 = (t.den : ℤ) := by omega
  simp only [e1, e2, Bool.or_eq_true, bne_iff_ne, ne_eq] at hcell
  rcases hcell with hg | hc
  · exact hg (gcd_num_den t)
  · apply certified_spec hc
    have hhom := fFh_hom t.num t.den_nz
    rw [Rat.num_div_den] at hhom
    refine ⟨1659797504 * Z * (t.den : ℚ) ^ 2, ?_⟩
    push_cast
    rw [← hhom]
    have : fF t = 1659797504 * Z ^ 3 := by
      rw [← hZ]
      ring
    rw [this]
    ring

/-- **Exact open goal** (not proved): the `μ = 3/4` fiber has no rational point at all. -/
def FiberOpenGoal : Prop := ∀ t : ℚ, ¬ ∃ Z : ℚ, uF t ^ 3 + sF t ^ 3 - aF t ^ 3 = Z ^ 3

end Fiber

/- ## 4. A rational point of a fiber cover (`μ = 9/16`, `t = 27/37`) -/

/-- The grid `[[−40/37, 273/37, 273/37], [303/37, 364/37, 364/37], [651561/124579, 1018228/124579,
1018228/124579]]` satisfies all rectangle identities of an additive cube grid, and its last two
columns coincide: a rational point of the cover that is not a witness. -/
theorem degenerate_point_9_16 :
    let g : Fin 3 → Fin 3 → ℚ := ![![-40 / 37, 273 / 37, 273 / 37], ![303 / 37, 364 / 37, 364 / 37],
      ![651561 / 124579, 1018228 / 124579, 1018228 / 124579]]
    (∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3) ∧ g 0 1 = g 0 2 := by
  intro g
  refine ⟨fun i j => ?_, by simp [g]⟩
  fin_cases i <;> fin_cases j <;> simp [g] <;> norm_num

/- ## 6. The involution and the elliptic quotient of the `μ = 3/4` fiber

`fF` has Galois group `2 ≀ S₃` (PARI, observation): its roots are paired by the rational involution
`sigmaF`.  The fiber curve `y³ = fF t` (genus 4) therefore maps to the plane cubic
`Z³ = 1369·P₁(w)` through `w = t + σ(t)`; a rational point of the fiber gives a rational point of
the cubic whose `w` satisfies the square condition `lift_square`.  The cubic has the rational
point `(−2/25, −895104/25)`, and its Jacobian `y² = x³ + 30875270770694991653714997` has rank 6
(PARI `ellrank` bounds 6, 6; observation, not proved here). -/

section Quotient

/-- The fiber's ninth value is `fF t / 1184³`, so a witness on it is a rational point of
`y³ = fF t`. -/
theorem ninth_scale : (1659797504 : ℚ) = 1184 ^ 3 := by norm_num

def sigmaF (t : ℚ) : ℚ := (37 * t + 141) / (259 * t - 37)

lemma sigmaF_den {t : ℚ} (ht : 259 * t - 37 ≠ 0) : 259 * sigmaF t - 37 = 37888 / (259 * t - 37) := by
  simp only [sigmaF]
  field_simp
  ring

/-- Composition rule for the Möbius map, with an atom denominator. -/
lemma mobius_comp (n d : ℚ) (hd : d ≠ 0) (h2 : 259 * n - 37 * d ≠ 0) :
    (37 * (n / d) + 141) / (259 * (n / d) - 37) = (37 * n + 141 * d) / (259 * n - 37 * d) := by
  have h3 : 259 * (n / d) - 37 ≠ 0 := by
    rw [show 259 * (n / d) - 37 = (259 * n - 37 * d) / d by field_simp]
    exact div_ne_zero h2 hd
  rw [div_eq_div_iff h3 h2]
  have e : n / d * d = n := div_mul_cancel₀ n hd
  linear_combination (-37888) * e

theorem sigmaF_involutive {t : ℚ} (ht : 259 * t - 37 ≠ 0) : sigmaF (sigmaF t) = t := by
  have h2 : 259 * (37 * t + 141) - 37 * (259 * t - 37) ≠ 0 := by
    rw [show 259 * (37 * t + 141) - 37 * (259 * t - 37) = (37888 : ℚ) by ring]
    norm_num
  simp only [sigmaF]
  rw [mobius_comp _ _ ht h2, show 37 * (37 * t + 141) + 141 * (259 * t - 37) = 37888 * t by ring,
    show 259 * (37 * t + 141) - 37 * (259 * t - 37) = 37888 by ring]
  field_simp

/-- Homogenization of `fF` with an atom denominator. -/
def fFq (n d : ℚ) : ℚ :=
  210712070571029 * d ^ 6 + 210375916609998 * n * d ^ 5 + 24747729560715 * n ^ 2 * d ^ 4 -
    84321881134652 * n ^ 3 * d ^ 3 - 117675907324197 * n ^ 4 * d ^ 2 -
    486811393011186 * n ^ 5 * d + 1337320749354533 * n ^ 6

lemma fF_div (n d : ℚ) (hd : d ≠ 0) : fF (n / d) * d ^ 6 = fFq n d := by
  simp only [fF, fFq]
  field_simp

/-- `sigmaF` preserves the sextic up to the cube `37888³`. -/
theorem fF_sigma {t : ℚ} (ht : 259 * t - 37 ≠ 0) :
    fF (sigmaF t) * (259 * t - 37) ^ 6 = 37888 ^ 3 * fF t := by
  rw [sigmaF, fF_div _ _ ht]
  simp only [fFq, fF]
  ring

def wF (t : ℚ) : ℚ := (7 * t ^ 2 + 141 / 37) / (7 * t - 1)

theorem wF_eq {t : ℚ} (ht : 7 * t - 1 ≠ 0) : wF t = t + sigmaF t := by
  have h37 : 259 * t - 37 ≠ 0 := by
    intro h; apply ht; linarith
  have e1 : wF t = (259 * t ^ 2 + 141) / (259 * t - 37) := by
    rw [wF, div_eq_div_iff ht h37]
    ring
  have e2 : t + sigmaF t = (259 * t ^ 2 + 141) / (259 * t - 37) := by
    rw [sigmaF, eq_div_iff h37, add_mul, div_mul_cancel₀ _ h37]
    ring
  rw [e1, e2]

/-- `37² P₁(w) = 343 · G(w)` with `P₁` the primitive cubic of the quotient. -/
def P1F (w : ℚ) : ℚ := 976859568557 * w ^ 3 - 355596342594 * w ^ 2 - 1732168616484 * w - 169324700120

def P1q (a b : ℚ) : ℚ :=
  976859568557 * a ^ 3 - 355596342594 * a ^ 2 * b - 1732168616484 * a * b ^ 2 - 169324700120 * b ^ 3

lemma P1F_div (a b : ℚ) (hb : b ≠ 0) : P1F (a / b) * b ^ 3 = P1q a b := by
  simp only [P1F, P1q]
  field_simp

theorem fF_quotient {t : ℚ} (ht : 7 * t - 1 ≠ 0) :
    343 * fF t = (7 * t - 1) ^ 3 * (1369 * P1F (wF t)) := by
  have h := P1F_div (7 * t ^ 2 + 141 / 37) (7 * t - 1) ht
  rw [wF, show (7 * t - 1) ^ 3 * (1369 * P1F ((7 * t ^ 2 + 141 / 37) / (7 * t - 1))) =
      1369 * (P1F ((7 * t ^ 2 + 141 / 37) / (7 * t - 1)) * (7 * t - 1) ^ 3) by ring, h]
  simp only [fF, P1q]
  ring

/-- Every rational point of the fiber curve maps to a rational point of `Z³ = 1369 P₁(w)`. -/
theorem fiber_to_quotient {t y : ℚ} (ht : 7 * t - 1 ≠ 0) (hy : y ^ 3 = fF t) :
    (7 * y / (7 * t - 1)) ^ 3 = 1369 * P1F (wF t) := by
  have hq := fF_quotient ht
  rw [div_pow, div_eq_iff (pow_ne_zero 3 ht)]
  linear_combination 343 * hy + hq

/-- A rational `t` over `w` forces `49 w² − 28 w − 3948/37` to be a rational square. -/
theorem lift_square {t w : ℚ} (ht : 7 * t - 1 ≠ 0) (hw : wF t = w) :
    49 * w ^ 2 - 28 * w - 3948 / 37 = (14 * t - 7 * w) ^ 2 := by
  have h : w * (7 * t - 1) = 7 * t ^ 2 + 141 / 37 := by
    rw [← hw, wF, div_mul_cancel₀ _ ht]
  linear_combination 28 * h

/-- The quotient cubic has a rational point (so it is isomorphic to its rank-6 Jacobian). -/
theorem quotient_point : (-895104 / 25 : ℚ) ^ 3 = 1369 * P1F (-2 / 25) := by
  norm_num [P1F]

/-- Homogenization of a quadratic with an atom denominator. -/
lemma quad_hom (α β γ n d : ℚ) (hd : d ≠ 0) :
    (α + β * (n / d) + γ * (n / d) ^ 2) * d ^ 2 = α * d ^ 2 + β * n * d + γ * n ^ 2 := by
  have e : n / d * d = n := div_mul_cancel₀ n hd
  linear_combination (β * d + γ * (n / d * d + n)) * e

/-- The involution is the transposition of the grid: at `σ t` every cell is `λ(t) = 37888/(259t − 37)²`
times the transposed cell at `t` (`a, b` fixed, `c ↔ d`, new row `u, u2` ↔ new column `s, s2`); with
`fF_sigma` the ninth value transforms the same way.  So `t` and `σ t` give the same square. -/
theorem fiber_transpose {t : ℚ} (ht : 259 * t - 37 ≠ 0) :
    aF (sigmaF t) * (259 * t - 37) ^ 2 = 37888 * aF t ∧
      bF (sigmaF t) * (259 * t - 37) ^ 2 = 37888 * bF t ∧
      cF (sigmaF t) * (259 * t - 37) ^ 2 = 37888 * dF t ∧
      dF (sigmaF t) * (259 * t - 37) ^ 2 = 37888 * cF t ∧
      uF (sigmaF t) * (259 * t - 37) ^ 2 = 37888 * sF t ∧
      sF (sigmaF t) * (259 * t - 37) ^ 2 = 37888 * uF t ∧
      u2F (sigmaF t) * (259 * t - 37) ^ 2 = 37888 * s2F t ∧
      s2F (sigmaF t) * (259 * t - 37) ^ 2 = 37888 * u2F t := by
  have hq := fun α β γ : ℚ => quad_hom α β γ (37 * t + 141) (259 * t - 37) ht
  simp only [aF, bF, cF, dF, uF, u2F, sF, s2F, sigmaF]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hq (-37 / 4) (59 / 2) (-37 / 4)
  · linear_combination hq (197 / 32) (509 / 16) (629 / 32)
  · linear_combination hq (-555 / 64) (1197 / 32) (1221 / 64)
  · linear_combination hq (291 / 64) (1419 / 32) (-333 / 64)
  · linear_combination hq (-333 / 64) (-357 / 32) (5955 / 64)
  · linear_combination hq (118809 / 2368) (573 / 32) (-555 / 64)
  · linear_combination hq (-37 / 32) (-157 / 16) (2987 / 32)
  · linear_combination hq (59543 / 1184) (275 / 16) (-37 / 32)

end Quotient

/- ## 7. The transposition involution of Euler's plane -/

section Transpose

/-- The chord slope is homogeneous of degree 0. -/
lemma lam_smul {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (x1 y1 x2 y2 : K) :
    lam (c * x1) (c * y1) (c * x2) (c * y2) = lam x1 y1 x2 y2 := by
  simp only [lam]
  rw [show 3 * ((c * y1) ^ 2 * (c * y2 - c * y1) - (c * x1) ^ 2 * (c * x2 - c * x1)) =
      c ^ 3 * (3 * (y1 ^ 2 * (y2 - y1) - x1 ^ 2 * (x2 - x1))) by ring,
    show (c * y2 - c * y1) ^ 3 - (c * x2 - c * x1) ^ 3 = c ^ 3 * ((y2 - y1) ^ 3 - (x2 - x1) ^ 3) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 3 hc)]

lemma chordX_smul {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (x1 y1 x2 y2 : K) :
    chordX (c * x1) (c * y1) (c * x2) (c * y2) = c * chordX x1 y1 x2 y2 := by
  simp only [chordX, lam_smul hc]
  ring

lemma chordY_smul {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (x1 y1 x2 y2 : K) :
    chordY (c * x1) (c * y1) (c * x2) (c * y2) = c * chordY x1 y1 x2 y2 := by
  simp only [chordY, lam_smul hc]
  ring

/-- The scale `λ` and the involution `τ(p, q) = (m² + λ(m² − p), λq)` of Euler's plane. -/
def lamT (p q : ℚ) : ℚ := (1 - mE p q ^ 3) / (1 + mE p q ^ 3 - 2 * p * mE p q)
def tauP (p q : ℚ) : ℚ := mE p q ^ 2 + lamT p q * (mE p q ^ 2 - p)
def tauQ (p q : ℚ) : ℚ := lamT p q * q

/-- `τ` preserves every ellipse `p² + 3q² = m` and maps Euler's rectangle to `λ` times its
transpose: `a, b` are fixed and `c ↔ d`. -/
theorem tau_rect {p q : ℚ} (h : 1 + mE p q ^ 3 - 2 * p * mE p q ≠ 0) :
    mE (tauP p q) (tauQ p q) = mE p q ∧ aE (tauP p q) (tauQ p q) = lamT p q * aE p q ∧
      bE (tauP p q) (tauQ p q) = lamT p q * bE p q ∧ cE (tauP p q) (tauQ p q) = lamT p q * dE p q ∧
      dE (tauP p q) (tauQ p q) = lamT p q * cE p q := by
  have h' : 1 + (p ^ 2 + 3 * q ^ 2) ^ 3 - 2 * p * (p ^ 2 + 3 * q ^ 2) ≠ 0 := by simpa only [mE] using h
  have e : lamT p q * (1 + (p ^ 2 + 3 * q ^ 2) ^ 3 - 2 * p * (p ^ 2 + 3 * q ^ 2)) =
      1 - (p ^ 2 + 3 * q ^ 2) ^ 3 := by
    rw [lamT, mE]
    exact div_mul_cancel₀ _ h'
  have hm : mE (tauP p q) (tauQ p q) = mE p q := by
    simp only [tauP, tauQ, mE]
    linear_combination (lamT p q * (p ^ 2 + 3 * q ^ 2) + (p ^ 2 + 3 * q ^ 2)) * e
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · simp only [aE]
    rw [hm]
    simp only [tauP, tauQ, mE]
    linear_combination (-1 : ℚ) * e
  · simp only [bE]
    rw [hm]
    simp only [tauP, tauQ, mE]
    linear_combination e
  · simp only [cE]
    rw [hm]
    simp only [tauP, tauQ, dE, mE]
    ring
  · simp only [dE]
    rw [hm]
    simp only [tauP, tauQ, cE, mE]
    ring

/-- **Transposition symmetry of the ellipse family.**  At `τ(p, q)` the new row and new column of
`ellipse_family_eight_cube` are `λ` times the new column and new row at `(p, q)`, so the whole
grid is `λ` times the transposed grid and the ninth value scales by `λ³`.  Every fiber
`p² + 3q² = μ` therefore carries the involution `τ`, and `(p, q)` and `τ(p, q)` give the same
square up to transposition. -/
theorem tau_transpose_grid {p q : ℚ} (h : 1 + mE p q ^ 3 - 2 * p * mE p q ≠ 0) (hL : lamT p q ≠ 0) :
    uE (tauP p q) (tauQ p q) = lamT p q * sE p q ∧ u2E (tauP p q) (tauQ p q) = lamT p q * s2E p q ∧
      sE (tauP p q) (tauQ p q) = lamT p q * uE p q ∧ s2E (tauP p q) (tauQ p q) = lamT p q * u2E p q ∧
      uE (tauP p q) (tauQ p q) ^ 3 + sE (tauP p q) (tauQ p q) ^ 3 - aE (tauP p q) (tauQ p q) ^ 3 =
        lamT p q ^ 3 * (uE p q ^ 3 + sE p q ^ 3 - aE p q ^ 3) := by
  obtain ⟨-, ha, hb, hc, hd⟩ := tau_rect h
  have hb' : -(lamT p q * bE p q) = lamT p q * -bE p q := by ring
  have hc' : -(lamT p q * cE p q) = lamT p q * -cE p q := by ring
  have hd' : -(lamT p q * dE p q) = lamT p q * -dE p q := by ring
  have hu : uE (tauP p q) (tauQ p q) = lamT p q * sE p q := by
    simp only [uE, sE]
    rw [ha, hb, hc, hd, hb', hc', chordY_smul hL]
    ring
  have hu2 : u2E (tauP p q) (tauQ p q) = lamT p q * s2E p q := by
    simp only [u2E, s2E]
    rw [ha, hb, hc, hd, hb', hc', chordX_smul hL]
    ring
  have hs : sE (tauP p q) (tauQ p q) = lamT p q * uE p q := by
    simp only [sE, uE]
    rw [ha, hb, hc, hd, hb', hd', chordY_smul hL]
    ring
  have hs2 : s2E (tauP p q) (tauQ p q) = lamT p q * u2E p q := by
    simp only [s2E, u2E]
    rw [ha, hb, hc, hd, hb', hd', chordX_smul hL]
    ring
  refine ⟨hu, hu2, hs, hs2, ?_⟩
  rw [hu, hs, ha]
  ring

end Transpose

end OMA.WitnessTripleContact

#print axioms OMA.WitnessTripleContact.chord_third_point
#print axioms OMA.WitnessTripleContact.ellipse_rect
#print axioms OMA.WitnessTripleContact.ellipse_sums
#print axioms OMA.WitnessTripleContact.ellipse_family_eight_cube
#print axioms OMA.WitnessTripleContact.fiber_eight_cube
#print axioms OMA.WitnessTripleContact.fiber_ninth
#print axioms OMA.WitnessTripleContact.fiber_on_ellipse
#print axioms OMA.WitnessTripleContact.fiber_positive_at_one
#print axioms OMA.WitnessTripleContact.checkBoxF_40
#print axioms OMA.WitnessTripleContact.certified_spec
#print axioms OMA.WitnessTripleContact.fiber_no_cube_box
#print axioms OMA.WitnessTripleContact.degenerate_point_9_16
#print axioms OMA.WitnessTripleContact.ninth_scale
#print axioms OMA.WitnessTripleContact.sigmaF_involutive
#print axioms OMA.WitnessTripleContact.fF_sigma
#print axioms OMA.WitnessTripleContact.wF_eq
#print axioms OMA.WitnessTripleContact.fF_quotient
#print axioms OMA.WitnessTripleContact.fiber_to_quotient
#print axioms OMA.WitnessTripleContact.lift_square
#print axioms OMA.WitnessTripleContact.quotient_point
#print axioms OMA.WitnessTripleContact.fiber_transpose
#print axioms OMA.WitnessTripleContact.tau_rect
#print axioms OMA.WitnessTripleContact.tau_transpose_grid
