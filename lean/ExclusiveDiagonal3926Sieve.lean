import ExclusiveDiagonalReduction
import ExclusiveDiagonalTorsion

/-! # A Mordell–Weil sieve on `y² = x³ + 16·3926²`

The class `(1,151,26)` of a scale-133 row gives `P₀³ + 151P₁³ = 26P₂³`, a point on the
genus-one curve `X³ + 151Y³ = 26Z³`, and hence a rational point on
`E₃ : y² = x³ + 246615616` (`246615616 = 16·3926²`, `3926 = 1·151·26`). This file proves the
local and finite parts of a rank-two Mordell–Weil sieve on `E₃`, with the points

* `P₁ = (-520, 10296)`, `P₂ = (7420/9, -767008/27)`, `T = (0, 15704)` (order 3).

Everything here is kernel-checked, and only one global statement stays open:
`FiniteIndex3926`, that every rational point has a positive multiple in `ℤP₁ + ℤP₂ + ℕT`
(rank at most two, with `P₁, P₂` spanning a finite-index subgroup modulo torsion).

* `tors2`, `tors3`: no rational 2-torsion, and the 3-torsion is `{0, T, -T}`. The proofs use
  13-adic valuations of `246615616` and `4·246615616`.
* `g5` … `g23`: good reduction at 5, 7, 11, 17, 23 through the generic
  `ExclusiveDiagonalReduction.redHom`. `res5` … `res23` give the reductions of `P₁, P₂, T`.
* `cert2`, `cert3`: saturation at 2 (primes 17, 23) and 3 (primes 7, 11). Then `gen12` shows
  that, under `FiniteIndex3926`, every point has a multiple prime to 12 in `ℤP₁ + ℤP₂ + ℕT`.
* `sieve`: `E₃(𝔽₅)` and `E₃(𝔽₁₁)` are killed by 12. No class `(i mod 6, j mod 6, t mod 3)` has
  its reductions in the allowed sets at both 5 and 11. `sieve_point` combines the two.

The allowed set `allowed ℓ U` is the image of the residue solutions `s³ + 151r³ = 26` whose
ratio `26/s³` lies in `U`. `ExclusiveDiagonal3926Row` shows that the point of an actual
row lands there.
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal3926Sieve

open WeierstrassCurve
open ExclusiveDiagonalMW (curve curve_a₁ curve_a₂ curve_a₃ curve_a₄ curve_a₆ addN mulN coords
  coords_add coords_nsmul eq_zero_of_coords zsmul_emod nsmul_emod sqRoots mem_sqRoots mulN_none
  nsmul_mod3 projN)
open ExclusiveDiagonalReduction (Good redHom redP_some_int redP_some_inf Intg intg_div intg_nat
  intg_ofNat equation_c eqn_c negY_c)

/- ## The curve and the points -/

abbrev E3 := (curve (246615616 : ℚ)).toAffine

theorem E3_Δ : (curve (246615616 : ℚ)).Δ ≠ 0 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆]
  norm_num

theorem E3_nonsing {x y : ℚ} (h : y ^ 2 = x ^ 3 + 246615616) : E3.Nonsingular x y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero E3_Δ).mp (equation_c h)

def P1 : E3.Point := .some (-520) 10296 (E3_nonsing (by norm_num))
def P2 : E3.Point := .some (7420 / 9) (-767008 / 27) (E3_nonsing (by norm_num))
def T3 : E3.Point := .some 0 15704 (E3_nonsing (by norm_num))

/-- **The remaining global hypothesis.** Every rational point of `E₃` has a positive multiple in
`ℤP₁ + ℤP₂ + ℕT`. -/
def FiniteIndex3926 : Prop :=
  ∀ Q : E3.Point, ∃ m : ℕ, 0 < m ∧ ∃ i j : ℤ, ∃ t : ℕ, m • Q = i • P1 + j • P2 + t • T3

/-- Mordell–Weil generation `E₃(ℚ) = ℤP₁ + ℤP₂ + ℕT`, a stronger form. -/
def Gen3926 : Prop := ∀ Q : E3.Point, ∃ i j : ℤ, ∃ t : ℕ, Q = i • P1 + j • P2 + t • T3

theorem finiteIndex_of_gen (h : Gen3926) : FiniteIndex3926 := fun Q => by
  obtain ⟨i, j, t, e⟩ := h Q
  exact ⟨1, one_pos, i, j, t, by rw [one_nsmul, e]⟩

/- ## Torsion -/

theorem T3_add_T3 : T3 + T3 = -T3 := by
  rw [T3, Affine.Point.add_self_of_Y_ne (by simp [Affine.negY]; norm_num), Affine.Point.neg_some]
  simp only [Affine.Point.some.injEq]
  constructor
  · simp [Affine.addX, Affine.slope, Affine.negY]
  · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope, Affine.negY]

theorem three_T3 : (3 : ℕ) • T3 = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul, T3_add_T3, neg_add_cancel]

/-- `-246615616` and `-4·246615616` are not rational cubes: 13 divides both exactly twice. -/
theorem no_cube {x c : ℚ} (hc : c = -246615616 ∨ c = -986462464) : x ^ 3 ≠ c := by
  intro h
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have v1 := padicValRat.pow (p := 13) x (k := 3)
  have v2 : padicValRat 13 c = 2 := by
    rcases hc with rfl | rfl
    · rw [padicValRat.neg, show (246615616 : ℚ) = ((13 ^ 2 * 1459264 : ℕ) : ℚ) by norm_num,
        padicValRat.of_nat, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num)]
      norm_num
    · rw [padicValRat.neg, show (986462464 : ℚ) = ((13 ^ 2 * 5837056 : ℕ) : ℚ) by norm_num,
        padicValRat.of_nat, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num)]
      norm_num
  rw [h, v2] at v1
  omega

theorem eqn3 {x y : ℚ} (h : E3.Nonsingular x y) : y ^ 2 = x ^ 3 + 246615616 := eqn_c h.1

theorem negY3 (x y : ℚ) : E3.negY x y = -y := negY_c _ x y

theorem some_ne_zero3 {x y : ℚ} {h : E3.Nonsingular x y} : (Affine.Point.some x y h : E3.Point) ≠ 0 :=
  fun e => by cases e

/-- No rational point of order 2. -/
theorem tors2 {R : E3.Point} (h : (2 : ℕ) • R = 0) : R = 0 := by
  rcases R with _ | ⟨x, y, hR⟩
  · rfl
  · exfalso
    rw [two_nsmul] at h
    by_cases hy : y = E3.negY x y
    · rw [negY3] at hy
      have hy0 : y = 0 := by linarith
      have e := eqn3 hR
      rw [hy0] at e
      exact no_cube (x := x) (Or.inl rfl) (by linarith)
    · rw [Affine.Point.add_self_of_Y_ne hy] at h
      exact some_ne_zero3 h

/-- The rational 3-torsion is `{0, T, -T}`. -/
theorem tors3 {R : E3.Point} (h : (3 : ℕ) • R = 0) : R = 0 ∨ R = T3 ∨ R = -T3 := by
  rcases R with _ | ⟨x, y, hR⟩
  · exact Or.inl rfl
  · right
    have e := eqn3 hR
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul] at h
    have h2 := eq_neg_of_add_eq_zero_left h
    by_cases hy : y = E3.negY x y
    · exfalso
      rw [negY3] at hy
      have hy0 : y = 0 := by linarith
      rw [hy0] at e
      exact no_cube (x := x) (Or.inl rfl) (by linarith)
    · rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.neg_some, Affine.Point.some.injEq] at h2
      have hy0 : y ≠ 0 := fun h0 => hy (by rw [negY3, h0, neg_zero])
      set sl := E3.slope x x y y with hsl
      have hsy : sl * (2 * y) = 3 * x ^ 2 := by
        rw [hsl, Affine.slope_of_Y_ne rfl hy, negY3]
        simp only [curve_a₁, curve_a₂, curve_a₄, mul_zero, zero_mul, add_zero, sub_zero]
        rw [div_mul_eq_mul_div, div_eq_iff (by rw [sub_neg_eq_add]; intro h0; apply hy0; linarith)]
        ring
      have hs2 : sl ^ 2 = 3 * x := by
        have := h2.1
        simp only [Affine.addX, curve_a₁, curve_a₂, zero_mul, add_zero, sub_zero] at this
        linarith
      have h9 : 9 * x ^ 4 = 12 * x * y ^ 2 := by
        calc 9 * x ^ 4 = (3 * x ^ 2) ^ 2 := by ring
          _ = (sl * (2 * y)) ^ 2 := by rw [hsy]
          _ = sl ^ 2 * (4 * y ^ 2) := by ring
          _ = 3 * x * (4 * y ^ 2) := by rw [hs2]
          _ = 12 * x * y ^ 2 := by ring
      have hx0 : x * (x ^ 3 + 986462464) = 0 := by linear_combination (-1/3 : ℚ) * h9 - 4 * x * e
      have hx' : x = 0 := by
        rcases mul_eq_zero.mp hx0 with h0 | h0
        · exact h0
        · exact absurd (by linarith : x ^ 3 = -986462464) (no_cube (Or.inr rfl))
      subst hx'
      have hy2 : y = 15704 ∨ y = -15704 := by
        have : (y - 15704) * (y + 15704) = 0 := by linear_combination e
        rcases mul_eq_zero.mp this with h0 | h0
        · left; linarith
        · right; linarith
      rcases hy2 with rfl | rfl
      · left; rfl
      · right
        rw [T3, Affine.Point.neg_some, Affine.Point.some.injEq, negY3]
        norm_num

theorem torsion23 {p : ℕ} (hp : p = 2 ∨ p = 3) {R : E3.Point} (h : p • R = 0) :
    ∃ u : ℕ, R = u • T3 := by
  rcases hp with rfl | rfl
  · exact ⟨0, by rw [tors2 h, zero_nsmul]⟩
  · rcases tors3 h with h0 | h0 | h0
    · exact ⟨0, by rw [h0, zero_nsmul]⟩
    · exact ⟨1, by rw [h0, one_nsmul]⟩
    · exact ⟨2, by rw [h0, two_nsmul, T3_add_T3]⟩

/- ## Finite fields: points, multiples and divisibility -/

section Finite

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem coords_spec3 {X : (curve (246615616 : ZMod ℓ)).toAffine.Point} {x y : ℕ}
    (h : coords X = some (x, y)) : x < ℓ ∧ y < ℓ ∧ y ^ 2 % ℓ = (x ^ 3 + 246615616) % ℓ := by
  rcases X with _ | ⟨x', y', hx'⟩
  · simp [coords] at h
  · simp only [coords, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨ZMod.val_lt _, ZMod.val_lt _, ?_⟩
    have e := hx'.1
    rw [Affine.equation_iff] at e
    simp only [curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆] at e
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    simp only [ZMod.natCast_zmod_val]
    linear_combination e

variable (ℓ) in
/-- `target` is not `p` times a point of `E₃(𝔽_ℓ)`. -/
def notInPE3 (p : ℕ) (target : Option (ℕ × ℕ)) : Bool :=
  target != none && (List.range ℓ).all fun x =>
    ((sqRoots ℓ).getD ((x ^ 3 + 246615616) % ℓ) []).all fun y => mulN ℓ (some (x, y)) p != target

theorem notInPE3_spec (h2 : ℓ ≠ 2) {p : ℕ} {target : Option (ℕ × ℕ)}
    (hc : notInPE3 ℓ p target = true) (X : (curve (246615616 : ZMod ℓ)).toAffine.Point) :
    coords (p • X) ≠ target := by
  rw [coords_nsmul h2 rfl]
  rw [notInPE3, Bool.and_eq_true, bne_iff_ne] at hc
  rcases hX : coords X with _ | ⟨x, y⟩
  · rw [mulN_none]; exact hc.1.symm
  · obtain ⟨hx, hy, he⟩ := coords_spec3 hX
    have := List.all_eq_true.mp (List.all_eq_true.mp hc.2 x (List.mem_range.mpr hx)) y
      (mem_sqRoots hy he)
    exact bne_iff_ne.mp this

variable (ℓ) in
/-- Every point of `E₃(𝔽_ℓ)` is killed by `e`. -/
def killedBy3 (e : ℕ) : Bool :=
  (List.range ℓ).all fun x =>
    ((sqRoots ℓ).getD ((x ^ 3 + 246615616) % ℓ) []).all fun y => mulN ℓ (some (x, y)) e == none

theorem killedBy3_spec (h2 : ℓ ≠ 2) {e : ℕ} (hc : killedBy3 ℓ e = true)
    (X : (curve (246615616 : ZMod ℓ)).toAffine.Point) : e • X = 0 := by
  apply eq_zero_of_coords
  rw [coords_nsmul h2 rfl]
  rcases hX : coords X with _ | ⟨x, y⟩
  · exact mulN_none ℓ e
  · obtain ⟨hx, hy, he⟩ := coords_spec3 hX
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hc x (List.mem_range.mpr hx)) y
      (mem_sqRoots hy he))

end Finite

/- ## Reduction of `P₁`, `P₂`, `T` -/

section Reduce

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem good3 (ℓ : ℕ) [Fact ℓ.Prime] (h2 : (2 : ZMod ℓ) ≠ 0) (h3 : (3 : ZMod ℓ) ≠ 0)
    (hD : (246615616 : ZMod ℓ) ≠ 0) : Good ℓ (246615616 : ℚ) (246615616 : ZMod ℓ) :=
  ⟨intg_ofNat 246615616, by simp, h2, h3, hD⟩

theorem coords_red {D : ℚ} {Dℓ : ZMod ℓ} (g : Good ℓ D Dℓ) {x y : ℚ}
    (h : (curve D).toAffine.Nonsingular x y) (hx : Intg ℓ x) :
    coords (redHom g (.some x y h)) = some ((x : ZMod ℓ).val, (y : ZMod ℓ).val) := by
  have e : redHom g (.some x y h) = .some _ _ (ExclusiveDiagonalReduction.red_nonsingular g hx h) :=
    redP_some_int g h hx
  rw [e]
  rfl

theorem red_inf {D : ℚ} {Dℓ : ZMod ℓ} (g : Good ℓ D Dℓ) {x y : ℚ}
    (h : (curve D).toAffine.Nonsingular x y) (hx : ¬ Intg ℓ x) : redHom g (.some x y h) = 0 :=
  redP_some_inf g h hx

/-- The residue of `q = n/d` is `r` when `r·d ≡ n`. -/
theorem val_frac {q : ℚ} {n : ℤ} {d r : ℕ} (hq : q * d = n) (hd : (d : ZMod ℓ) ≠ 0) (hr : r < ℓ)
    (hrd : (r : ZMod ℓ) * d = n) : Intg ℓ q ∧ (q : ZMod ℓ).val = r := by
  have hd0 : (d : ℚ) ≠ 0 := by
    intro h0
    apply hd
    rw [show d = 0 by exact_mod_cast h0, Nat.cast_zero]
  have hq' : q = (n : ℚ) / d := by rw [← hq]; field_simp
  obtain ⟨hi, hc⟩ := intg_div (ℓ := ℓ) (a := (n : ℚ)) (b := (d : ℚ)) (by simp [Intg]) (intg_nat d)
    (by rwa [Rat.cast_natCast])
  rw [← hq'] at hi hc
  refine ⟨hi, ?_⟩
  rw [hc, Rat.cast_intCast, Rat.cast_natCast, ← hrd, mul_div_assoc, div_self hd, mul_one,
    ZMod.val_natCast, Nat.mod_eq_of_lt hr]

theorem red_pt {D : ℚ} {Dℓ : ZMod ℓ} (g : Good ℓ D Dℓ) {x y : ℚ}
    (h : (curve D).toAffine.Nonsingular x y) {nx ny : ℤ} {dx dy rx ry : ℕ} (ex : x * dx = nx)
    (ey : y * dy = ny) (hdx : (dx : ZMod ℓ) ≠ 0) (hdy : (dy : ZMod ℓ) ≠ 0) (hrx : rx < ℓ)
    (hry : ry < ℓ) (cx : (rx : ZMod ℓ) * dx = nx) (cy : (ry : ZMod ℓ) * dy = ny) :
    coords (redHom g (.some x y h)) = some (rx, ry) := by
  obtain ⟨ix, vx⟩ := val_frac ex hdx hrx cx
  obtain ⟨-, vy⟩ := val_frac ey hdy hry cy
  rw [coords_red g h ix, vx, vy]

variable (g : Good ℓ (246615616 : ℚ) (246615616 : ZMod ℓ))

theorem red_P1 {rx ry : ℕ} (hrx : rx < ℓ) (hry : ry < ℓ) (cx : (rx : ZMod ℓ) = -520)
    (cy : (ry : ZMod ℓ) = 10296) : coords (redHom g P1) = some (rx, ry) := by
  unfold P1
  exact red_pt g _ (nx := -520) (ny := 10296) (dx := 1) (dy := 1) (by norm_num) (by norm_num)
    (by simp) (by simp) hrx hry (by simp [cx]) (by simp [cy])

theorem red_P2 {rx ry : ℕ} (hrx : rx < ℓ) (hry : ry < ℓ) (cx : (rx : ZMod ℓ) * 9 = 7420)
    (cy : (ry : ZMod ℓ) * 27 = -767008) : coords (redHom g P2) = some (rx, ry) := by
  have h3 := g.three
  unfold P2
  exact red_pt g _ (nx := 7420) (ny := -767008) (dx := 9) (dy := 27) (by norm_num) (by norm_num)
    (by rw [show ((9 : ℕ) : ZMod ℓ) = 3 * 3 by norm_num]; exact mul_ne_zero h3 h3)
    (by rw [show ((27 : ℕ) : ZMod ℓ) = 3 * 3 * 3 by norm_num]; exact mul_ne_zero (mul_ne_zero h3 h3) h3)
    hrx hry (by push_cast; exact cx) (by push_cast; exact cy)

theorem red_T3 {ry : ℕ} (hl : 0 < ℓ) (hry : ry < ℓ) (cy : (ry : ZMod ℓ) = 15704) :
    coords (redHom g T3) = some (0, ry) := by
  unfold T3
  exact red_pt g _ (nx := 0) (ny := 15704) (dx := 1) (dy := 1) (by norm_num) (by norm_num)
    (by simp) (by simp) hl hry (by simp) (by simp [cy])

end Reduce

/-- Residues of `P₁`, `P₂`, `T` at the primes used. -/
def res : ℕ → Option (ℕ × ℕ) × Option (ℕ × ℕ) × Option (ℕ × ℕ)
  | 5 => (some (0, 1), some (0, 1), some (0, 4))
  | 7 => (some (5, 6), some (0, 4), some (0, 3))
  | 11 => (some (8, 0), some (8, 0), some (0, 7))
  | 17 => (some (7, 11), some (16, 10), some (0, 13))
  | 23 => (some (9, 15), some (22, 22), some (0, 18))
  | _ => (none, none, none)

/-- A reduction map sends `P₁, P₂, T` to `res ℓ`. -/
def ResAt (ℓ : ℕ) [Fact ℓ.Prime] (red : E3.Point →+ (curve (246615616 : ZMod ℓ)).toAffine.Point) :
    Prop :=
  coords (red P1) = (res ℓ).1 ∧ coords (red P2) = (res ℓ).2.1 ∧ coords (red T3) = (res ℓ).2.2

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem g5 : Good 5 (246615616 : ℚ) (246615616 : ZMod 5) := good3 5 (by decide) (by decide) (by decide)
theorem g7 : Good 7 (246615616 : ℚ) (246615616 : ZMod 7) := good3 7 (by decide) (by decide) (by decide)
theorem g11 : Good 11 (246615616 : ℚ) (246615616 : ZMod 11) :=
  good3 11 (by decide) (by decide) (by decide)
theorem g17 : Good 17 (246615616 : ℚ) (246615616 : ZMod 17) :=
  good3 17 (by decide) (by decide) (by decide)
theorem g23 : Good 23 (246615616 : ℚ) (246615616 : ZMod 23) :=
  good3 23 (by decide) (by decide) (by decide)

theorem res5 : ResAt 5 (redHom g5) :=
  ⟨red_P1 g5 (rx := 0) (ry := 1) (by norm_num) (by norm_num) (by decide) (by decide),
    red_P2 g5 (rx := 0) (ry := 1) (by norm_num) (by norm_num) (by decide) (by decide),
    red_T3 g5 (ry := 4) (by norm_num) (by norm_num) (by decide)⟩
theorem res7 : ResAt 7 (redHom g7) :=
  ⟨red_P1 g7 (rx := 5) (ry := 6) (by norm_num) (by norm_num) (by decide) (by decide),
    red_P2 g7 (rx := 0) (ry := 4) (by norm_num) (by norm_num) (by decide) (by decide),
    red_T3 g7 (ry := 3) (by norm_num) (by norm_num) (by decide)⟩
theorem res11 : ResAt 11 (redHom g11) :=
  ⟨red_P1 g11 (rx := 8) (ry := 0) (by norm_num) (by norm_num) (by decide) (by decide),
    red_P2 g11 (rx := 8) (ry := 0) (by norm_num) (by norm_num) (by decide) (by decide),
    red_T3 g11 (ry := 7) (by norm_num) (by norm_num) (by decide)⟩
theorem res17 : ResAt 17 (redHom g17) :=
  ⟨red_P1 g17 (rx := 7) (ry := 11) (by norm_num) (by norm_num) (by decide) (by decide),
    red_P2 g17 (rx := 16) (ry := 10) (by norm_num) (by norm_num) (by decide) (by decide),
    red_T3 g17 (ry := 13) (by norm_num) (by norm_num) (by decide)⟩
theorem res23 : ResAt 23 (redHom g23) :=
  ⟨red_P1 g23 (rx := 9) (ry := 15) (by norm_num) (by norm_num) (by decide) (by decide),
    red_P2 g23 (rx := 22) (ry := 22) (by norm_num) (by norm_num) (by decide) (by decide),
    red_T3 g23 (ry := 18) (by norm_num) (by norm_num) (by decide)⟩

/- ## Classes `i • P₁ + j • P₂ + t • T` modulo `ℓ` -/

/-- The class `i • P₁ + j • P₂ + t • T` on residues. -/
def cls (ℓ : ℕ) (g1 g2 g3 : Option (ℕ × ℕ)) (i j t : ℕ) : Option (ℕ × ℕ) :=
  addN ℓ (addN ℓ (mulN ℓ g1 i) (mulN ℓ g2 j)) (mulN ℓ g3 t)

def clsR (ℓ i j t : ℕ) : Option (ℕ × ℕ) := cls ℓ (res ℓ).1 (res ℓ).2.1 (res ℓ).2.2 i j t

section Classes

variable {ℓ : ℕ} [Fact ℓ.Prime] {red : E3.Point →+ (curve (246615616 : ZMod ℓ)).toAffine.Point}

theorem coords_cls (h2 : ℓ ≠ 2) (hr : ResAt ℓ red) (i j t : ℕ) :
    coords (i • red P1 + j • red P2 + t • red T3) = clsR ℓ i j t := by
  obtain ⟨e1, e2, e3⟩ := hr
  rw [coords_add h2, coords_add h2, coords_nsmul h2 e1, coords_nsmul h2 e2, coords_nsmul h2 e3]
  rfl

theorem split_zsmul {A : Type*} [AddCommGroup A] {p : ℕ} (hp : 0 < p) (n : ℤ) (x : A) :
    n • x = (n % p).toNat • x + p • ((n / p) • x) := by
  have hnn : 0 ≤ n % p := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : (n % p).toNat • x = (n % p) • x := by rw [← natCast_zsmul, Int.toNat_of_nonneg hnn]
  have h2 : p • ((n / p) • x) = ((p : ℤ) * (n / p)) • x := by rw [← natCast_zsmul, smul_smul]
  rw [h1, h2, ← add_zsmul, Int.emod_add_mul_ediv]

/-- If `p • Q' = i • P₁ + j • P₂ + t • T`, the class `(i mod p, j mod p, t mod 3)` is `p` times a
point modulo `ℓ`. -/
theorem class_in_pE3 (h2 : ℓ ≠ 2) (hr : ResAt ℓ red) {p : ℕ} (hp : 0 < p) {Q' : E3.Point}
    {i j : ℤ} {t : ℕ} (h : p • Q' = i • P1 + j • P2 + t • T3) :
    ∃ X : (curve (246615616 : ZMod ℓ)).toAffine.Point,
      coords (p • X) = clsR ℓ (i % p).toNat (j % p).toNat (t % 3) := by
  refine ⟨red Q' - (i / p) • red P1 - (j / p) • red P2, ?_⟩
  have e := congrArg red h
  rw [map_nsmul, map_add, map_add, map_zsmul, map_zsmul, map_nsmul] at e
  have h3 : (3 : ℕ) • red T3 = 0 := by rw [← map_nsmul, three_T3, map_zero]
  have key : p • (red Q' - (i / p) • red P1 - (j / p) • red P2) =
      (i % p).toNat • red P1 + (j % p).toNat • red P2 + (t % 3) • red T3 := by
    rw [nsmul_sub, nsmul_sub, e, split_zsmul hp i (red P1), split_zsmul hp j (red P2),
      ← nsmul_mod3 h3]
    abel
  rw [key, coords_cls h2 hr]

/-- The reduction of `i • P₁ + j • P₂ + t • T` through periods `6, 6, 3`. -/
theorem red_decomp3 (h2 : ℓ ≠ 2) (hr : ResAt ℓ red)
    (hN : mulN ℓ (res ℓ).1 6 = none ∧ mulN ℓ (res ℓ).2.1 6 = none ∧ mulN ℓ (res ℓ).2.2 3 = none)
    (i j : ℤ) (t : ℕ) :
    coords (red (i • P1 + j • P2 + t • T3)) =
      clsR ℓ (i % (6 : ℕ)).toNat (j % (6 : ℕ)).toNat ((t : ℤ) % (3 : ℕ)).toNat := by
  have hr' := hr
  obtain ⟨e1, e2, e3⟩ := hr'
  have z1 : (6 : ℕ) • red P1 = 0 := eq_zero_of_coords (by rw [coords_nsmul h2 e1]; exact hN.1)
  have z2 : (6 : ℕ) • red P2 = 0 := eq_zero_of_coords (by rw [coords_nsmul h2 e2]; exact hN.2.1)
  have z3 : (3 : ℕ) • red T3 = 0 := eq_zero_of_coords (by rw [coords_nsmul h2 e3]; exact hN.2.2)
  rw [map_add, map_add, map_zsmul, map_zsmul, map_nsmul, zsmul_emod (by norm_num) z1 i,
    zsmul_emod (by norm_num) z2 j, nsmul_emod (by norm_num) z3 t]
  exact coords_cls h2 hr _ _ _

/-- Under a reduction killing everything by 12, the reduction of a point is that of a
combination of `P₁, P₂, T`. -/
theorem red_of_coprime3 (h2 : ℓ ≠ 2) (hk : killedBy3 ℓ 12 = true) {Q : E3.Point} {m m' : ℕ}
    (hmm : m * m' % 12 = 1) {i j : ℤ} {t : ℕ} (hQ : m • Q = i • P1 + j • P2 + t • T3) :
    red Q = red (((m' : ℤ) * i) • P1 + ((m' : ℤ) * j) • P2 + (m' * t) • T3) := by
  have kill := killedBy3_spec h2 hk (red Q)
  have h1 : (m * m') • red Q = red Q := by
    conv_lhs => rw [← Nat.mod_add_div (m * m') 12, hmm, add_nsmul, one_nsmul, mul_nsmul, kill,
      nsmul_zero, add_zero]
  have h2' : m' • (i • P1 + j • P2 + t • T3) =
      ((m' : ℤ) * i) • P1 + ((m' : ℤ) * j) • P2 + (m' * t) • T3 := by
    have e1 : m' • (i • P1) = ((m' : ℤ) * i) • P1 := by rw [← natCast_zsmul, smul_smul]
    have e2 : m' • (j • P2) = ((m' : ℤ) * j) • P2 := by rw [← natCast_zsmul, smul_smul]
    rw [nsmul_add, nsmul_add, e1, e2, smul_smul]
  rw [← h1, mul_nsmul, ← map_nsmul, hQ, ← map_nsmul, h2']

end Classes

/- ## Saturation at 2 and 3 -/

theorem cert2 : (List.range 2).all (fun i => (List.range 2).all fun j => (List.range 3).all fun t =>
    decide (i = 0 ∧ j = 0) || notInPE3 17 2 (clsR 17 i j t) || notInPE3 23 2 (clsR 23 i j t)) =
    true := by
  decide +kernel

theorem cert3 : (List.range 3).all (fun i => (List.range 3).all fun j => (List.range 3).all fun t =>
    decide (i = 0 ∧ j = 0 ∧ t = 0) || notInPE3 7 3 (clsR 7 i j t) || notInPE3 11 3 (clsR 11 i j t)) =
    true := by
  decide +kernel

/-- A point whose `p`-multiple (`p = 2, 3`) is a trivial class lies in `ℤP₁ + ℤP₂ + ℕT`. -/
theorem sat_trivial3 {p : ℕ} (h23 : p = 2 ∨ p = 3) {Q' : E3.Point} {i j : ℤ} {t : ℕ}
    (h : p • Q' = i • P1 + j • P2 + t • T3) (hi : i % p = 0) (hj : j % p = 0)
    (ht : p ≠ 3 ∨ t % 3 = 0) : ∃ i' j' : ℤ, ∃ t' : ℕ, Q' = i' • P1 + j' • P2 + t' • T3 := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, t • T3 = p • (s • T3) := by
    rcases ht with h3 | h3
    · have hp2 : p = 2 := by rcases h23 with h | h; exact h; exact absurd h h3
      subst hp2
      refine ⟨2 * t, ?_⟩
      rw [smul_smul, nsmul_mod3 three_T3 t, nsmul_mod3 three_T3 (2 * (2 * t))]
      congr 1
      omega
    · exact ⟨0, by rw [nsmul_mod3 three_T3, h3, zero_nsmul, nsmul_zero]⟩
  have hki : i = (p : ℤ) * (i / p) := by
    have := Int.emod_add_mul_ediv i p
    rw [hi, zero_add] at this
    exact this.symm
  have hkj : j = (p : ℤ) * (j / p) := by
    have := Int.emod_add_mul_ediv j p
    rw [hj, zero_add] at this
    exact this.symm
  have hpi : p • ((i / p) • P1) = i • P1 := by rw [← natCast_zsmul, smul_smul, ← hki]
  have hpj : p • ((j / p) • P2) = j • P2 := by rw [← natCast_zsmul, smul_smul, ← hkj]
  set R := Q' - ((i / p) • P1 + (j / p) • P2 + s • T3)
  have hR : p • R = 0 := by
    rw [nsmul_sub, h, nsmul_add, nsmul_add, ← hs, hpi, hpj, sub_self]
  obtain ⟨u, hu⟩ := torsion23 h23 hR
  refine ⟨i / p, j / p, s + u, ?_⟩
  rw [add_nsmul, ← add_assoc, ← hu]
  simp only [R]
  abel

theorem sat2 {Q' : E3.Point} {i j : ℤ} {t : ℕ} (h : (2 : ℕ) • Q' = i • P1 + j • P2 + t • T3) :
    ∃ i' j' : ℤ, ∃ t' : ℕ, Q' = i' • P1 + j' • P2 + t' • T3 := by
  by_cases hij : i % ((2 : ℕ) : ℤ) = 0 ∧ j % ((2 : ℕ) : ℤ) = 0
  · exact sat_trivial3 (Or.inl rfl) h hij.1 hij.2 (Or.inl (by norm_num))
  · exfalso
    obtain ⟨X17, hX17⟩ := class_in_pE3 (by norm_num) res17 (by norm_num) h
    obtain ⟨X23, hX23⟩ := class_in_pE3 (by norm_num) res23 (by norm_num) h
    have hi : (i % ((2 : ℕ) : ℤ)).toNat < 2 := by omega
    have hj : (j % ((2 : ℕ) : ℤ)).toNat < 2 := by omega
    have hij' : ¬ ((i % ((2 : ℕ) : ℤ)).toNat = 0 ∧ (j % ((2 : ℕ) : ℤ)).toNat = 0) := by omega
    have c := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert2 _
      (List.mem_range.mpr hi)) _ (List.mem_range.mpr hj)) (t % 3)
      (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    simp only [Bool.or_eq_true, decide_eq_true_eq, hij', false_or] at c
    rcases c with c | c
    · exact notInPE3_spec (by norm_num) c X17 hX17
    · exact notInPE3_spec (by norm_num) c X23 hX23

theorem sat3 {Q' : E3.Point} {i j : ℤ} {t : ℕ} (h : (3 : ℕ) • Q' = i • P1 + j • P2 + t • T3) :
    ∃ i' j' : ℤ, ∃ t' : ℕ, Q' = i' • P1 + j' • P2 + t' • T3 := by
  by_cases hij : i % ((3 : ℕ) : ℤ) = 0 ∧ j % ((3 : ℕ) : ℤ) = 0 ∧ t % 3 = 0
  · exact sat_trivial3 (Or.inr rfl) h hij.1 hij.2.1 (Or.inr hij.2.2)
  · exfalso
    obtain ⟨X7, hX7⟩ := class_in_pE3 (by norm_num) res7 (by norm_num) h
    obtain ⟨X11, hX11⟩ := class_in_pE3 (by norm_num) res11 (by norm_num) h
    have hi : (i % ((3 : ℕ) : ℤ)).toNat < 3 := by omega
    have hj : (j % ((3 : ℕ) : ℤ)).toNat < 3 := by omega
    have hij' : ¬ ((i % ((3 : ℕ) : ℤ)).toNat = 0 ∧ (j % ((3 : ℕ) : ℤ)).toNat = 0 ∧ t % 3 = 0) := by
      omega
    have c := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert3 _
      (List.mem_range.mpr hi)) _ (List.mem_range.mpr hj)) (t % 3)
      (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    simp only [Bool.or_eq_true, decide_eq_true_eq, hij', false_or] at c
    rcases c with c | c
    · exact notInPE3_spec (by norm_num) c X7 hX7
    · exact notInPE3_spec (by norm_num) c X11 hX11

/-- Under `FiniteIndex3926`, every point has a multiple prime to 12 in `ℤP₁ + ℤP₂ + ℕT`. -/
theorem gen12 (hFI : FiniteIndex3926) (Q : E3.Point) :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime m 12 ∧ ∃ i j : ℤ, ∃ t : ℕ, m • Q = i • P1 + j • P2 + t • T3 := by
  classical
  have hex := hFI Q
  have hm := Nat.find_spec hex
  refine ⟨Nat.find hex, hm.1, Nat.coprime_of_dvd fun p hp hpm hp12 => ?_, hm.2⟩
  have hp' : p = 2 ∨ p = 3 := by
    have h12 : p ∣ 2 ^ 2 * 3 := hp12
    rcases (Nat.Prime.dvd_mul hp).mp h12 with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  obtain ⟨k, hk⟩ := hpm
  obtain ⟨i, j, t, hijt⟩ := hm.2
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hk; exact absurd hk hm.1.ne'
    · exact h0
  have hlt : k < Nat.find hex := by
    rw [hk]; have := hp.two_le; nlinarith
  have hpk : p • (k • Q) = i • P1 + j • P2 + t • T3 := by rw [smul_smul, ← hk, hijt]
  have hsat : ∃ i' j' : ℤ, ∃ t' : ℕ, k • Q = i' • P1 + j' • P2 + t' • T3 := by
    rcases hp' with rfl | rfl
    · exact sat2 hpk
    · exact sat3 hpk
  exact Nat.find_min hex hlt ⟨hkpos, hsat⟩

/- ## The sieve at 5 and 11 -/

/-- Reductions of points from residue solutions `s³ + 151r³ = 26` whose ratio `[26 : s³]` lies in
`U`, together with `0` when `0 ∈ U`. -/
def allowed (ℓ : ℕ) (U : List ℕ) : List (Option (ℕ × ℕ)) :=
  (if U.contains 0 then [none] else []) ++
    (List.range ℓ).flatMap fun s => (List.range ℓ).filterMap fun r =>
      if (s ^ 3 + 151 * r ^ 3) % ℓ = 26 % ℓ ∧ U.contains (projN ℓ 26 (s ^ 3)) = true then
        some (some ((ℓ - 604 * s * r % ℓ) % ℓ, (1208 * s ^ 3 + (ℓ - 15704 % ℓ)) % ℓ)) else none

theorem killed : killedBy3 5 12 = true ∧ killedBy3 11 12 = true := by decide +kernel

theorem periods5 : mulN 5 (res 5).1 6 = none ∧ mulN 5 (res 5).2.1 6 = none ∧
    mulN 5 (res 5).2.2 3 = none := by decide +kernel

theorem periods11 : mulN 11 (res 11).1 6 = none ∧ mulN 11 (res 11).2.1 6 = none ∧
    mulN 11 (res 11).2.2 3 = none := by decide +kernel

/-- **The finite sieve.** No class `(i mod 6, j mod 6, t mod 3)` is allowed at both 5 and 11. -/
theorem sieve : (List.range 6).all (fun i => (List.range 6).all fun j => (List.range 3).all fun t =>
    !((allowed 5 ExclusiveDiagonalMW.U5).contains (clsR 5 i j t) &&
      (allowed 11 ExclusiveDiagonalTorsion.U11).contains (clsR 11 i j t))) = true := by
  decide +kernel

/-- **Point-level exclusion.** Under `FiniteIndex3926`, no rational point of `E₃` reduces into the
allowed sets at both 5 and 11. -/
theorem sieve_point (hFI : FiniteIndex3926) (Q : E3.Point) :
    ¬ (coords (redHom g5 Q) ∈ allowed 5 ExclusiveDiagonalMW.U5 ∧
      coords (redHom g11 Q) ∈ allowed 11 ExclusiveDiagonalTorsion.U11) := by
  rintro ⟨m5, m11⟩
  obtain ⟨m, -, hcop, i, j, t, hQ⟩ := gen12 hFI Q
  set m' := m ^ (Nat.totient 12 - 1)
  have hmm : m * m' % 12 = 1 := by
    have ht : 0 < Nat.totient 12 := Nat.totient_pos.mpr (by norm_num)
    rw [show m * m' = m ^ Nat.totient 12 by rw [← pow_succ', Nat.sub_add_cancel ht]]
    exact Nat.ModEq.pow_totient hcop
  rw [red_of_coprime3 (red := redHom g5) (by norm_num) killed.1 hmm hQ,
    red_decomp3 (by norm_num) res5 periods5] at m5
  rw [red_of_coprime3 (red := redHom g11) (by norm_num) killed.2 hmm hQ,
    red_decomp3 (by norm_num) res11 periods11] at m11
  have hi : (((m' : ℤ) * i) % (6 : ℕ)).toNat < 6 := by omega
  have hj : (((m' : ℤ) * j) % (6 : ℕ)).toNat < 6 := by omega
  have ht : (((m' * t : ℕ) : ℤ) % (3 : ℕ)).toNat < 3 := by omega
  have hs := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp sieve _
    (List.mem_range.mpr hi)) _ (List.mem_range.mpr hj)) _ (List.mem_range.mpr ht)
  rw [List.contains_iff_mem.mpr m5, List.contains_iff_mem.mpr m11] at hs
  exact absurd hs (by decide)

end OMA.SemiMagicCubes.ExclusiveDiagonal3926Sieve

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Sieve.tors3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Sieve.res23
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Sieve.cert2
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Sieve.cert3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Sieve.gen12
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Sieve.sieve
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926Sieve.sieve_point
