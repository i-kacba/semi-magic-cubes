import ExclusiveDiagonalReduction

/-! # The curve `y² = x³ + 16·1406²` of the class `(37,1,38)`

The class `(37,1,38)` of a scale-133 row gives `37A³ + B³ = 38C³` and a rational point on
`E₆ : y² = x³ + 31629376` (`31629376 = 16·1406²`, `1406 = 37·1·38`). The diagonal points
`(1,1,1)` and `(41,97,45)` give

* `P₁ = (−148, 5328)`, `P₂ = (−588596/2025, 242335792/91125)`, and `T = (0, 5624)` (order 3).

This file holds the parts of the Mordell–Weil sieve that do not depend on the sieve primes:

* `tors2`, `tors3`: no rational 2-torsion, and the rational 3-torsion is `{0, T, −T}`. The proof
  uses 19-adic valuations: `31629376 = 19²·87616` and `4·31629376 = 19²·350464`.
* `good6`, `red_P1`, `red_P2`, `red_T6`, `red_P2_five`: reduction homomorphisms (from
  `ExclusiveDiagonalReduction.redHom`) and the residues of the three points.
* The class calculus: `coords_cls`, `class_in_pE6`, `red_decomp6`, `red_of_coprime6`,
  `sat_trivial6`. It is stated for arbitrary residues `g₁, g₂, g₃` of `P₁, P₂, T`.
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal1406Curve

open WeierstrassCurve
open ExclusiveDiagonalMW (curve curve_a₁ curve_a₂ curve_a₃ curve_a₄ curve_a₆ addN mulN coords
  coords_add coords_nsmul eq_zero_of_coords zsmul_emod nsmul_emod sqRoots mem_sqRoots mulN_none
  nsmul_mod3)
open ExclusiveDiagonalReduction (Good redHom redP_some_int redP_some_inf Intg intg_div intg_nat
  intg_ofNat equation_c eqn_c negY_c)

/- ## The curve and the points -/

abbrev E6 := (curve (31629376 : ℚ)).toAffine

theorem E6_Δ : (curve (31629376 : ℚ)).Δ ≠ 0 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆]
  norm_num

theorem E6_nonsing {x y : ℚ} (h : y ^ 2 = x ^ 3 + 31629376) : E6.Nonsingular x y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero E6_Δ).mp (equation_c h)

def P1 : E6.Point := .some (-148) 5328 (E6_nonsing (by norm_num))
def P2 : E6.Point := .some (-588596 / 2025) (242335792 / 91125) (E6_nonsing (by norm_num))
def T6 : E6.Point := .some 0 5624 (E6_nonsing (by norm_num))

/-- **Rank at most two**: every rational point of `E₆` has a positive multiple in
`ℤP₁ + ℤP₂ + ℕT`. -/
def FiniteIndex1406 : Prop :=
  ∀ Q : E6.Point, ∃ m : ℕ, 0 < m ∧ ∃ i j : ℤ, ∃ t : ℕ, m • Q = i • P1 + j • P2 + t • T6

/- ## Torsion -/

theorem T6_add_T6 : T6 + T6 = -T6 := by
  rw [T6, Affine.Point.add_self_of_Y_ne (by simp [Affine.negY]; norm_num), Affine.Point.neg_some]
  simp only [Affine.Point.some.injEq]
  constructor
  · simp [Affine.addX, Affine.slope, Affine.negY]
  · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope, Affine.negY]

theorem three_T6 : (3 : ℕ) • T6 = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul, T6_add_T6, neg_add_cancel]

/-- `−31629376` and `−4·31629376` are not rational cubes: 19 divides both exactly twice. -/
theorem no_cube {x c : ℚ} (hc : c = -31629376 ∨ c = -126517504) : x ^ 3 ≠ c := by
  intro h
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have v1 := padicValRat.pow (p := 19) x (k := 3)
  have v2 : padicValRat 19 c = 2 := by
    rcases hc with rfl | rfl
    · rw [padicValRat.neg, show (31629376 : ℚ) = ((19 ^ 2 * 87616 : ℕ) : ℚ) by norm_num,
        padicValRat.of_nat, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num)]
      norm_num
    · rw [padicValRat.neg, show (126517504 : ℚ) = ((19 ^ 2 * 350464 : ℕ) : ℚ) by norm_num,
        padicValRat.of_nat, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num)]
      norm_num
  rw [h, v2] at v1
  omega

theorem eqn6 {x y : ℚ} (h : E6.Nonsingular x y) : y ^ 2 = x ^ 3 + 31629376 := eqn_c h.1

theorem negY6 (x y : ℚ) : E6.negY x y = -y := negY_c _ x y

theorem some_ne_zero6 {x y : ℚ} {h : E6.Nonsingular x y} :
    (Affine.Point.some x y h : E6.Point) ≠ 0 :=
  fun e => by cases e

/-- No rational point of order 2. -/
theorem tors2 {R : E6.Point} (h : (2 : ℕ) • R = 0) : R = 0 := by
  rcases R with _ | ⟨x, y, hR⟩
  · rfl
  · exfalso
    rw [two_nsmul] at h
    by_cases hy : y = E6.negY x y
    · rw [negY6] at hy
      have hy0 : y = 0 := by linarith
      have e := eqn6 hR
      rw [hy0] at e
      exact no_cube (x := x) (Or.inl rfl) (by linarith)
    · rw [Affine.Point.add_self_of_Y_ne hy] at h
      exact some_ne_zero6 h

/-- The rational 3-torsion is `{0, T, −T}`. -/
theorem tors3 {R : E6.Point} (h : (3 : ℕ) • R = 0) : R = 0 ∨ R = T6 ∨ R = -T6 := by
  rcases R with _ | ⟨x, y, hR⟩
  · exact Or.inl rfl
  · right
    have e := eqn6 hR
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul] at h
    have h2 := eq_neg_of_add_eq_zero_left h
    by_cases hy : y = E6.negY x y
    · exfalso
      rw [negY6] at hy
      have hy0 : y = 0 := by linarith
      rw [hy0] at e
      exact no_cube (x := x) (Or.inl rfl) (by linarith)
    · rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.neg_some, Affine.Point.some.injEq] at h2
      have hy0 : y ≠ 0 := fun h0 => hy (by rw [negY6, h0, neg_zero])
      set sl := E6.slope x x y y with hsl
      have hsy : sl * (2 * y) = 3 * x ^ 2 := by
        rw [hsl, Affine.slope_of_Y_ne rfl hy, negY6]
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
      have hx0 : x * (x ^ 3 + 126517504) = 0 := by linear_combination (-1/3 : ℚ) * h9 - 4 * x * e
      have hx' : x = 0 := by
        rcases mul_eq_zero.mp hx0 with h0 | h0
        · exact h0
        · exact absurd (by linarith : x ^ 3 = -126517504) (no_cube (Or.inr rfl))
      subst hx'
      have hy2 : y = 5624 ∨ y = -5624 := by
        have : (y - 5624) * (y + 5624) = 0 := by linear_combination e
        rcases mul_eq_zero.mp this with h0 | h0
        · left; linarith
        · right; linarith
      rcases hy2 with rfl | rfl
      · left; rfl
      · right
        rw [T6, Affine.Point.neg_some, Affine.Point.some.injEq, negY6]
        norm_num

theorem torsion23 {p : ℕ} (hp : p = 2 ∨ p = 3) {R : E6.Point} (h : p • R = 0) :
    ∃ u : ℕ, R = u • T6 := by
  rcases hp with rfl | rfl
  · exact ⟨0, by rw [tors2 h, zero_nsmul]⟩
  · rcases tors3 h with h0 | h0 | h0
    · exact ⟨0, by rw [h0, zero_nsmul]⟩
    · exact ⟨1, by rw [h0, one_nsmul]⟩
    · exact ⟨2, by rw [h0, two_nsmul, T6_add_T6]⟩

/- ## Finite fields: points, multiples and divisibility -/

section Finite

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem coords_spec6 {X : (curve (31629376 : ZMod ℓ)).toAffine.Point} {x y : ℕ}
    (h : coords X = some (x, y)) : x < ℓ ∧ y < ℓ ∧ y ^ 2 % ℓ = (x ^ 3 + 31629376) % ℓ := by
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
/-- `target` is not `p` times a point of `E₆(𝔽_ℓ)`. -/
def notInPE6 (p : ℕ) (target : Option (ℕ × ℕ)) : Bool :=
  target != none && (List.range ℓ).all fun x =>
    ((sqRoots ℓ).getD ((x ^ 3 + 31629376) % ℓ) []).all fun y => mulN ℓ (some (x, y)) p != target

theorem notInPE6_spec (h2 : ℓ ≠ 2) {p : ℕ} {target : Option (ℕ × ℕ)}
    (hc : notInPE6 ℓ p target = true) (X : (curve (31629376 : ZMod ℓ)).toAffine.Point) :
    coords (p • X) ≠ target := by
  rw [coords_nsmul h2 rfl]
  rw [notInPE6, Bool.and_eq_true, bne_iff_ne] at hc
  rcases hX : coords X with _ | ⟨x, y⟩
  · rw [mulN_none]; exact hc.1.symm
  · obtain ⟨hx, hy, he⟩ := coords_spec6 hX
    have := List.all_eq_true.mp (List.all_eq_true.mp hc.2 x (List.mem_range.mpr hx)) y
      (mem_sqRoots hy he)
    exact bne_iff_ne.mp this

variable (ℓ) in
/-- Every point of `E₆(𝔽_ℓ)` is killed by `e`. -/
def killedBy6 (e : ℕ) : Bool :=
  (List.range ℓ).all fun x =>
    ((sqRoots ℓ).getD ((x ^ 3 + 31629376) % ℓ) []).all fun y => mulN ℓ (some (x, y)) e == none

theorem killedBy6_spec (h2 : ℓ ≠ 2) {e : ℕ} (hc : killedBy6 ℓ e = true)
    (X : (curve (31629376 : ZMod ℓ)).toAffine.Point) : e • X = 0 := by
  apply eq_zero_of_coords
  rw [coords_nsmul h2 rfl]
  rcases hX : coords X with _ | ⟨x, y⟩
  · exact mulN_none ℓ e
  · obtain ⟨hx, hy, he⟩ := coords_spec6 hX
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hc x (List.mem_range.mpr hx)) y
      (mem_sqRoots hy he))

end Finite

/- ## Reduction of `P₁`, `P₂`, `T` -/

section Reduce

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem good6 (ℓ : ℕ) [Fact ℓ.Prime] (h2 : (2 : ZMod ℓ) ≠ 0) (h3 : (3 : ZMod ℓ) ≠ 0)
    (hD : (31629376 : ZMod ℓ) ≠ 0) : Good ℓ (31629376 : ℚ) (31629376 : ZMod ℓ) :=
  ⟨intg_ofNat 31629376, by simp, h2, h3, hD⟩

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

variable (g : Good ℓ (31629376 : ℚ) (31629376 : ZMod ℓ))

theorem red_P1 {rx ry : ℕ} (hrx : rx < ℓ) (hry : ry < ℓ) (cx : (rx : ZMod ℓ) = -148)
    (cy : (ry : ZMod ℓ) = 5328) : coords (redHom g P1) = some (rx, ry) := by
  unfold P1
  exact red_pt g _ (nx := -148) (ny := 5328) (dx := 1) (dy := 1) (by norm_num) (by norm_num)
    (by simp) (by simp) hrx hry (by simp [cx]) (by simp [cy])

theorem red_P2 (h5 : (5 : ZMod ℓ) ≠ 0) {rx ry : ℕ} (hrx : rx < ℓ) (hry : ry < ℓ)
    (cx : (rx : ZMod ℓ) * 2025 = -588596) (cy : (ry : ZMod ℓ) * 91125 = 242335792) :
    coords (redHom g P2) = some (rx, ry) := by
  have h3 := g.three
  unfold P2
  exact red_pt g _ (nx := -588596) (ny := 242335792) (dx := 2025) (dy := 91125) (by norm_num)
    (by norm_num)
    (by rw [show ((2025 : ℕ) : ZMod ℓ) = 3 ^ 4 * 5 ^ 2 by norm_num]
        exact mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ h5))
    (by rw [show ((91125 : ℕ) : ZMod ℓ) = 3 ^ 6 * 5 ^ 3 by norm_num]
        exact mul_ne_zero (pow_ne_zero _ h3) (pow_ne_zero _ h5))
    hrx hry (by push_cast; exact cx) (by push_cast; exact cy)

theorem red_T6 {ry : ℕ} (hl : 0 < ℓ) (hry : ry < ℓ) (cy : (ry : ZMod ℓ) = 5624) :
    coords (redHom g T6) = some (0, ry) := by
  unfold T6
  exact red_pt g _ (nx := 0) (ny := 5624) (dx := 1) (dy := 1) (by norm_num) (by norm_num)
    (by simp) (by simp) hl hry (by simp) (by simp [cy])

end Reduce

/-- At 5 the point `P₂` reduces to `0`: its abscissa has denominator `2025 = 3⁴·5²`. -/
theorem red_P2_five (g : Good 5 (31629376 : ℚ) (31629376 : ZMod 5)) :
    coords (redHom g P2) = none := by
  unfold P2
  rw [red_inf g _ (by
    intro hi
    have e : ((-588596 / 2025 : ℚ)).den = 2025 := by norm_num
    rw [ExclusiveDiagonalReduction.Intg, e] at hi
    exact hi ((ZMod.natCast_eq_zero_iff _ _).mpr (by norm_num)))]
  rfl

/- ## Classes `i • P₁ + j • P₂ + t • T` modulo `ℓ` -/

/-- The class `i • P₁ + j • P₂ + t • T` on residues. -/
def cls (ℓ : ℕ) (g1 g2 g3 : Option (ℕ × ℕ)) (i j t : ℕ) : Option (ℕ × ℕ) :=
  addN ℓ (addN ℓ (mulN ℓ g1 i) (mulN ℓ g2 j)) (mulN ℓ g3 t)

/-- A reduction map sends `P₁, P₂, T` to the residues `g₁, g₂, g₃`. -/
def ResAt (ℓ : ℕ) [Fact ℓ.Prime] (red : E6.Point →+ (curve (31629376 : ZMod ℓ)).toAffine.Point)
    (g1 g2 g3 : Option (ℕ × ℕ)) : Prop :=
  coords (red P1) = g1 ∧ coords (red P2) = g2 ∧ coords (red T6) = g3

section Classes

variable {ℓ : ℕ} [Fact ℓ.Prime] {red : E6.Point →+ (curve (31629376 : ZMod ℓ)).toAffine.Point}
  {g1 g2 g3 : Option (ℕ × ℕ)}

theorem coords_cls (h2 : ℓ ≠ 2) (hr : ResAt ℓ red g1 g2 g3) (i j t : ℕ) :
    coords (i • red P1 + j • red P2 + t • red T6) = cls ℓ g1 g2 g3 i j t := by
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
theorem class_in_pE6 (h2 : ℓ ≠ 2) (hr : ResAt ℓ red g1 g2 g3) {p : ℕ} (hp : 0 < p)
    {Q' : E6.Point} {i j : ℤ} {t : ℕ} (h : p • Q' = i • P1 + j • P2 + t • T6) :
    ∃ X : (curve (31629376 : ZMod ℓ)).toAffine.Point,
      coords (p • X) = cls ℓ g1 g2 g3 (i % p).toNat (j % p).toNat (t % 3) := by
  refine ⟨red Q' - (i / p) • red P1 - (j / p) • red P2, ?_⟩
  have e := congrArg red h
  rw [map_nsmul, map_add, map_add, map_zsmul, map_zsmul, map_nsmul] at e
  have h3 : (3 : ℕ) • red T6 = 0 := by rw [← map_nsmul, three_T6, map_zero]
  have key : p • (red Q' - (i / p) • red P1 - (j / p) • red P2) =
      (i % p).toNat • red P1 + (j % p).toNat • red P2 + (t % 3) • red T6 := by
    rw [nsmul_sub, nsmul_sub, e, split_zsmul hp i (red P1), split_zsmul hp j (red P2),
      ← nsmul_mod3 h3]
    abel
  rw [key, coords_cls h2 hr]

/-- The reduction of `i • P₁ + j • P₂ + t • T` through periods `N₁, N₂, 3`. -/
theorem red_decomp6 (h2 : ℓ ≠ 2) (hr : ResAt ℓ red g1 g2 g3) {N1 N2 : ℕ} (hN1 : 0 < N1)
    (hN2 : 0 < N2) (hP : mulN ℓ g1 N1 = none ∧ mulN ℓ g2 N2 = none ∧ mulN ℓ g3 3 = none)
    (i j : ℤ) (t : ℕ) :
    coords (red (i • P1 + j • P2 + t • T6)) =
      cls ℓ g1 g2 g3 (i % (N1 : ℕ)).toNat (j % (N2 : ℕ)).toNat ((t : ℤ) % (3 : ℕ)).toNat := by
  have hr' := hr
  obtain ⟨e1, e2, e3⟩ := hr'
  have z1 : N1 • red P1 = 0 := eq_zero_of_coords (by rw [coords_nsmul h2 e1]; exact hP.1)
  have z2 : N2 • red P2 = 0 := eq_zero_of_coords (by rw [coords_nsmul h2 e2]; exact hP.2.1)
  have z3 : (3 : ℕ) • red T6 = 0 := eq_zero_of_coords (by rw [coords_nsmul h2 e3]; exact hP.2.2)
  rw [map_add, map_add, map_zsmul, map_zsmul, map_nsmul, zsmul_emod hN1 z1 i,
    zsmul_emod hN2 z2 j, nsmul_emod (by norm_num) z3 t]
  exact coords_cls h2 hr _ _ _

/-- Under a reduction killing everything by `e`, the reduction of a point is that of a
combination of `P₁, P₂, T`. -/
theorem red_of_coprime6 (h2 : ℓ ≠ 2) {e : ℕ} (hk : killedBy6 ℓ e = true) {Q : E6.Point}
    {m m' : ℕ} (hmm : m * m' % e = 1) {i j : ℤ} {t : ℕ} (hQ : m • Q = i • P1 + j • P2 + t • T6) :
    red Q = red (((m' : ℤ) * i) • P1 + ((m' : ℤ) * j) • P2 + (m' * t) • T6) := by
  have kill := killedBy6_spec h2 hk (red Q)
  have h1 : (m * m') • red Q = red Q := by
    conv_lhs => rw [← Nat.mod_add_div (m * m') e, hmm, add_nsmul, one_nsmul, mul_nsmul, kill,
      nsmul_zero, add_zero]
  have h2' : m' • (i • P1 + j • P2 + t • T6) =
      ((m' : ℤ) * i) • P1 + ((m' : ℤ) * j) • P2 + (m' * t) • T6 := by
    have e1 : m' • (i • P1) = ((m' : ℤ) * i) • P1 := by rw [← natCast_zsmul, smul_smul]
    have e2 : m' • (j • P2) = ((m' : ℤ) * j) • P2 := by rw [← natCast_zsmul, smul_smul]
    rw [nsmul_add, nsmul_add, e1, e2, smul_smul]
  rw [← h1, mul_nsmul, ← map_nsmul, hQ, ← map_nsmul, h2']

end Classes

/-- A point whose `p`-multiple (`p = 2, 3`) is a trivial class lies in `ℤP₁ + ℤP₂ + ℕT`. -/
theorem sat_trivial6 {p : ℕ} (h23 : p = 2 ∨ p = 3) {Q' : E6.Point} {i j : ℤ} {t : ℕ}
    (h : p • Q' = i • P1 + j • P2 + t • T6) (hi : i % p = 0) (hj : j % p = 0)
    (ht : p ≠ 3 ∨ t % 3 = 0) : ∃ i' j' : ℤ, ∃ t' : ℕ, Q' = i' • P1 + j' • P2 + t' • T6 := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, t • T6 = p • (s • T6) := by
    rcases ht with h3 | h3
    · have hp2 : p = 2 := by rcases h23 with h | h; exact h; exact absurd h h3
      subst hp2
      refine ⟨2 * t, ?_⟩
      rw [smul_smul, nsmul_mod3 three_T6 t, nsmul_mod3 three_T6 (2 * (2 * t))]
      congr 1
      omega
    · exact ⟨0, by rw [nsmul_mod3 three_T6, h3, zero_nsmul, nsmul_zero]⟩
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
  set R := Q' - ((i / p) • P1 + (j / p) • P2 + s • T6)
  have hR : p • R = 0 := by
    rw [nsmul_sub, h, nsmul_add, nsmul_add, ← hs, hpi, hpj, sub_self]
  obtain ⟨u, hu⟩ := torsion23 h23 hR
  refine ⟨i / p, j / p, s + u, ?_⟩
  rw [add_nsmul, ← add_assoc, ← hu]
  simp only [R]
  abel

/-- Reductions of points from residue solutions `37s³ + r³ = 38` whose row ratio `[38 : 37s³]`
lies in `U`, together with `0` when `0 ∈ U`. A row point `(−148AB/C², 10952A³/C³ − 5624)` with
`s = A/C`, `r = B/C` reduces into this set. -/
def allowed6 (ℓ : ℕ) (U : List ℕ) : List (Option (ℕ × ℕ)) :=
  (if U.contains 0 then [none] else []) ++
    (List.range ℓ).flatMap fun s => (List.range ℓ).filterMap fun r =>
      if (37 * s ^ 3 + r ^ 3) % ℓ = 38 % ℓ ∧
          U.contains (ExclusiveDiagonalMW.projN ℓ 38 (37 * s ^ 3)) = true then
        some (some ((ℓ - 148 * s * r % ℓ) % ℓ, (10952 * s ^ 3 + (ℓ - 5624 % ℓ)) % ℓ)) else none

end OMA.SemiMagicCubes.ExclusiveDiagonal1406Curve

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Curve.tors3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Curve.red_P2_five
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Curve.class_in_pE6
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal1406Curve.sat_trivial6
