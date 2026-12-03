import FourOffsetCurve

/-!
# The 84-control: finite certificates at 7 and 89 and the Mordell–Weil sieve

`E : Y² = X³ + 9X² − 36X + 36` and `φ₁(t, s) = (6mt/(t+m)², 3s/(2(t+m)³))` over `K = ℚ(m)`,
`m³ = 3/4` (`FourOffsetCurve.phi1_on`).  `R = φ₁(1, 11)`, `T = (0, 6)` (order 3).

Kernel-checked here, over Mathlib's group `E(F_p)` of `WeierstrassCurve.Affine.Point`:

* `E7_three_torsion`: every point of `E(F₇)` is killed by `3`.
* `E89_order`: every point of `E(F₈₉)` is killed by `99`; `R89_33`: `33 • R̄ ≠ 0` for the
  reduction `R̄ = (32, 62)` of `R` at the prime `(89, ∛6 − 19)` (`R89_link`).
* `sieve_core`: for any group `Λ = ℤ g + ℤ T` with `3 T = 0` and homomorphisms `red₇`, `red₈₉`
  with `red₇ R = 0`, `red₇ T = (0, 6)`, `red₈₉ R = R̄`: the index of `R` is prime to `3`, and every
  `red₇ x` lies in `{0, ±(0, 6)}`.
* `extra_disk_link`: the reduced formula sends the four extra disks to `(2, 1)` or `(2, 6)`.
* `saturation`, `sieve_core`, `red_point`, `C7_points`, `omega7_zero`, `phi1_base`: see
  `four_offset_curve.md`.
* `no_extra_points`: from `SieveInputs` (rank ≤ 1 with torsion `⟨T⟩`, trace-zero membership,
  reduction homomorphisms and their compatibility with the explicit formulas), the four extra
  disks mod 7 contain no rational point.  The six known disks are `FourOffsetColeman`.
-/

namespace OMA.SemiMagicCubes.FourOffsetSieve

open WeierstrassCurve.Affine ShapeTranslate

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact89 : Fact (Nat.Prime 89) := ⟨by norm_num⟩

/-- `E` reduced at a prime above 7. -/
def E7 : WeierstrassCurve (ZMod 7) := ⟨0, 9, 0, -36, 36⟩
/-- `E` reduced at a prime above 89. -/
def E89 : WeierstrassCurve (ZMod 89) := ⟨0, 9, 0, -36, 36⟩

theorem E7_disc : E7.Δ ≠ 0 := by decide +kernel
theorem E89_disc : E89.Δ ≠ 0 := by decide +kernel

/-- Explicit nonsingularity predicate (the form of `nonsingular_iff'`, `equation_iff'`). -/
def NS {p : ℕ} (x y : ZMod p) : Prop :=
  y ^ 2 + 0 * x * y + 0 * y - (x ^ 3 + 9 * x ^ 2 + -36 * x + 36) = 0 ∧
    (0 * y - (3 * x ^ 2 + 2 * 9 * x + -36) ≠ 0 ∨ 2 * y + 0 * x + 0 ≠ 0)

instance {p : ℕ} (x y : ZMod p) : Decidable (NS x y) := by unfold NS; infer_instance

theorem ns7_iff (x y : ZMod 7) : E7.toAffine.Nonsingular x y ↔ NS x y := by
  rw [nonsingular_iff', equation_iff']; rfl

theorem ns89_iff (x y : ZMod 89) : E89.toAffine.Nonsingular x y ↔ NS x y := by
  rw [nonsingular_iff', equation_iff']; rfl

/-- `T = (0, 6)` mod 7. -/
def T7 : E7.toAffine.Point := .some 0 6 ((ns7_iff _ _).mpr (by decide))
/-- The two images `(2, 1)`, `(2, 6)` of the extra disks. -/
def A21 : E7.toAffine.Point := .some 2 1 ((ns7_iff _ _).mpr (by decide))
def A26 : E7.toAffine.Point := .some 2 6 ((ns7_iff _ _).mpr (by decide))
/-- The reduction of `R = φ₁(1, 11)` at the prime above 89. -/
def R89 : E89.toAffine.Point := .some 32 62 ((ns89_iff _ _).mpr (by decide))

/-- Every point of `E(F₇)` is 3-torsion (`E(F₇) ≅ (ℤ/3)²`). -/
theorem E7_three_torsion : ∀ P : E7.toAffine.Point, 3 • P = 0 := by
  have key : ∀ x y : ZMod 7, ∀ h : NS x y,
      3 • (Point.some x y ((ns7_iff x y).mpr h) : E7.toAffine.Point) = 0 := by
    decide +kernel
  rintro (_ | ⟨x, y, h⟩)
  · exact nsmul_zero 3
  · exact key x y ((ns7_iff x y).mp h)

/-- Every point of `E(F₈₉)` is killed by `99 = #E(F₈₉)`. -/
theorem E89_order : ∀ P : E89.toAffine.Point, 99 • P = 0 := by
  have key : ∀ x y : ZMod 89, ∀ h : NS x y,
      99 • (Point.some x y ((ns89_iff x y).mpr h) : E89.toAffine.Point) = 0 := by
    decide +kernel
  rintro (_ | ⟨x, y, h⟩)
  · exact nsmul_zero 99
  · exact key x y ((ns89_iff x y).mp h)

theorem R89_33 : 33 • R89 ≠ 0 := by decide +kernel

theorem T7_cases : -T7 ≠ T7 ∧ A21 ≠ 0 ∧ A21 ≠ T7 ∧ A21 ≠ -T7 ∧ A26 ≠ 0 ∧ A26 ≠ T7 ∧
    A26 ≠ -T7 := by decide +kernel

/-- `T` reduced at the prime above 89. -/
def T89 : E89.toAffine.Point := .some 0 6 ((ns89_iff _ _).mpr (by decide))

theorem T89_three : 3 • T89 = 0 := by decide +kernel

/-- Reduction data.  At `𝔭₇ = (7, ∛6 − 5)`: `m ≡ 6`, so `1 + m ≡ 0` and `R̄ = O`.
At `𝔭₈₉ = (89, ∛6 − 19)`: `m ≡ 54` and `R̄ = (32, 62)`. -/
theorem red_link : (5 : ZMod 7) ^ 3 = 6 ∧ (6 : ZMod 7) = 5 / 2 ∧ (1 : ZMod 7) + 6 = 0 ∧
    (19 : ZMod 89) ^ 3 = 6 ∧ (54 : ZMod 89) = 19 / 2 ∧
    6 * 54 * 1 / (1 + 54) ^ 2 = (32 : ZMod 89) ∧ 3 * 11 / (2 * (1 + 54) ^ 3) = (62 : ZMod 89) := by
  decide +kernel

/-- Coordinates of a point (`none` at infinity). -/
def xy {p : ℕ} {W : WeierstrassCurve (ZMod p)} : W.toAffine.Point → Option (ZMod p × ZMod p)
  | .zero => none
  | .some x y _ => some (x, y)

theorem xy_T7 : xy T7 = some (0, 6) ∧ xy (-T7) = some (0, 1) := by decide +kernel

/-! ### The abstract sieve -/

theorem zsmul_mod_three {G : Type*} [AddCommGroup G] {u : G} (h3 : 3 • u = 0) (a : ℤ) :
    a • u = (a % 3) • u := by
  have e : a = a % 3 + (a / 3) * 3 := by omega
  have h3' : (3 : ℤ) • u = 0 := by rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, natCast_zsmul, h3]
  conv_lhs => rw [e]
  rw [add_zsmul, ← smul_smul, h3', zsmul_zero, add_zero]

/-- In a group of exponent 3, `a • u ∈ ⟨w⟩` with `3 ∤ a` gives `u ∈ ⟨w⟩`. -/
theorem three_span {G : Type*} [AddCommGroup G] (h3 : ∀ x : G, 3 • x = 0) {a : ℤ}
    (ha : ¬ (3 : ℤ) ∣ a) {u w : G} (h : a • u ∈ AddSubgroup.zmultiples w) :
    u ∈ AddSubgroup.zmultiples w := by
  rw [zsmul_mod_three (h3 u)] at h
  have h0 : 0 ≤ a % 3 := Int.emod_nonneg a (by norm_num)
  have h1 : a % 3 < 3 := Int.emod_lt_of_pos a (by norm_num)
  have hne : a % 3 ≠ 0 := fun e => ha (Int.dvd_of_emod_eq_zero e)
  have hu : u = (-1 : ℤ) • ((2 : ℤ) • u) := by
    rw [smul_smul, show (-1 : ℤ) * 2 = 1 + (-1) * 3 by norm_num, add_zsmul, one_zsmul, mul_zsmul,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, natCast_zsmul, h3, zsmul_zero, add_zero]
  interval_cases hm : a % 3
  · exact absurd rfl hne
  · simpa using h
  · rw [hu]; exact AddSubgroup.zsmul_mem _ h _

/-- `⟨T̄⟩ = {O, T̄, −T̄}` at 7. -/
theorem zmultiples_T7 {x : E7.toAffine.Point} (h : x ∈ AddSubgroup.zmultiples T7) :
    x = 0 ∨ x = T7 ∨ x = -T7 := by
  obtain ⟨k, rfl⟩ := h
  show k • T7 = 0 ∨ k • T7 = T7 ∨ k • T7 = -T7
  rw [zsmul_mod_three (E7_three_torsion T7)]
  have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
  have h1 : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
  interval_cases k % 3
  · left; exact zero_zsmul _
  · right; left; exact one_zsmul _
  · right; right
    have h3 := E7_three_torsion T7
    rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul] at h3
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, natCast_zsmul]
    exact eq_neg_of_add_eq_zero_left h3

/-- **3-saturation modulo torsion.**  If `R = 3y + bT` in a group `Λ` mapping to `E(F₈₉)` with
`R ↦ (32, 62)` and `T ↦ (0, 6)`, then `33 • (32, 62) = 0`, contradicting `R89_33`. -/
theorem saturation {Λ : Type*} [AddCommGroup Λ] (red89 : Λ →+ E89.toAffine.Point) {R T y : Λ}
    {b : ℤ} (hR : red89 R = R89) (hT : red89 T = T89) (h : R = (3 : ℤ) • y + b • T) : False := by
  apply R89_33
  have e := congrArg red89 h
  rw [map_add, map_zsmul, map_zsmul, hR, hT, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
    natCast_zsmul] at e
  have h33 : 33 • T89 = 0 := by
    rw [show (33 : ℕ) = 11 * 3 by rfl, ← smul_smul, T89_three, nsmul_zero]
  rw [e, nsmul_add, smul_smul, show (33 : ℕ) * 3 = 99 by rfl, E89_order, zero_add,
    smul_comm, h33, zsmul_zero]

/-- **The sieve at 7.**  `Λ = ℤg + ℤT`; reductions at `𝔭₇` and `𝔭₈₉` with the values above.
Then every element of `Λ` reduces at `𝔭₇` into `{O, ±(0, 6)}`. -/
theorem sieve_core {Λ : Type*} [AddCommGroup Λ] (red7 : Λ →+ E7.toAffine.Point)
    (red89 : Λ →+ E89.toAffine.Point) {g T R : Λ}
    (gen : ∀ x : Λ, ∃ a b : ℤ, x = a • g + b • T) (h7R : red7 R = 0) (h7T : red7 T = T7)
    (h89R : red89 R = R89) (h89T : red89 T = T89) (x : Λ) :
    red7 x = 0 ∨ red7 x = T7 ∨ red7 x = -T7 := by
  obtain ⟨a, b, hab⟩ := gen R
  have ha : ¬ (3 : ℤ) ∣ a := by
    rintro ⟨c, rfl⟩
    exact saturation red89 h89R h89T (y := c • g) (b := b) (by rw [hab, smul_smul])
  have hg : red7 g ∈ AddSubgroup.zmultiples T7 := by
    apply three_span E7_three_torsion ha
    have e := congrArg red7 hab
    rw [map_add, map_zsmul, map_zsmul, h7R, h7T] at e
    have : a • red7 g = (-b) • T7 := by rw [neg_zsmul]; exact eq_neg_of_add_eq_zero_left e.symm
    rw [this]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples T7) _
  obtain ⟨c, d, rfl⟩ := gen x
  apply zmultiples_T7
  rw [map_add, map_zsmul, map_zsmul, h7T]
  exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hg _)
    (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples T7) _)

/-- `φ₁(0, 3) = (0, 6) = T` for every `m` with `m³ = 3/4`: the constant value of the trace map
`Σ_σ φ₁^σ` is `3T = O`. -/
theorem phi1_base {K : Type*} [Field K] [CharZero K] {m : K} (hm : m ^ 3 = 3 / 4) :
    6 * m * 0 / (0 + m) ^ 2 = 0 ∧ 3 * 3 / (2 * (0 + m) ^ 3) = 6 := by
  refine ⟨by simp, ?_⟩
  rw [zero_add, hm]
  norm_num

/-! ### Rational points of `C` reduced at 7 -/

/-- Reduction of a 7-integral rational. -/
def redQ (q : ℚ) : ZMod 7 := (q.num : ZMod 7) / (q.den : ZMod 7)

/-- A rational point with `7 ∤ den t` has `7 ∤ den s`, and reduces to a point of `C(F₇)`. -/
theorem red_point {t s : ℚ} (h : s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9) (ht : ¬ 7 ∣ t.den) :
    ¬ 7 ∣ s.den ∧ redQ s ^ 2 = 16 * redQ t ^ 6 + 96 * redQ t ^ 3 + 9 := by
  have ha := Rat.mul_den_eq_num t
  have hb := Rat.mul_den_eq_num s
  have key : (s.num : ℚ) ^ 2 * (t.den : ℚ) ^ 6 =
      (s.den : ℚ) ^ 2 * (16 * (t.num : ℚ) ^ 6 + 96 * (t.num : ℚ) ^ 3 * (t.den : ℚ) ^ 3 +
        9 * (t.den : ℚ) ^ 6) := by
    rw [← ha, ← hb]; linear_combination ((s.den : ℚ) ^ 2 * (t.den : ℚ) ^ 6) * h
  have keyZ : s.num ^ 2 * (t.den : ℤ) ^ 6 = (s.den : ℤ) ^ 2 * (16 * t.num ^ 6 +
      96 * t.num ^ 3 * (t.den : ℤ) ^ 3 + 9 * (t.den : ℤ) ^ 6) := by exact_mod_cast key
  have k7 := congrArg (Int.cast : ℤ → ZMod 7) keyZ
  push_cast at k7
  have hd : (t.den : ZMod 7) ≠ 0 := fun e => ht ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have he : (s.den : ZMod 7) ≠ 0 := by
    intro e0
    rw [e0] at k7
    have hb0 : (s.num : ZMod 7) = 0 := by
      have : (s.num : ZMod 7) ^ 2 * (t.den : ZMod 7) ^ 6 = 0 := by rw [k7]; ring
      rcases mul_eq_zero.mp this with h1 | h1
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      · exact absurd (pow_eq_zero_iff (n := 6) (by norm_num) |>.mp h1) hd
    have h1 : 7 ∣ s.num.natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hb0)
    have h2 : 7 ∣ s.den := (ZMod.natCast_eq_zero_iff _ _).mp e0
    have := Nat.eq_one_of_dvd_coprimes s.reduced h1 h2
    norm_num at this
  refine ⟨fun e => he ((ZMod.natCast_eq_zero_iff _ _).mpr e), ?_⟩
  unfold redQ
  field_simp
  linear_combination k7

/-- `C(F₇)`: eight affine points, no Weierstrass point, leading coefficient a non-zero square
(two rational points at infinity); the disks of the known points `(0, ±3)`, `(1, ±11)` are
`t = 0, 1`, and the four extra disks are `t = 2, 4`. -/
theorem C7_points : (∀ t : ZMod 7, 16 * t ^ 6 + 96 * t ^ 3 + 9 ≠ 0) ∧ (16 : ZMod 7) = 4 ^ 2 ∧
    (∀ t s : ZMod 7, s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9 ↔
      (t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 4) ∧ (s = 3 ∨ s = 4)) ∧
    ((3 : ZMod 7) = -3 + 6 ∧ (11 : ZMod 7) = 4) := by decide +kernel

/-- The normalized Coleman differential `(t + 4) dt/s` vanishes mod 7 only at `t = 3`, where
`C(F₇)` has no point. -/
theorem omega7_zero : (∀ t : ZMod 7, t + 4 = 0 ↔ t = 3) ∧
    ∀ s : ZMod 7, s ^ 2 ≠ 16 * 3 ^ 6 + 96 * 3 ^ 3 + 9 := by decide +kernel

/-- The reduced map sends the four extra disks to `(2, 1)` and `(2, 6)`. -/
theorem extra_disk_link : ∀ t s : ZMod 7, (t = 2 ∨ t = 4) →
    s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9 → t + 6 ≠ 0 ∧
      (some (6 * 6 * t / (t + 6) ^ 2, 3 * s / (2 * (t + 6) ^ 3)) = some ((2 : ZMod 7), (1 : ZMod 7)) ∨
        some (6 * 6 * t / (t + 6) ^ 2, 3 * s / (2 * (t + 6) ^ 3)) = some ((2 : ZMod 7), (6 : ZMod 7))) := by
  decide +kernel

/-! ### The interface -/

/-- The global inputs of the sieve (G1–G3), each a standard theorem plus a computation
documented in `four_offset_curve.md`.  `Λ` is the trace-zero subgroup of `E(ℚ(∛6))`. -/
structure SieveInputs where
  /-- the trace-zero subgroup of `E(ℚ(∛6))` -/
  Λ : Type
  [grp : AddCommGroup Λ]
  /-- `R = φ₁(1, 11)` and `T = (0, 6)` -/
  R : Λ
  T : Λ
  /-- (rank) Mordell–Weil, `rank Λ ≤ 1` and `Λ_tors ⊆ ⟨T⟩`: some `g` generates with `T` -/
  g : Λ
  gen : ∀ x : Λ, ∃ a b : ℤ, x = a • g + b • T
  /-- (good reduction) reduction homomorphisms at `𝔭₇ = (7, ∛6 − 5)` and `𝔭₈₉ = (89, ∛6 − 19)` -/
  red7 : Λ →+ E7.toAffine.Point
  red89 : Λ →+ E89.toAffine.Point
  red7_R : red7 R = 0
  red7_T : red7 T = T7
  red89_R : red89 R = R89
  red89_T : red89 T = T89
  /-- (trace zero) `φ₁` on rational points of `C` lands in `Λ` -/
  pt : ℚ → ℚ → Λ
  /-- (good reduction) `φ₁` commutes with reduction at `𝔭₇` where `t + m` is a unit -/
  pt_red : ∀ t s : ℚ, s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9 → ¬ 7 ∣ t.den → redQ t + 6 ≠ 0 →
    xy (red7 (pt t s)) = some (6 * 6 * redQ t / (redQ t + 6) ^ 2,
      3 * redQ s / (2 * (redQ t + 6) ^ 3))

attribute [instance] SieveInputs.grp

/-- The four extra disks contain no rational point. -/
theorem no_extra_points (I : SieveInputs) {t s : ℚ} (h : s ^ 2 = 16 * t ^ 6 + 96 * t ^ 3 + 9)
    (ht : ¬ 7 ∣ t.den) (hd : redQ t = 2 ∨ redQ t = 4) : False := by
  obtain ⟨-, hred⟩ := red_point h ht
  obtain ⟨h6, hval⟩ := extra_disk_link _ _ hd hred
  have e := I.pt_red t s h ht h6
  have hs := sieve_core I.red7 I.red89 I.gen I.red7_R I.red7_T I.red89_R I.red89_T (I.pt t s)
  rcases hs with h0 | h0 | h0 <;> rw [h0] at e <;>
    rcases hval with hv | hv <;> rw [hv] at e <;> exact absurd e (by decide +kernel)

/-- The integral model `Y² = X³ + 9X² − 36X + 36` has discriminant `−2⁸·3⁶·5`. -/
theorem E_disc : (⟨0, 9, 0, -36, 36⟩ : WeierstrassCurve ℚ).Δ = -933120 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

#print axioms E7_three_torsion
#print axioms E89_order
#print axioms R89_33
#print axioms E7_disc
#print axioms E89_disc
#print axioms T89_three
#print axioms red_link
#print axioms xy_T7
#print axioms T7_cases
#print axioms three_span
#print axioms zmultiples_T7
#print axioms saturation
#print axioms sieve_core
#print axioms red_point
#print axioms C7_points
#print axioms omega7_zero
#print axioms extra_disk_link
#print axioms no_extra_points
#print axioms E_disc
#print axioms phi1_base

end OMA.SemiMagicCubes.FourOffsetSieve
