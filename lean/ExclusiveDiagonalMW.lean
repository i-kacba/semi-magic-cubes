import Mathlib

/-! # A Mordell–Weil sieve for the diagonal class `(7,1,8)`

A third scale-133 row in the class `(7,1,8)` gives `7P₀³ + P₁³ = 8P₂³` and the rational point
`Q = (-7P₀P₁/P₂², 49P₀³/P₂³ - 28)` on `E : y² = x³ + 784` (Cremona 441b1). Two results:

* `not_781`: if `E(ℚ) = ℤG + ℕT` with `G = (-7, 21)` and `T = (0, 28)` (`Gen`), and reduction
  modulo 5 and 163 is a homomorphism with the standard coordinate formula (`ReductionHom`), then
  no such row exists.
* `not_781_of_rank`: the same, from weaker hypotheses. `Gen` is replaced by rank at most one
  (`FiniteIndex`: every point has a positive multiple in `ℤG + ℕT`) and torsion `⟨T⟩`
  (`TorsionT`). It also needs `ReductionHom` at 5, 17, 43 and 163. Saturation at 2, 3 and 13
  (`gen_coprime`) is certified here.

Everything else is kernel-checked:
* `coords_add` matches the computable mod-`ℓ` law `addN` with Mathlib's group law on
  `E(ZMod ℓ)`;
* the multiples tables (`periods`) and the residue rows (`rowU5`, `rowU163`);
* membership of the row's point in the allowed set (`row_u`, `Q_mem`);
* the sieve (`sieve781`) and the saturation certificates (`cert2`, `cert3`, `cert13`).
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalMW

open WeierstrassCurve

/-- The curve `y² = x³ + D`. -/
def curve {R : Type*} [CommRing R] (D : R) : WeierstrassCurve R := ⟨0, 0, 0, 0, D⟩

@[simp] theorem curve_a₁ {R : Type*} [CommRing R] (D : R) : (curve D).a₁ = 0 := rfl
@[simp] theorem curve_a₂ {R : Type*} [CommRing R] (D : R) : (curve D).a₂ = 0 := rfl
@[simp] theorem curve_a₃ {R : Type*} [CommRing R] (D : R) : (curve D).a₃ = 0 := rfl
@[simp] theorem curve_a₄ {R : Type*} [CommRing R] (D : R) : (curve D).a₄ = 0 := rfl
@[simp] theorem curve_a₆ {R : Type*} [CommRing R] (D : R) : (curve D).a₆ = D := rfl

/-- Inverse modulo a prime `ℓ`, by Fermat (`0` for `0`). -/
def inv (ℓ a : ℕ) : ℕ := a ^ (ℓ - 2) % ℓ

/-- The chord-tangent law of `y² = x³ + D` on residues `< ℓ`, following Mathlib's formulas. -/
def addN (ℓ : ℕ) : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none, Q => Q
  | some P, none => some P
  | some (x₁, y₁), some (x₂, y₂) =>
    if x₁ = x₂ ∧ y₁ = (ℓ - y₂) % ℓ then none else
      some (((if x₁ = x₂ then 3 * x₁ ^ 2 * inv ℓ (2 * y₁) % ℓ
          else (y₁ + (ℓ - y₂)) * inv ℓ (x₁ + (ℓ - x₂)) % ℓ) ^ 2 + (ℓ - x₁) + (ℓ - x₂)) % ℓ,
        (ℓ - ((if x₁ = x₂ then 3 * x₁ ^ 2 * inv ℓ (2 * y₁) % ℓ
          else (y₁ + (ℓ - y₂)) * inv ℓ (x₁ + (ℓ - x₂)) % ℓ) *
          ((((if x₁ = x₂ then 3 * x₁ ^ 2 * inv ℓ (2 * y₁) % ℓ
            else (y₁ + (ℓ - y₂)) * inv ℓ (x₁ + (ℓ - x₂)) % ℓ) ^ 2 + (ℓ - x₁) + (ℓ - x₂)) % ℓ) +
            (ℓ - x₁)) + y₁) % ℓ) % ℓ)

def negN (ℓ : ℕ) : Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none => none
  | some (x, y) => some (x, (ℓ - y) % ℓ)

section Finite

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- Coordinates of a point over `ZMod ℓ` as natural numbers below `ℓ`. -/
def coords {D : ZMod ℓ} : (curve D).toAffine.Point → Option (ℕ × ℕ)
  | .zero => none
  | .some x y _ => some (x.val, y.val)

theorem pow_sub_two (h2 : ℓ ≠ 2) (a : ZMod ℓ) : a ^ (ℓ - 2) = a⁻¹ := by
  have h := hℓ.out.two_le
  by_cases ha : a = 0
  · subst ha
    rw [inv_zero, zero_pow (by omega)]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show ℓ - 2 + 1 = ℓ - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one ha

theorem cast_sub_val (a : ZMod ℓ) : ((ℓ - a.val : ℕ) : ZMod ℓ) = -a := by
  rw [Nat.cast_sub (ZMod.val_lt a).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]

theorem cast_sub_mod (z : ℕ) : ((ℓ - z % ℓ : ℕ) : ZMod ℓ) = -(z : ZMod ℓ) := by
  rw [Nat.cast_sub (Nat.mod_lt z hℓ.out.pos).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

theorem val_of_cast {n : ℕ} {z : ZMod ℓ} (hn : n < ℓ) (h : (n : ZMod ℓ) = z) : z.val = n := by
  rw [← h, ZMod.val_cast_of_lt hn]

theorem negY_curve {D : ZMod ℓ} (x y : ZMod ℓ) : (curve D).toAffine.negY x y = -y := by
  simp [Affine.negY, curve]

theorem coords_neg {D : ZMod ℓ} (P : (curve D).toAffine.Point) :
    coords (-P) = negN ℓ (coords P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [Affine.Point.neg_some]
    simp only [coords, negN, negY_curve, ZMod.neg_val']

theorem coords_add (h2 : ℓ ≠ 2) {D : ZMod ℓ} (P Q : (curve D).toAffine.Point) :
    coords (P + Q) = addN ℓ (coords P) (coords Q) := by
  have hpos : 0 < ℓ := hℓ.out.pos
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  · by_cases hc : x₁ = x₂ ∧ y₁ = (curve D).toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hc.1 hc.2]
      simp only [coords, addN]
      rw [if_pos ⟨congrArg ZMod.val hc.1, by rw [hc.2, negY_curve, ZMod.neg_val']⟩]
    · have hN : ¬ (x₁.val = x₂.val ∧ y₁.val = (ℓ - y₂.val) % ℓ) := fun h => hc
        ⟨ZMod.val_injective _ h.1, by
          rw [negY_curve]
          exact ZMod.val_injective _ (h.2.trans (ZMod.neg_val' y₂).symm)⟩
      rw [Affine.Point.add_some hc]
      simp only [coords, addN]
      rw [if_neg hN]
      -- the slope, as a natural number and in `ZMod ℓ`
      set sN : ℕ := if x₁.val = x₂.val then 3 * x₁.val ^ 2 * inv ℓ (2 * y₁.val) % ℓ
          else (y₁.val + (ℓ - y₂.val)) * inv ℓ (x₁.val + (ℓ - x₂.val)) % ℓ with hsN
      have hs : (sN : ZMod ℓ) = (curve D).toAffine.slope x₁ x₂ y₁ y₂ := by
        rw [hsN]
        split_ifs with hx
        · have hx' : x₁ = x₂ := ZMod.val_injective _ hx
          rw [Affine.slope_of_Y_ne hx' (fun h => hc ⟨hx', h⟩)]
          simp only [inv, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val,
            Nat.cast_ofNat, pow_sub_two h2, negY_curve]
          simp only [curve_a₁, curve_a₂, curve_a₄, mul_zero, zero_mul, add_zero, sub_zero]
          rw [div_eq_mul_inv]
          ring
        · have hx' : x₁ ≠ x₂ := fun h => hx (congrArg ZMod.val h)
          rw [Affine.slope_of_X_ne hx']
          simp only [inv, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_pow,
            cast_sub_val, ZMod.natCast_zmod_val, pow_sub_two h2]
          rw [div_eq_mul_inv]
          ring
      have hx3 : (((sN ^ 2 + (ℓ - x₁.val) + (ℓ - x₂.val)) % ℓ : ℕ) : ZMod ℓ) =
          (curve D).toAffine.addX x₁ x₂ (sN : ZMod ℓ) := by
        simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_pow, cast_sub_val, Affine.addX]
        simp [curve]
        ring
      have hy3 : (((ℓ - (sN * ((sN ^ 2 + (ℓ - x₁.val) + (ℓ - x₂.val)) % ℓ + (ℓ - x₁.val)) +
          y₁.val) % ℓ) % ℓ : ℕ) : ZMod ℓ) =
          (curve D).toAffine.addY x₁ x₂ y₁ (sN : ZMod ℓ) := by
        rw [ZMod.natCast_mod, cast_sub_mod]
        simp only [Affine.addY, Affine.negAddY, negY_curve, Nat.cast_add, Nat.cast_mul,
          cast_sub_val, ZMod.natCast_zmod_val]
        rw [← hx3]
        ring
      rw [← hs, val_of_cast (Nat.mod_lt _ hpos) hx3, val_of_cast (Nat.mod_lt _ hpos) hy3]


/-- `k`-fold sum of `g` under `addN`. -/
def mulN (ℓ : ℕ) (g : Option (ℕ × ℕ)) : ℕ → Option (ℕ × ℕ)
  | 0 => none
  | k + 1 => addN ℓ (mulN ℓ g k) g

theorem coords_nsmul (h2 : ℓ ≠ 2) {D : ZMod ℓ} {R : (curve D).toAffine.Point}
    {g : Option (ℕ × ℕ)} (hR : coords R = g) : ∀ k : ℕ, coords (k • R) = mulN ℓ g k
  | 0 => by rw [zero_nsmul]; rfl
  | k + 1 => by rw [succ_nsmul, coords_add h2, coords_nsmul h2 hR k, hR]; rfl

omit hℓ in
theorem eq_zero_of_coords {D : ZMod ℓ} {R : (curve D).toAffine.Point} (h : coords R = none) :
    R = 0 := by
  rcases R with _ | ⟨x, y, _⟩
  · rfl
  · simp [coords] at h

end Finite

theorem zsmul_emod {G : Type*} [AddCommGroup G] {x : G} {N : ℕ} (hN0 : 0 < N) (hN : N • x = 0)
    (n : ℤ) : n • x = (n % N).toNat • x := by
  have e := Int.emod_add_mul_ediv n N
  calc n • x = (n % N + N * (n / N)) • x := by rw [e]
    _ = (n % N) • x + (N * (n / N)) • x := add_zsmul _ _ _
    _ = (n % N) • x := by rw [mul_zsmul', natCast_zsmul, hN, zsmul_zero, add_zero]
    _ = ((n % N).toNat : ℤ) • x := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hN0.ne'))]
    _ = (n % N).toNat • x := natCast_zsmul _ _

theorem nsmul_emod {G : Type*} [AddCommGroup G] {x : G} {N : ℕ} (hN0 : 0 < N) (hN : N • x = 0)
    (t : ℕ) : t • x = ((t : ℤ) % N).toNat • x := by
  rw [← natCast_zsmul]
  exact zsmul_emod hN0 hN (t : ℤ)

/- ## The rational curve `E : y² = x³ + 784` -/

abbrev E := (curve (784 : ℚ)).toAffine

theorem E_Δ : (curve (784 : ℚ)).Δ ≠ 0 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆]
  norm_num

theorem E_nonsing {x y : ℚ} (h : y ^ 2 = x ^ 3 + 784) : E.Nonsingular x y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero E_Δ).mp (by
    rw [Affine.equation_iff]
    simp only [curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆]
    linear_combination h)

/-- The generator `G = (-7, 21)` and the 3-torsion point `T = (0, 28)`. -/
def G : E.Point := .some (-7) 21 (E_nonsing (by norm_num))
def T : E.Point := .some 0 28 (E_nonsing (by norm_num))

/-- Mordell–Weil generation: `E(ℚ) = ℤ·G + ℕ·T`. -/
def Gen : Prop := ∀ Q : E.Point, ∃ n : ℤ, ∃ t : ℕ, Q = n • G + t • T

/-- Reduction modulo `ℓ` is a homomorphism `E(ℚ) → E(𝔽_ℓ)` given by reducing coordinates of
points with `ℓ`-integral `x`, and sending the others to `0`. -/
def ReductionHom (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ red : E.Point →+ (curve (784 : ZMod ℓ)).toAffine.Point,
    (∀ (x y : ℚ) (h : E.Nonsingular x y), (x.den : ZMod ℓ) ≠ 0 →
      ∃ h' : (curve (784 : ZMod ℓ)).toAffine.Nonsingular (x : ZMod ℓ) (y : ZMod ℓ),
        red (.some x y h) = .some _ _ h') ∧
    (∀ (x y : ℚ) (h : E.Nonsingular x y), (x.den : ZMod ℓ) = 0 → red (.some x y h) = 0)

/- ## Reduction of `G`, `T` and of every point under generation -/

section Reduce

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The coordinate formula of a reduction map. -/
def Formula (red : E.Point →+ (curve (784 : ZMod ℓ)).toAffine.Point) : Prop :=
  (∀ (x y : ℚ) (h : E.Nonsingular x y), (x.den : ZMod ℓ) ≠ 0 →
      ∃ h' : (curve (784 : ZMod ℓ)).toAffine.Nonsingular (x : ZMod ℓ) (y : ZMod ℓ),
        red (.some x y h) = .some _ _ h') ∧
    (∀ (x y : ℚ) (h : E.Nonsingular x y), (x.den : ZMod ℓ) = 0 → red (.some x y h) = 0)

theorem red_some {red : E.Point →+ (curve (784 : ZMod ℓ)).toAffine.Point} (hf : Formula red)
    {x y : ℚ} (h : E.Nonsingular x y) (hx : (x.den : ZMod ℓ) ≠ 0) :
    coords (red (.some x y h)) = some ((x : ZMod ℓ).val, (y : ZMod ℓ).val) := by
  obtain ⟨h', e⟩ := hf.1 x y h hx
  rw [e]
  rfl

theorem red_G {red : E.Point →+ (curve (784 : ZMod ℓ)).toAffine.Point} (hf : Formula red) :
    coords (red G) = some ((-7 : ZMod ℓ).val, (21 : ZMod ℓ).val) := by
  rw [G, red_some hf _ (by simp)]
  push_cast
  rfl

theorem red_T {red : E.Point →+ (curve (784 : ZMod ℓ)).toAffine.Point} (hf : Formula red) :
    coords (red T) = some ((0 : ZMod ℓ).val, (28 : ZMod ℓ).val) := by
  rw [T, red_some hf _ (by simp)]
  push_cast
  rfl

/-- The reduction of `n • G + t • T`, with `n` modulo any common period `N` of the reduction of `G`. -/
theorem red_decomp (h2 : ℓ ≠ 2) {red : E.Point →+ (curve (784 : ZMod ℓ)).toAffine.Point}
    (hf : Formula red) {N : ℕ} (hN0 : 0 < N)
    (hNG : mulN ℓ (some ((-7 : ZMod ℓ).val, (21 : ZMod ℓ).val)) N = none)
    (hNT : mulN ℓ (some ((0 : ZMod ℓ).val, (28 : ZMod ℓ).val)) 3 = none) (n : ℤ) (t : ℕ) :
    coords (red (n • G + t • T)) =
      addN ℓ (mulN ℓ (some ((-7 : ZMod ℓ).val, (21 : ZMod ℓ).val)) (n % N).toNat)
        (mulN ℓ (some ((0 : ZMod ℓ).val, (28 : ZMod ℓ).val)) ((t : ℤ) % 3).toNat) := by
  have hG := red_G hf
  have hT := red_T hf
  have zG : N • red G = 0 := eq_zero_of_coords (by rw [coords_nsmul h2 hG]; exact hNG)
  have zT : 3 • red T = 0 := eq_zero_of_coords (by rw [coords_nsmul h2 hT]; exact hNT)
  rw [map_add, map_zsmul, map_nsmul, zsmul_emod hN0 zG n, nsmul_emod (by norm_num) zT t,
    coords_add h2, coords_nsmul h2 hG, coords_nsmul h2 hT]
  rfl

end Reduce

/- ## Ratios in `ℙ¹(𝔽_ℓ)` -/

/-- `[v : q] ∈ ℙ¹(𝔽_ℓ)`: `v/q` as a residue, or `ℓ` for `∞`. -/
def projN (ℓ v q : ℕ) : ℕ := if q % ℓ = 0 then ℓ else v * inv ℓ q % ℓ

theorem zmod_eq_zero_iff {ℓ : ℕ} (n : ℕ) : (n : ZMod ℓ) = 0 ↔ n % ℓ = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

theorem proj_cast {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) {v q : ℕ} (hq : q % ℓ ≠ 0) :
    ((projN ℓ v q : ℕ) : ZMod ℓ) = (v : ZMod ℓ) / q := by
  rw [projN, if_neg hq, inv, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow,
    pow_sub_two h2, div_eq_mul_inv]

theorem proj_eq {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) {v q v' q' : ℕ}
    (n1 : ¬ (v % ℓ = 0 ∧ q % ℓ = 0)) (n2 : ¬ (v' % ℓ = 0 ∧ q' % ℓ = 0))
    (hx : v * q' % ℓ = v' * q % ℓ) : projN ℓ v q = projN ℓ v' q' := by
  have hx' : (v : ZMod ℓ) * q' = v' * q := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']; exact hx
  by_cases hq : q % ℓ = 0
  · have hv : (v : ZMod ℓ) ≠ 0 := fun h => n1 ⟨(zmod_eq_zero_iff v).mp h, hq⟩
    have hq0 : (q : ZMod ℓ) = 0 := (zmod_eq_zero_iff q).mpr hq
    rw [hq0, mul_zero] at hx'
    have hq'0 : (q' : ZMod ℓ) = 0 := (mul_eq_zero.mp hx').resolve_left hv
    rw [projN, projN, if_pos hq, if_pos ((zmod_eq_zero_iff q').mp hq'0)]
  · have hq' : q' % ℓ ≠ 0 := by
      intro h
      have h0 : (q' : ZMod ℓ) = 0 := (zmod_eq_zero_iff q').mpr h
      rw [h0, mul_zero] at hx'
      have hq0 : (q : ZMod ℓ) ≠ 0 := fun e => hq ((zmod_eq_zero_iff q).mp e)
      exact n2 ⟨(zmod_eq_zero_iff v').mp ((mul_eq_zero.mp hx'.symm).resolve_right hq0), h⟩
    have hqz : (q : ZMod ℓ) ≠ 0 := fun e => hq ((zmod_eq_zero_iff q).mp e)
    have hqz' : (q' : ZMod ℓ) ≠ 0 := fun e => hq' ((zmod_eq_zero_iff q').mp e)
    have hc : ((projN ℓ v q : ℕ) : ZMod ℓ) = ((projN ℓ v' q' : ℕ) : ZMod ℓ) := by
      rw [proj_cast h2 hq, proj_cast h2 hq', div_eq_div_iff hqz hqz']
      exact hx'
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] at hc
    · exact hc
    · rw [projN, if_neg hq']; exact Nat.mod_lt _ (Fact.out : ℓ.Prime).pos
    · rw [projN, if_neg hq]; exact Nat.mod_lt _ (Fact.out : ℓ.Prime).pos

/- ## The row residues -/

def cubeRoots (ℓ : ℕ) : List (List ℕ) :=
  (List.range ℓ).map fun v => (List.range ℓ).filter fun b => b ^ 3 % ℓ == v

theorem mem_cubeRoots {ℓ b v : ℕ} (hb : b < ℓ) (hv : b ^ 3 % ℓ = v) :
    b ∈ (cubeRoots ℓ).getD v [] := by
  have hvl : v < ℓ := hv ▸ Nat.mod_lt _ (by omega)
  rw [List.getD_eq_getElem?_getD, cubeRoots, List.getElem?_map, List.getElem?_range hvl]
  simp [hb, hv]

/-- The ratio `[c-a : b-a]` of a residue row, or `[K·N(a,b) : H·N(a,c)]` when both vanish. -/
def uRes (ℓ a b c : ℕ) : ℕ :=
  if (b + (ℓ - a)) % ℓ = 0 ∧ (c + (ℓ - a)) % ℓ = 0 then
    projN ℓ (8727992 * (a ^ 2 + a * b + b ^ 2)) (152551 * (a ^ 2 + a * c + c ^ 2))
  else projN ℓ ((c + (ℓ - a)) % ℓ) ((b + (ℓ - a)) % ℓ)

/-- All residue rows over one pair `(a, w)`, with cube roots from the table. -/
def tupleCheck (ℓ : ℕ) (U : List ℕ) (a w : ℕ) : Bool :=
  ((cubeRoots ℓ).getD ((a ^ 3 + 152551 * w ^ 3) % ℓ) []).all fun b =>
    ((cubeRoots ℓ).getD ((a ^ 3 + 8727992 * w ^ 3) % ℓ) []).all fun c =>
      !(decide (¬ (a = 0 ∧ b = 0) ∧ ¬ (b = 0 ∧ c = 0) ∧ ¬ (a = 0 ∧ c = 0))) ||
        U.contains (uRes ℓ a b c)

/-- Every residue row, up to scaling (`w = 1`, or `a = 1, w = 0`), has its ratio in `U`. -/
def rowUCheck (ℓ : ℕ) (U : List ℕ) : Bool :=
  ((List.range ℓ).all fun a => tupleCheck ℓ U a 1) && tupleCheck ℓ U 1 0

theorem rowUCheck_spec {ℓ : ℕ} {U : List ℕ} (h : rowUCheck ℓ U = true) {a w b c : ℕ}
    (hcase : (w = 1 ∧ a < ℓ) ∨ (a = 1 ∧ w = 0)) (hb : b < ℓ) (hc : c < ℓ)
    (eb : b ^ 3 % ℓ = (a ^ 3 + 152551 * w ^ 3) % ℓ) (ec : c ^ 3 % ℓ = (a ^ 3 + 8727992 * w ^ 3) % ℓ)
    (nab : ¬ (a = 0 ∧ b = 0)) (nbc : ¬ (b = 0 ∧ c = 0)) (nac : ¬ (a = 0 ∧ c = 0)) :
    uRes ℓ a b c ∈ U := by
  rw [rowUCheck, Bool.and_eq_true] at h
  have ht : tupleCheck ℓ U a w = true := by
    rcases hcase with ⟨rfl, ha⟩ | ⟨rfl, rfl⟩
    · exact List.all_eq_true.mp h.1 a (List.mem_range.mpr ha)
    · exact h.2
  have h3 := List.all_eq_true.mp ht b (mem_cubeRoots hb eb)
  have h4 := List.all_eq_true.mp h3 c (mem_cubeRoots hc ec)
  rw [decide_eq_true ⟨nab, nbc, nac⟩, Bool.not_true, Bool.false_or] at h4
  exact List.contains_iff_mem.mp h4

theorem cast_inv {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (x : ℕ) :
    ((inv ℓ x : ℕ) : ZMod ℓ) = (x : ZMod ℓ)⁻¹ := by
  rw [inv, ZMod.natCast_mod, Nat.cast_pow, pow_sub_two h2]

theorem cast_sub_le {ℓ x : ℕ} (hx : x ≤ ℓ) : ((ℓ - x : ℕ) : ZMod ℓ) = -(x : ZMod ℓ) := by
  rw [Nat.cast_sub hx, ZMod.natCast_self, zero_sub]

/-- The ratio `[v : q] = [c-a : b-a]` of a primitive scale-133 row lies in `U` at a good prime. -/
theorem row_u {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (h3 : ¬ ℓ ∣ 3) (gH : ¬ ℓ ∣ 152551)
    (gG : ¬ ℓ ∣ 8575441) (gK : ¬ ℓ ∣ 8727992) {U : List ℕ} (hU : rowUCheck ℓ U = true)
    {a b c w h q v : ℕ} (hab : a < b) (hbc : b < c) (cop : a.Coprime w)
    (hb : b ^ 3 = a ^ 3 + 152551 * w ^ 3) (hc : c ^ 3 = a ^ 3 + 8727992 * w ^ 3) (hh : 0 < h)
    (e0 : b - a = h * q) (e2 : c - a = h * v) (hqv : q.Coprime v) : projN ℓ v q ∈ U := by
  have hl : ℓ.Prime := Fact.out
  have lpos := hl.pos
  have copl : ¬ (ℓ ∣ a ∧ ℓ ∣ w) := fun ⟨x, y⟩ => by
    have d := Nat.dvd_gcd x y
    rw [cop.gcd_eq_one] at d
    exact hl.not_dvd_one d
  have cube {x y g : ℕ} (eq : y ^ 3 = x ^ 3 + g * w ^ 3) (hg : ¬ ℓ ∣ g) (hx : ℓ ∣ x)
      (hy : ℓ ∣ y) : ℓ ∣ w := by
    have h1 : ℓ ∣ g * w ^ 3 := by
      have := Nat.dvd_sub (dvd_pow hy (by norm_num : 3 ≠ 0)) (dvd_pow hx (by norm_num : 3 ≠ 0))
      rwa [eq, Nat.add_sub_cancel_left] at this
    rcases (Nat.Prime.dvd_mul hl).mp h1 with h1 | h1
    · exact absurd h1 hg
    · exact hl.dvd_of_dvd_pow h1
  have hcb : c ^ 3 = b ^ 3 + 8575441 * w ^ 3 := by rw [hc, hb]; ring
  have nab : ¬ (ℓ ∣ a ∧ ℓ ∣ b) := fun ⟨x, y⟩ => copl ⟨x, cube hb gH x y⟩
  have nac : ¬ (ℓ ∣ a ∧ ℓ ∣ c) := fun ⟨x, y⟩ => copl ⟨x, cube hc gK x y⟩
  have nbc : ¬ (ℓ ∣ b ∧ ℓ ∣ c) := fun ⟨x, y⟩ => by
    have hlw := cube hcb gG x y
    have d := Nat.dvd_sub (dvd_pow x (by norm_num : 3 ≠ 0))
      (dvd_mul_of_dvd_right (dvd_pow hlw (by norm_num : 3 ≠ 0)) 152551)
    rw [hb, Nat.add_sub_cancel] at d
    exact copl ⟨hl.dvd_of_dvd_pow d, hlw⟩
  -- the exact identity `q·N(a,b)·K = v·N(a,c)·H`
  have key : q * (a ^ 2 + a * b + b ^ 2) * 8727992 = v * (a ^ 2 + a * c + c ^ 2) * 152551 := by
    have hb' : (b : ℤ) ^ 3 = a ^ 3 + 152551 * w ^ 3 := by exact_mod_cast hb
    have hc' : (c : ℤ) ^ 3 = a ^ 3 + 8727992 * w ^ 3 := by exact_mod_cast hc
    have bq' : (b : ℤ) = a + q * h := by
      have : b = a + h * q := by omega
      rw [this]; push_cast; ring
    have cv' : (c : ℤ) = a + v * h := by
      have : c = a + h * v := by omega
      rw [this]; push_cast; ring
    have hh' : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
    have : ((q * (a ^ 2 + a * b + b ^ 2) * 8727992 : ℕ) : ℤ) * h =
        ((v * (a ^ 2 + a * c + c ^ 2) * 152551 : ℕ) : ℤ) * h := by
      push_cast
      linear_combination (8727992 : ℤ) * hb' - 152551 * hc' -
        8727992 * ((a : ℤ) ^ 2 + a * b + b ^ 2) * bq' + 152551 * ((a : ℤ) ^ 2 + a * c + c ^ 2) * cv'
    exact_mod_cast mul_right_cancel₀ hh' this
  have nqv : ¬ (v % ℓ = 0 ∧ q % ℓ = 0) := fun ⟨x, y⟩ => by
    have d := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero y) (Nat.dvd_of_mod_eq_zero x)
    rw [hqv.gcd_eq_one] at d
    exact hl.not_dvd_one d
  have hb_eq : b = a + h * q := by omega
  have hc_eq : c = a + h * v := by omega
  have zero_iff (x : ℕ) : (x : ZMod ℓ) = 0 ↔ ℓ ∣ x := ZMod.natCast_eq_zero_iff x ℓ
  -- scale the residues to `w = 1`, or to `a = 1, w = 0`
  obtain ⟨lam, a', w', hlam, ha', hw', hcase⟩ : ∃ lam a' w' : ℕ, (lam : ZMod ℓ) ≠ 0 ∧
      (a' : ZMod ℓ) = a * lam ∧ (w' : ZMod ℓ) = w * lam ∧
      ((w' = 1 ∧ a' < ℓ) ∨ (a' = 1 ∧ w' = 0)) := by
    by_cases hlw : ℓ ∣ w
    · have ha0 : (a : ZMod ℓ) ≠ 0 := fun e => copl ⟨(zero_iff a).mp e, hlw⟩
      refine ⟨inv ℓ a, 1, 0, ?_, ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
      · rw [cast_inv h2]; exact inv_ne_zero ha0
      · rw [cast_inv h2, mul_inv_cancel₀ ha0, Nat.cast_one]
      · rw [(zero_iff w).mpr hlw, zero_mul, Nat.cast_zero]
    · have hw0 : (w : ZMod ℓ) ≠ 0 := fun e => hlw ((zero_iff w).mp e)
      refine ⟨inv ℓ w, a * inv ℓ w % ℓ, 1, ?_, ?_, ?_, Or.inl ⟨rfl, Nat.mod_lt _ lpos⟩⟩
      · rw [cast_inv h2]; exact inv_ne_zero hw0
      · rw [ZMod.natCast_mod, Nat.cast_mul]
      · rw [cast_inv h2, mul_inv_cancel₀ hw0, Nat.cast_one]
  have ha'l : a' < ℓ := by rcases hcase with ⟨-, h⟩ | ⟨rfl, -⟩; exact h; exact hl.one_lt
  set b' := b * lam % ℓ with hb'
  set c' := c * lam % ℓ with hc'
  have cb : (b' : ZMod ℓ) = b * lam := by rw [hb', ZMod.natCast_mod, Nat.cast_mul]
  have cc : (c' : ZMod ℓ) = c * lam := by rw [hc', ZMod.natCast_mod, Nat.cast_mul]
  have hbz : (b : ZMod ℓ) ^ 3 = a ^ 3 + 152551 * w ^ 3 := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod ℓ) hb
  have hcz : (c : ZMod ℓ) ^ 3 = a ^ 3 + 8727992 * w ^ 3 := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod ℓ) hc
  have eb : b' ^ 3 % ℓ = (a' ^ 3 + 152551 * w' ^ 3) % ℓ := by
    rw [← ZMod.natCast_eq_natCast_iff']; push_cast; rw [cb, ha', hw']
    linear_combination (lam : ZMod ℓ) ^ 3 * hbz
  have ec : c' ^ 3 % ℓ = (a' ^ 3 + 8727992 * w' ^ 3) % ℓ := by
    rw [← ZMod.natCast_eq_natCast_iff']; push_cast; rw [cc, ha', hw']
    linear_combination (lam : ZMod ℓ) ^ 3 * hcz
  have unscale {x x' : ℕ} (hx : (x' : ZMod ℓ) = x * lam) (h0 : x' = 0) : ℓ ∣ x := by
    rw [h0, Nat.cast_zero, eq_comm, mul_eq_zero] at hx
    exact (zero_iff x).mp (hx.resolve_right hlam)
  have hmem := rowUCheck_spec hU hcase (Nat.mod_lt _ lpos) (Nat.mod_lt _ lpos) eb ec
    (fun ⟨x, y⟩ => nab ⟨unscale ha' x, unscale cb y⟩) (fun ⟨x, y⟩ => nbc ⟨unscale cb x, unscale cc y⟩)
    (fun ⟨x, y⟩ => nac ⟨unscale ha' x, unscale cc y⟩)
  have cD1 : (((b' + (ℓ - a')) % ℓ : ℕ) : ZMod ℓ) = lam * h * q := by
    rw [ZMod.natCast_mod, Nat.cast_add, cast_sub_le ha'l.le, cb, ha', hb_eq]
    push_cast; ring
  have cD3 : (((c' + (ℓ - a')) % ℓ : ℕ) : ZMod ℓ) = lam * h * v := by
    rw [ZMod.natCast_mod, Nat.cast_add, cast_sub_le ha'l.le, cc, ha', hc_eq]
    push_cast; ring
  suffices e : uRes ℓ a' b' c' = projN ℓ v q by rwa [e] at hmem
  unfold uRes
  split_ifs with hz
  · apply proj_eq h2 _ nqv
    · rw [← ZMod.natCast_eq_natCast_iff']
      push_cast
      rw [cb, cc, ha']
      have kc := congrArg (Nat.cast : ℕ → ZMod ℓ) key
      push_cast at kc
      linear_combination (lam : ZMod ℓ) ^ 2 * kc
    · rintro ⟨x, -⟩
      have hab0 : (b' : ZMod ℓ) = a' := by
        have h0 := cD1
        rw [hz.1, Nat.cast_zero] at h0
        have hz' : (lam : ZMod ℓ) * h * q = 0 := h0.symm
        rw [cb, ha', hb_eq]
        push_cast
        linear_combination hz'
      have hx0 := (zmod_eq_zero_iff _).mpr x
      push_cast at hx0
      rw [hab0] at hx0
      have h3a : (8727992 : ZMod ℓ) * (3 * (a' : ZMod ℓ) ^ 2) = 0 := by linear_combination hx0
      rcases mul_eq_zero.mp h3a with h0 | h0
      · exact gK ((ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast h0))
      · rcases mul_eq_zero.mp h0 with h0 | h0
        · exact h3 ((ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast h0))
        · have ha0 : (a' : ZMod ℓ) = 0 := pow_eq_zero_iff (by norm_num) |>.mp h0
          have hb0 : (b' : ZMod ℓ) = 0 := hab0.trans ha0
          rw [ha', mul_eq_zero] at ha0
          rw [cb, mul_eq_zero] at hb0
          exact nab ⟨(zero_iff a).mp (ha0.resolve_right hlam), (zero_iff b).mp (hb0.resolve_right hlam)⟩
  · apply proj_eq h2 _ nqv
    · rw [← ZMod.natCast_eq_natCast_iff']
      push_cast
      rw [cD3, cD1]
      ring
    · rintro ⟨x, y⟩
      exact hz ⟨by rwa [Nat.mod_mod] at y, by rwa [Nat.mod_mod] at x⟩

/- ## The point of a diagonal triple of class `(7,1,8)` -/

/-- `x = -7·P₀P₁/P₂²`. -/
def xQ (P0 P1 P2 : ℕ) : ℚ := Rat.divInt (-7 * P0 * P1) ((P2 : ℤ) ^ 2)

/-- `y = 49·P₀³/P₂³ - 28`. -/
def yQ (P0 P2 : ℕ) : ℚ := Rat.divInt (49 * (P0 : ℤ) ^ 3 - 28 * (P2 : ℤ) ^ 3) ((P2 : ℤ) ^ 3)

theorem xQ_eq {P0 P1 P2 : ℕ} (hP2 : 0 < P2) :
    xQ P0 P1 P2 = -7 * ((P0 : ℚ) / P2) * ((P1 : ℚ) / P2) := by
  have h2 : (P2 : ℚ) ≠ 0 := by exact_mod_cast hP2.ne'
  rw [xQ, Rat.divInt_eq_div]
  push_cast
  field_simp

theorem yQ_eq {P0 P2 : ℕ} (hP2 : 0 < P2) : yQ P0 P2 = 49 * ((P0 : ℚ) / P2) ^ 3 - 28 := by
  have h2 : (P2 : ℚ) ≠ 0 := by exact_mod_cast hP2.ne'
  rw [yQ, Rat.divInt_eq_div]
  push_cast
  field_simp

theorem Q_eq {P0 P1 P2 : ℕ} (hP2 : 0 < P2) (heq : 7 * P0 ^ 3 + P1 ^ 3 = 8 * P2 ^ 3) :
    yQ P0 P2 ^ 2 = xQ P0 P1 P2 ^ 3 + 784 := by
  have h2 : (P2 : ℚ) ≠ 0 := by exact_mod_cast hP2.ne'
  have hsr : 7 * ((P0 : ℚ) / P2) ^ 3 + ((P1 : ℚ) / P2) ^ 3 = 8 := by
    have hq : 7 * (P0 : ℚ) ^ 3 + (P1 : ℚ) ^ 3 = 8 * (P2 : ℚ) ^ 3 := by exact_mod_cast heq
    rw [div_pow, div_pow]
    field_simp
    linear_combination hq
  rw [xQ_eq hP2, yQ_eq hP2]
  linear_combination (343 * ((P0 : ℚ) / P2) ^ 3) * hsr

/-- The rational point of a diagonal triple `7P₀³ + P₁³ = 8P₂³`. -/
def Qpt {P0 P1 P2 : ℕ} (hP2 : 0 < P2) (heq : 7 * P0 ^ 3 + P1 ^ 3 = 8 * P2 ^ 3) : E.Point :=
  .some (xQ P0 P1 P2) (yQ P0 P2) (E_nonsing (Q_eq hP2 heq))

/-- Reductions of points whose triple ratio `[8P₂³ : 7P₀³]` lies in `U`. -/
def allowedE (ℓ : ℕ) (U : List ℕ) : List (Option (ℕ × ℕ)) :=
  (if U.contains 0 then [none] else []) ++
    (List.range ℓ).flatMap fun s =>
      ((cubeRoots ℓ).getD ((8 * ℓ + 8 - 7 * s ^ 3 % ℓ) % ℓ) []).filterMap fun r =>
      if (r ^ 3 + 7 * s ^ 3) % ℓ = 8 % ℓ ∧ U.contains (projN ℓ 8 (7 * s ^ 3)) = true then
        some (some ((ℓ - 7 * s * r % ℓ) % ℓ, (49 * s ^ 3 + (ℓ - 28 % ℓ)) % ℓ)) else none

theorem den_cast_ne {ℓ : ℕ} [Fact ℓ.Prime] {d m : ℕ} (hd : d ∣ m) (hm : ¬ ℓ ∣ m) :
    (d : ZMod ℓ) ≠ 0 := fun h => hm (((ZMod.natCast_eq_zero_iff d ℓ).mp h).trans hd)

theorem Q_mem {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (h7 : ¬ ℓ ∣ 7)
    {red : E.Point →+ (curve (784 : ZMod ℓ)).toAffine.Point} (hf : Formula red) {U : List ℕ}
    {P0 P1 P2 : ℕ} (hP2 : 0 < P2) (heq : 7 * P0 ^ 3 + P1 ^ 3 = 8 * P2 ^ 3)
    (cop : Nat.Coprime (7 * P0 * P1) P2) (hU : projN ℓ (8 * P2 ^ 3) (7 * P0 ^ 3) ∈ U) :
    coords (red (Qpt hP2 heq)) ∈ allowedE ℓ U := by
  have hl : ℓ.Prime := Fact.out
  have lpos := hl.pos
  have h8 : ¬ ℓ ∣ 8 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
    (hl.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 3 by norm_num; exact h)))
  have dx : ((xQ P0 P1 P2).den : ℤ) ∣ (P2 : ℤ) ^ 2 := Rat.den_dvd _ _
  have dy : ((yQ P0 P2).den : ℤ) ∣ (P2 : ℤ) ^ 3 := Rat.den_dvd _ _
  by_cases hd : ℓ ∣ P2
  · -- the point reduces to `0`, and the ratio is `0`
    have hden : ((xQ P0 P1 P2).den : ZMod ℓ) = 0 := by
      have e : ((xQ P0 P1 P2).den : ℤ) = (P2 : ℤ) ^ 2 := by
        rw [xQ, Rat.divInt_eq_div]
        refine Rat.den_div_eq_of_coprime (by positivity) ?_
        have : Int.natAbs (-7 * (P0 : ℤ) * P1) = 7 * P0 * P1 := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg]; rfl
        rw [this, show Int.natAbs ((P2 : ℤ) ^ 2) = P2 ^ 2 by rw [Int.natAbs_pow]; rfl]
        exact cop.pow_right 2
      have e' : (xQ P0 P1 P2).den = P2 ^ 2 := by exact_mod_cast e
      rw [e', (ZMod.natCast_eq_zero_iff _ _)]
      exact dvd_pow hd (by norm_num)
    rw [Qpt, hf.2 _ _ _ hden]
    have hP0 : ¬ ℓ ∣ P0 := fun h => by
      have := Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 7) P1) hd
      rw [cop.gcd_eq_one] at this
      exact hl.not_dvd_one this
    have h0 : projN ℓ (8 * P2 ^ 3) (7 * P0 ^ 3) = 0 := by
      have hq : 7 * P0 ^ 3 % ℓ ≠ 0 := fun h => by
        rcases (Nat.Prime.dvd_mul hl).mp (Nat.dvd_of_mod_eq_zero h) with h | h
        · exact h7 h
        · exact hP0 (hl.dvd_of_dvd_pow h)
      rw [projN, if_neg hq]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hd (by norm_num)) 8) _)
    rw [h0] at hU
    simp only [allowedE, List.contains_iff_mem.mpr hU, if_true]
    exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
  · have hxd : ((xQ P0 P1 P2).den : ZMod ℓ) ≠ 0 :=
      den_cast_ne (m := P2 ^ 2) (by exact_mod_cast dx) (fun h => hd (hl.dvd_of_dvd_pow h))
    have hyd : ((yQ P0 P2).den : ZMod ℓ) ≠ 0 :=
      den_cast_ne (m := P2 ^ 3) (by exact_mod_cast dy) (fun h => hd (hl.dvd_of_dvd_pow h))
    rw [Qpt, red_some hf _ hxd]
    have p2 : (P2 : ZMod ℓ) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff _ _).mp h)
    -- the residues `s = P₀/P₂`, `r = P₁/P₂`
    set sN := P0 * inv ℓ P2 % ℓ with hsN
    set rN := P1 * inv ℓ P2 % ℓ with hrN
    have cs : (sN : ZMod ℓ) = P0 / P2 := by
      rw [hsN, inv, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow,
        pow_sub_two h2, div_eq_mul_inv]
    have cr : (rN : ZMod ℓ) = P1 / P2 := by
      rw [hrN, inv, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow,
        pow_sub_two h2, div_eq_mul_inv]
    have heqz : 7 * (P0 : ZMod ℓ) ^ 3 + (P1 : ZMod ℓ) ^ 3 = 8 * (P2 : ZMod ℓ) ^ 3 := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod ℓ) heq
    -- casts of the two coordinates
    have cx : ((xQ P0 P1 P2 : ℚ) : ZMod ℓ) = -7 * sN * rN := by
      have e : xQ P0 P1 P2 * ((P2 ^ 2 : ℕ) : ℚ) = ((-7 * (P0 : ℤ) * P1 : ℤ) : ℚ) := by
        rw [xQ_eq hP2]
        have h2 : (P2 : ℚ) ≠ 0 := by exact_mod_cast hP2.ne'
        push_cast
        field_simp
      have e2 := congrArg (Rat.cast : ℚ → ZMod ℓ) e
      rw [Rat.cast_mul_of_ne_zero hxd (by simp), Rat.cast_natCast, Rat.cast_intCast] at e2
      push_cast at e2
      rw [cs, cr]
      field_simp
      linear_combination e2
    have cy : ((yQ P0 P2 : ℚ) : ZMod ℓ) = 49 * sN ^ 3 - 28 := by
      have e : yQ P0 P2 * ((P2 ^ 3 : ℕ) : ℚ) = ((49 * (P0 : ℤ) ^ 3 - 28 * (P2 : ℤ) ^ 3 : ℤ) : ℚ) := by
        rw [yQ_eq hP2]
        have h2 : (P2 : ℚ) ≠ 0 := by exact_mod_cast hP2.ne'
        push_cast
        field_simp
      have e2 := congrArg (Rat.cast : ℚ → ZMod ℓ) e
      rw [Rat.cast_mul_of_ne_zero hyd (by simp), Rat.cast_natCast, Rat.cast_intCast] at e2
      push_cast at e2
      rw [cs]
      field_simp
      linear_combination e2
    have vx : ((xQ P0 P1 P2 : ℚ) : ZMod ℓ).val = (ℓ - 7 * sN * rN % ℓ) % ℓ :=
      val_of_cast (Nat.mod_lt _ lpos) (by rw [ZMod.natCast_mod, cast_sub_mod, cx]; push_cast; ring)
    have vy : ((yQ P0 P2 : ℚ) : ZMod ℓ).val = (49 * sN ^ 3 + (ℓ - 28 % ℓ)) % ℓ :=
      val_of_cast (Nat.mod_lt _ lpos) (by
        rw [ZMod.natCast_mod, Nat.cast_add, cast_sub_mod, cy]; push_cast; ring)
    have hres : (rN ^ 3 + 7 * sN ^ 3) % ℓ = 8 % ℓ := by
      rw [← ZMod.natCast_eq_natCast_iff']
      push_cast
      rw [cs, cr]
      field_simp
      linear_combination heqz
    have hUs : U.contains (projN ℓ 8 (7 * sN ^ 3)) = true := by
      rw [List.contains_iff_mem]
      rw [proj_eq h2 (v' := 8 * P2 ^ 3) (q' := 7 * P0 ^ 3) ?_ ?_ ?_]
      · exact hU
      · rintro ⟨x, -⟩; exact h8 (Nat.dvd_of_mod_eq_zero x)
      · rintro ⟨x, -⟩
        rcases (Nat.Prime.dvd_mul hl).mp (Nat.dvd_of_mod_eq_zero x) with h | h
        · exact h8 h
        · exact hd (hl.dvd_of_dvd_pow h)
      · rw [← ZMod.natCast_eq_natCast_iff']
        push_cast
        rw [cs]
        field_simp
    rw [vx, vy, allowedE, List.mem_append]
    right
    rw [List.mem_flatMap]
    refine ⟨sN, List.mem_range.mpr (Nat.mod_lt _ lpos), ?_⟩
    rw [List.mem_filterMap]
    have hroot : rN ^ 3 % ℓ = (8 * ℓ + 8 - 7 * sN ^ 3 % ℓ) % ℓ := by
      rw [← ZMod.natCast_eq_natCast_iff',
        Nat.cast_sub (by have := Nat.mod_lt (7 * sN ^ 3) lpos; omega), ZMod.natCast_mod]
      have hz := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hres
      push_cast at hz ⊢
      simp only [ZMod.natCast_self, mul_zero, zero_add]
      linear_combination hz
    exact ⟨rN, mem_cubeRoots (Nat.mod_lt _ lpos) hroot, by rw [if_pos ⟨hres, hUs⟩]⟩

/- ## Class `(7,1,8)` at the primes 5 and 163 -/

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact163 : Fact (Nat.Prime 163) := ⟨by norm_num⟩

/-- Ratios `[c-a : b-a]` of all residue rows modulo 5 and 163. -/
def U5 : List ℕ := [2, 3, 4]
def U163 : List ℕ := [0, 1, 5, 6, 8, 16, 17, 31, 37, 44, 48, 57, 59, 63, 66, 70, 80, 81, 84, 85, 86, 89, 90, 103, 105, 107, 111, 118, 121, 122, 123, 124, 125, 127, 133, 139, 154, 161, 163]

theorem rowU5 : rowUCheck 5 U5 = true := by decide +kernel
theorem rowU163 : rowUCheck 163 U163 = true := by decide +kernel

theorem periods :
    mulN 5 (some ((-7 : ZMod 5).val, (21 : ZMod 5).val)) 78 = none ∧
    mulN 5 (some ((0 : ZMod 5).val, (28 : ZMod 5).val)) 3 = none ∧
    mulN 163 (some ((-7 : ZMod 163).val, (21 : ZMod 163).val)) 78 = none ∧
    mulN 163 (some ((0 : ZMod 163).val, (28 : ZMod 163).val)) 3 = none := by
  decide +kernel

/-- The Mordell–Weil sieve: no residue pair `(n mod 78, t mod 3)` is allowed at both primes. -/
theorem sieve781 : (List.range 78).all (fun m => (List.range 3).all fun t =>
    !((allowedE 5 U5).contains (addN 5 (mulN 5 (some ((-7 : ZMod 5).val, (21 : ZMod 5).val)) m)
        (mulN 5 (some ((0 : ZMod 5).val, (28 : ZMod 5).val)) t)) &&
      (allowedE 163 U163).contains
        (addN 163 (mulN 163 (some ((-7 : ZMod 163).val, (21 : ZMod 163).val)) m)
          (mulN 163 (some ((0 : ZMod 163).val, (28 : ZMod 163).val)) t)))) = true := by
  decide +kernel

/-- **Local-to-global exclusion of the class `(7,1,8)`.** If `E(ℚ) = ℤG + ℕT` on
`y² = x³ + 784` and reduction modulo 5 and 163 is a homomorphism with the standard coordinate
formula, then no primitive scale-133 row has exclusive decomposition `(7,1,8)`. -/
theorem not_781 (hGen : Gen) (h5 : ReductionHom 5) (h163 : ReductionHom 163)
    {a b c w h P0 P1 P2 : ℕ} (hab : a < b) (hbc : b < c) (cop : a.Coprime w)
    (hb : b ^ 3 = a ^ 3 + 152551 * w ^ 3) (hc : c ^ 3 = a ^ 3 + 8727992 * w ^ 3) (hh : 0 < h)
    (q2 : 0 < P2) (e0 : b - a = h * (7 * P0 ^ 3)) (e1 : c - b = h * (1 * P1 ^ 3))
    (e2 : c - a = h * (8 * P2 ^ 3)) (c02 : Nat.Coprime (7 * P0 ^ 3) (8 * P2 ^ 3))
    (c12 : Nat.Coprime (1 * P1 ^ 3) (8 * P2 ^ 3)) : False := by
  have hsum : h * (7 * P0 ^ 3) + h * (1 * P1 ^ 3) = h * (8 * P2 ^ 3) := by
    rw [← e0, ← e1, ← e2]; omega
  have heq : 7 * P0 ^ 3 + P1 ^ 3 = 8 * P2 ^ 3 := by
    rw [← mul_add] at hsum
    have := Nat.eq_of_mul_eq_mul_left hh hsum
    simpa using this
  have cop' : Nat.Coprime (7 * P0 * P1) P2 := by
    have a1 : Nat.Coprime (7 * P0) P2 := Nat.Coprime.coprime_dvd_left
      (Nat.mul_dvd_mul_left 7 (dvd_pow_self P0 (by norm_num)))
      (Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self P2 (by norm_num)) 8) c02)
    have a2 : Nat.Coprime P1 P2 := Nat.Coprime.coprime_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self P1 (by norm_num)) 1)
      (Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self P2 (by norm_num)) 8) c12)
    exact Nat.Coprime.mul_left a1 a2
  have u5 := row_u (ℓ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rowU5 hab hbc cop hb hc hh e0 e2 c02
  have u163 := row_u (ℓ := 163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rowU163 hab hbc cop hb hc hh e0 e2 c02
  obtain ⟨red5, hf5⟩ := h5
  obtain ⟨red163, hf163⟩ := h163
  have m5 := Q_mem (ℓ := 5) (by norm_num) (by norm_num) hf5 q2 heq cop' u5
  have m163 := Q_mem (ℓ := 163) (by norm_num) (by norm_num) hf163 q2 heq cop' u163
  obtain ⟨n, t, hQ⟩ := hGen (Qpt q2 heq)
  rw [hQ, red_decomp (by norm_num) hf5 (by norm_num) periods.1 periods.2.1] at m5
  rw [hQ, red_decomp (by norm_num) hf163 (by norm_num) periods.2.2.1 periods.2.2.2] at m163
  have hm : (n % (78 : ℕ)).toNat < 78 := by omega
  have ht : ((t : ℤ) % 3).toNat < 3 := by omega
  have hs := List.all_eq_true.mp
    (List.all_eq_true.mp sieve781 _ (List.mem_range.mpr hm)) _ (List.mem_range.mpr ht)
  rw [List.contains_iff_mem.mpr m5, List.contains_iff_mem.mpr m163] at hs
  exact absurd hs (by decide)

/- ## Layer 2: generation from rank, torsion and finite saturation certificates -/

/-- Rank bound: every rational point has a positive multiple in `ℤG + ℕT`. -/
def FiniteIndex : Prop := ∀ Q : E.Point, ∃ m : ℕ, 0 < m ∧ ∃ n : ℤ, ∃ t : ℕ, m • Q = n • G + t • T

/-- Torsion: every rational torsion point is a multiple of `T`. -/
def TorsionT : Prop := ∀ Q : E.Point, ∀ m : ℕ, 0 < m → m • Q = 0 → ∃ t : ℕ, Q = t • T

theorem T_add_T : T + T = -T := by
  rw [T, Affine.Point.add_self_of_Y_ne (by simp [Affine.negY]; norm_num), Affine.Point.neg_some]
  simp only [Affine.Point.some.injEq]
  constructor
  · simp [Affine.addX, Affine.slope, Affine.negY]
  · simp [Affine.addY, Affine.negAddY, Affine.addX, Affine.slope, Affine.negY]

theorem three_T : (3 : ℕ) • T = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul, T_add_T, neg_add_cancel]

theorem nsmul_mod3 {A : Type*} [AddCommGroup A] {x : A} (h : (3 : ℕ) • x = 0) (t : ℕ) :
    t • x = (t % 3) • x := by
  conv_lhs => rw [← Nat.mod_add_div t 3, add_nsmul, mul_nsmul, h, nsmul_zero, add_zero]

theorem mulN_none (ℓ : ℕ) : ∀ k, mulN ℓ none k = none
  | 0 => rfl
  | k + 1 => by rw [mulN, mulN_none ℓ k]; rfl

def sqRoots (ℓ : ℕ) : List (List ℕ) :=
  (List.range ℓ).map fun v => (List.range ℓ).filter fun y => y ^ 2 % ℓ == v

theorem mem_sqRoots {ℓ y v : ℕ} (hy : y < ℓ) (hv : y ^ 2 % ℓ = v) : y ∈ (sqRoots ℓ).getD v [] := by
  have hvl : v < ℓ := hv ▸ Nat.mod_lt _ (by omega)
  rw [List.getD_eq_getElem?_getD, sqRoots, List.getElem?_map, List.getElem?_range hvl]
  simp [hy, hv]

theorem coords_spec {ℓ : ℕ} [Fact ℓ.Prime] {X : (curve (784 : ZMod ℓ)).toAffine.Point} {x y : ℕ}
    (h : coords X = some (x, y)) : x < ℓ ∧ y < ℓ ∧ y ^ 2 % ℓ = (x ^ 3 + 784) % ℓ := by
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

/-- `target` is not `p` times a point of `E(𝔽_ℓ)`. -/
def notInPE (ℓ p : ℕ) (target : Option (ℕ × ℕ)) : Bool :=
  target != none && (List.range ℓ).all fun x =>
    ((sqRoots ℓ).getD ((x ^ 3 + 784) % ℓ) []).all fun y => mulN ℓ (some (x, y)) p != target

theorem notInPE_spec {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) {p : ℕ} {target : Option (ℕ × ℕ)}
    (hc : notInPE ℓ p target = true) (X : (curve (784 : ZMod ℓ)).toAffine.Point) :
    coords (p • X) ≠ target := by
  rw [coords_nsmul h2 rfl]
  rw [notInPE, Bool.and_eq_true, bne_iff_ne] at hc
  rcases hX : coords X with _ | ⟨x, y⟩
  · rw [mulN_none]; exact hc.1.symm
  · obtain ⟨hx, hy, he⟩ := coords_spec hX
    have := List.all_eq_true.mp (List.all_eq_true.mp hc.2 x (List.mem_range.mpr hx)) y
      (mem_sqRoots hy he)
    exact bne_iff_ne.mp this

/-- Every point of `E(𝔽_ℓ)` is killed by `e`. -/
def killedBy (ℓ e : ℕ) : Bool :=
  (List.range ℓ).all fun x =>
    ((sqRoots ℓ).getD ((x ^ 3 + 784) % ℓ) []).all fun y => mulN ℓ (some (x, y)) e == none

theorem killedBy_spec {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) {e : ℕ} (hc : killedBy ℓ e = true)
    (X : (curve (784 : ZMod ℓ)).toAffine.Point) : e • X = 0 := by
  apply eq_zero_of_coords
  rw [coords_nsmul h2 rfl]
  rcases hX : coords X with _ | ⟨x, y⟩
  · exact mulN_none ℓ e
  · obtain ⟨hx, hy, he⟩ := coords_spec hX
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hc x (List.mem_range.mpr hx)) y
      (mem_sqRoots hy he))

/-- If `p • Q' = n • G + t • T`, the class of `(n mod p, t mod 3)` is `p` times a point mod `ℓ`. -/
theorem class_in_pE {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2)
    {red : E.Point →+ (curve (784 : ZMod ℓ)).toAffine.Point} (hf : Formula red) {p : ℕ} (hp : 0 < p)
    {Q' : E.Point} {n : ℤ} {t : ℕ} (h : p • Q' = n • G + t • T) :
    ∃ X : (curve (784 : ZMod ℓ)).toAffine.Point,
      coords (p • X) = addN ℓ (mulN ℓ (some ((-7 : ZMod ℓ).val, (21 : ZMod ℓ).val)) (n % p).toNat)
      (mulN ℓ (some ((0 : ZMod ℓ).val, (28 : ZMod ℓ).val)) (t % 3)) := by
  refine ⟨red Q' - (n / p) • red G, ?_⟩
  have e1 := congrArg red h
  rw [map_nsmul, map_add, map_zsmul, map_nsmul] at e1
  have hnn : 0 ≤ n % p := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h3 : (3 : ℕ) • red T = 0 := by rw [← map_nsmul, three_T, map_zero]
  have hk : p • ((n / p) • red G) = ((p : ℤ) * (n / p)) • red G := by
    rw [← natCast_zsmul, smul_smul]
  have hsplit : n • red G = (n % p) • red G + ((p : ℤ) * (n / p)) • red G := by
    rw [← add_zsmul, Int.emod_add_mul_ediv]
  have hnat : (n % p).toNat • red G = (n % p) • red G := by
    rw [← natCast_zsmul, Int.toNat_of_nonneg hnn]
  have key : p • (red Q' - (n / p) • red G) = (n % p).toNat • red G + (t % 3) • red T := by
    rw [nsmul_sub, e1, hk, hsplit, hnat, ← nsmul_mod3 h3]
    abel
  rw [key, coords_add h2, coords_nsmul h2 (red_G hf), coords_nsmul h2 (red_T hf)]

/-- The trivial classes: a point whose `p`-multiple lies in `ℤG + ℕT` with `p ∣ n`, and `3 ∣ t`
when `p = 3`, lies in `ℤG + ℕT` itself. -/
theorem sat_trivial (hTor : TorsionT) {p : ℕ} (hp : p.Prime) {Q' : E.Point} {n : ℤ} {t : ℕ}
    (h : p • Q' = n • G + t • T) (hn : n % p = 0) (ht : p ≠ 3 ∨ t % 3 = 0) :
    ∃ n' : ℤ, ∃ t' : ℕ, Q' = n' • G + t' • T := by
  -- write `t • T = p • (s • T)`
  obtain ⟨s, hs⟩ : ∃ s : ℕ, t • T = p • (s • T) := by
    rcases ht with h3 | h3
    · have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by
        have : p % 3 ≠ 0 := fun h0 => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm
        omega
      refine ⟨t * p, ?_⟩
      rw [smul_smul, nsmul_mod3 three_T t, nsmul_mod3 three_T (p * (t * p))]
      have hpp : p * p % 3 = 1 := by rcases hp3 with h1 | h1 <;> simp [Nat.mul_mod, h1]
      rw [show p * (t * p) = t * (p * p) by ring, Nat.mul_mod, hpp, mul_one, Nat.mod_mod]
    · exact ⟨0, by rw [nsmul_mod3 three_T, h3, zero_nsmul, nsmul_zero]⟩
  have hk : n = (p : ℤ) * (n / p) := by
    have := Int.emod_add_mul_ediv n p
    rw [hn, zero_add] at this
    exact this.symm
  set R := Q' - ((n / p) • G + s • T)
  have hpG : p • ((n / p) • G) = n • G := by
    rw [← natCast_zsmul, smul_smul, ← hk]
  have hR : p • R = 0 := by
    rw [nsmul_sub, h, nsmul_add, ← hs, hpG, sub_self]
  obtain ⟨u, hu⟩ := hTor R p hp.pos hR
  refine ⟨n / p, s + u, ?_⟩
  rw [add_nsmul, ← add_assoc, ← hu]
  simp only [R]
  abel

/- ## Saturation certificates at 2, 3 and 13 -/

instance fact17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
instance fact43 : Fact (Nat.Prime 43) := ⟨by norm_num⟩

/-- The class `i • G + j • T` reduced modulo `ℓ`. -/
def cls (ℓ i j : ℕ) : Option (ℕ × ℕ) :=
  addN ℓ (mulN ℓ (some ((-7 : ZMod ℓ).val, (21 : ZMod ℓ).val)) i)
    (mulN ℓ (some ((0 : ZMod ℓ).val, (28 : ZMod ℓ).val)) j)

theorem cert2 : (List.range 2).all (fun i => (List.range 3).all fun j =>
    decide (i = 0) || notInPE 5 2 (cls 5 i j)) = true := by decide +kernel

theorem cert3 : (List.range 3).all (fun i => (List.range 3).all fun j =>
    decide (i = 0 ∧ j = 0) || notInPE 5 3 (cls 5 i j) || notInPE 17 3 (cls 17 i j)) = true := by
  decide +kernel

theorem cert13 : (List.range 13).all (fun i => (List.range 3).all fun j =>
    decide (i = 0) || notInPE 43 13 (cls 43 i j)) = true := by decide +kernel

theorem sat2 (hTor : TorsionT) (h5 : ReductionHom 5) {Q' : E.Point} {n : ℤ} {t : ℕ}
    (h : (2 : ℕ) • Q' = n • G + t • T) : ∃ n' : ℤ, ∃ t' : ℕ, Q' = n' • G + t' • T := by
  by_cases hn : n % ((2 : ℕ) : ℤ) = 0
  · exact sat_trivial hTor Nat.prime_two h hn (Or.inl (by norm_num))
  · exfalso
    obtain ⟨red, hf⟩ := h5
    obtain ⟨X, hX⟩ := class_in_pE (by norm_num) hf (by norm_num) h
    have hi : (n % ((2 : ℕ) : ℤ)).toNat < 2 := by omega
    have hi0 : (n % ((2 : ℕ) : ℤ)).toNat ≠ 0 := by omega
    have c := List.all_eq_true.mp (List.all_eq_true.mp cert2 _ (List.mem_range.mpr hi)) (t % 3)
      (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    simp only [Bool.or_eq_true, decide_eq_true_eq, hi0, false_or] at c
    exact notInPE_spec (by norm_num) c X hX

theorem sat3 (hTor : TorsionT) (h5 : ReductionHom 5) (h17 : ReductionHom 17) {Q' : E.Point}
    {n : ℤ} {t : ℕ} (h : (3 : ℕ) • Q' = n • G + t • T) :
    ∃ n' : ℤ, ∃ t' : ℕ, Q' = n' • G + t' • T := by
  by_cases hn : n % ((3 : ℕ) : ℤ) = 0 ∧ t % 3 = 0
  · exact sat_trivial hTor Nat.prime_three h hn.1 (Or.inr hn.2)
  · exfalso
    obtain ⟨red5, hf5⟩ := h5
    obtain ⟨red17, hf17⟩ := h17
    obtain ⟨X5, hX5⟩ := class_in_pE (by norm_num) hf5 (by norm_num) h
    obtain ⟨X17, hX17⟩ := class_in_pE (by norm_num) hf17 (by norm_num) h
    have hi : (n % ((3 : ℕ) : ℤ)).toNat < 3 := by omega
    have hij : ¬ ((n % ((3 : ℕ) : ℤ)).toNat = 0 ∧ t % 3 = 0) := by omega
    have c := List.all_eq_true.mp (List.all_eq_true.mp cert3 _ (List.mem_range.mpr hi)) (t % 3)
      (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    simp only [Bool.or_eq_true, decide_eq_true_eq, hij, false_or] at c
    rcases c with c | c
    · exact notInPE_spec (by norm_num) c X5 hX5
    · exact notInPE_spec (by norm_num) c X17 hX17

theorem sat13 (hTor : TorsionT) (h43 : ReductionHom 43) {Q' : E.Point} {n : ℤ} {t : ℕ}
    (h : (13 : ℕ) • Q' = n • G + t • T) : ∃ n' : ℤ, ∃ t' : ℕ, Q' = n' • G + t' • T := by
  by_cases hn : n % ((13 : ℕ) : ℤ) = 0
  · exact sat_trivial hTor (by norm_num) h hn (Or.inl (by norm_num))
  · exfalso
    obtain ⟨red, hf⟩ := h43
    obtain ⟨X, hX⟩ := class_in_pE (by norm_num) hf (by norm_num) h
    have hi : (n % ((13 : ℕ) : ℤ)).toNat < 13 := by omega
    have hi0 : (n % ((13 : ℕ) : ℤ)).toNat ≠ 0 := by omega
    have c := List.all_eq_true.mp (List.all_eq_true.mp cert13 _ (List.mem_range.mpr hi)) (t % 3)
      (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    simp only [Bool.or_eq_true, decide_eq_true_eq, hi0, false_or] at c
    exact notInPE_spec (by norm_num) c X hX

/-- Every rational point has a multiple prime to `156` in `ℤG + ℕT`. -/
theorem gen_coprime (hFI : FiniteIndex) (hTor : TorsionT) (h5 : ReductionHom 5)
    (h17 : ReductionHom 17) (h43 : ReductionHom 43) (Q : E.Point) :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime m 156 ∧ ∃ n : ℤ, ∃ t : ℕ, m • Q = n • G + t • T := by
  classical
  have hex := hFI Q
  have hm := Nat.find_spec hex
  refine ⟨Nat.find hex, hm.1, Nat.coprime_of_dvd fun p hp hpm hp156 => ?_, hm.2⟩
  have hp' : p = 2 ∨ p = 3 ∨ p = 13 := by
    have h156 : p ∣ 2 * 2 * 3 * 13 := hp156
    rcases (Nat.Prime.dvd_mul hp).mp h156 with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · rcases (Nat.Prime.dvd_mul hp).mp h with h | h <;>
          exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h))
  obtain ⟨k, hk⟩ := hpm
  obtain ⟨n, t, hnt⟩ := hm.2
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hk; exact absurd hk hm.1.ne'
    · exact h0
  have hlt : k < Nat.find hex := by
    rw [hk]; have := hp.two_le; nlinarith
  have hpk : p • (k • Q) = n • G + t • T := by rw [smul_smul, ← hk, hnt]
  have hsat : ∃ n' : ℤ, ∃ t' : ℕ, k • Q = n' • G + t' • T := by
    rcases hp' with rfl | rfl | rfl
    · exact sat2 hTor h5 hpk
    · exact sat3 hTor h5 h17 hpk
    · exact sat13 hTor h43 hpk
  exact Nat.find_min hex hlt ⟨hkpos, hsat⟩

theorem killed : killedBy 5 156 = true ∧ killedBy 163 156 = true := by decide +kernel

/-- Under a reduction homomorphism killing everything by `156`, the reduction of a point is that of
a combination of `G` and `T`. -/
theorem red_of_coprime {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2)
    {red : E.Point →+ (curve (784 : ZMod ℓ)).toAffine.Point} (hk : killedBy ℓ 156 = true)
    {Q : E.Point} {m m' : ℕ} (hmm : m * m' % 156 = 1) {n : ℤ} {t : ℕ}
    (hQ : m • Q = n • G + t • T) :
    red Q = red (((m' : ℤ) * n) • G + (m' * t) • T) := by
  have kill := killedBy_spec h2 hk (red Q)
  have h1 : (m * m') • red Q = red Q := by
    conv_lhs => rw [← Nat.mod_add_div (m * m') 156, hmm, add_nsmul, one_nsmul, mul_nsmul, kill,
      nsmul_zero, add_zero]
  have h2' : m' • (n • G + t • T) = ((m' : ℤ) * n) • G + (m' * t) • T := by
    have e1 : m' • (n • G) = ((m' : ℤ) * n) • G := by rw [← natCast_zsmul, smul_smul]
    rw [nsmul_add, e1, smul_smul]
  rw [← h1, mul_nsmul, ← map_nsmul, hQ, ← map_nsmul, h2']

/-- **Exclusion of `(7,1,8)` from rank, torsion and reduction.** If `E(ℚ)` has rank at most one
in the sense that every point has a positive multiple in `ℤG + ℕT`, every torsion point is a
multiple of `T`, and reduction at 5, 17, 43 and 163 is a homomorphism with the standard formula,
then no primitive scale-133 row has exclusive decomposition `(7,1,8)`. Saturation at 2, 3 and 13
is certified here by reductions. -/
theorem not_781_of_rank (hFI : FiniteIndex) (hTor : TorsionT) (h5 : ReductionHom 5)
    (h17 : ReductionHom 17) (h43 : ReductionHom 43) (h163 : ReductionHom 163)
    {a b c w h P0 P1 P2 : ℕ} (hab : a < b) (hbc : b < c) (cop : a.Coprime w)
    (hb : b ^ 3 = a ^ 3 + 152551 * w ^ 3) (hc : c ^ 3 = a ^ 3 + 8727992 * w ^ 3) (hh : 0 < h)
    (q2 : 0 < P2) (e0 : b - a = h * (7 * P0 ^ 3)) (e1 : c - b = h * (1 * P1 ^ 3))
    (e2 : c - a = h * (8 * P2 ^ 3)) (c02 : Nat.Coprime (7 * P0 ^ 3) (8 * P2 ^ 3))
    (c12 : Nat.Coprime (1 * P1 ^ 3) (8 * P2 ^ 3)) : False := by
  have hsum : h * (7 * P0 ^ 3) + h * (1 * P1 ^ 3) = h * (8 * P2 ^ 3) := by
    rw [← e0, ← e1, ← e2]; omega
  have heq : 7 * P0 ^ 3 + P1 ^ 3 = 8 * P2 ^ 3 := by
    rw [← mul_add] at hsum
    have := Nat.eq_of_mul_eq_mul_left hh hsum
    simpa using this
  have cop' : Nat.Coprime (7 * P0 * P1) P2 := by
    have a1 : Nat.Coprime (7 * P0) P2 := Nat.Coprime.coprime_dvd_left
      (Nat.mul_dvd_mul_left 7 (dvd_pow_self P0 (by norm_num)))
      (Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self P2 (by norm_num)) 8) c02)
    have a2 : Nat.Coprime P1 P2 := Nat.Coprime.coprime_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self P1 (by norm_num)) 1)
      (Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self P2 (by norm_num)) 8) c12)
    exact Nat.Coprime.mul_left a1 a2
  have u5 := row_u (ℓ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rowU5 hab hbc cop hb hc hh e0 e2 c02
  have u163 := row_u (ℓ := 163) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rowU163 hab hbc cop hb hc hh e0 e2 c02
  obtain ⟨m, hm0, hcop, n, t, hQ⟩ := gen_coprime hFI hTor h5 h17 h43 (Qpt q2 heq)
  set m' := m ^ (Nat.totient 156 - 1)
  have hmm : m * m' % 156 = 1 := by
    have ht : 0 < Nat.totient 156 := Nat.totient_pos.mpr (by norm_num)
    rw [show m * m' = m ^ Nat.totient 156 by rw [← pow_succ', Nat.sub_add_cancel ht]]
    exact Nat.ModEq.pow_totient hcop
  obtain ⟨red5, hf5⟩ := h5
  obtain ⟨red163, hf163⟩ := h163
  have m5 := Q_mem (ℓ := 5) (by norm_num) (by norm_num) hf5 q2 heq cop' u5
  have m163 := Q_mem (ℓ := 163) (by norm_num) (by norm_num) hf163 q2 heq cop' u163
  rw [red_of_coprime (by norm_num) killed.1 hmm hQ,
    red_decomp (by norm_num) hf5 (by norm_num) periods.1 periods.2.1] at m5
  rw [red_of_coprime (by norm_num) killed.2 hmm hQ,
    red_decomp (by norm_num) hf163 (by norm_num) periods.2.2.1 periods.2.2.2] at m163
  have hm : (((m' : ℤ) * n) % (78 : ℕ)).toNat < 78 := by omega
  have ht : (((m' * t : ℕ) : ℤ) % 3).toNat < 3 := by omega
  have hs := List.all_eq_true.mp
    (List.all_eq_true.mp sieve781 _ (List.mem_range.mpr hm)) _ (List.mem_range.mpr ht)
  rw [List.contains_iff_mem.mpr m5, List.contains_iff_mem.mpr m163] at hs
  exact absurd hs (by decide)

end OMA.SemiMagicCubes.ExclusiveDiagonalMW

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalMW.coords_add
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalMW.sieve781
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalMW.not_781
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalMW.gen_coprime
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalMW.not_781_of_rank
