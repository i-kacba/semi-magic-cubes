import SuppliedFirstCurve
import RatioThreeDescent
import RectangleGapRatio

/-!
# A parametric 3-isogeny descent for the rectangle quotients `E(m, n)`

`RectangleQuotient.PositivePoint m n` is the curve `E(a, b) : Y² = X³ + (aX + b)²` with
`a = 3n`, `b = 4nm²`. This file proves the complete descent once, for all parameters, and
isolates exactly what depends on `(m, n)`.

**Generic, for all `a, b`** (`Wab a b`, Mathlib's group law):
* `triple_some`: `x(3P) ψ₃(x)² = φ₃(x)` with explicit `ψ₃, φ₃` in `a, b`;
* `T = (0, b)` is 3-torsion and `add_T`: `δ(P + T) x³ = −(2b)² δ(P)`, `δ = y − ax − b`.

**Termination, for the 3-adic family** `‖a/3‖₃ ≤ 1`, `‖b/9‖₃ = 1`
(for `a = 3n`, `b = 4nm²`: `v₃(n) + 2v₃(m) = 2`, `v₃(n) ≥ 0`):
* `big_case`, `small_case`, `no_valuation_one`: the three 3-adic residue classes, with
  certificates uniform in `a, b` (weighted homogeneity of `φ₃`);
* `tripling_bound`: `‖x(3P)‖₃ ≥ 9·max(1, ‖x(P)‖₃)` off the 3-torsion, and `three_torsion_iff`.

**The cover**, for integers `n, m`: `H : t³ − v³ − 6ntvw = 8nm²w³`, `L₁ = (v − 2nw) + (t + v)ζ`,
`κ = 8n(m² − n²)`; `D1_eq`, `E_point`, the degree-15 identity `composite` (one cofactor for all
`n, m`), `triple_of_trivial_class`: a trivial φ-class gives `Q` with `x(3Q) = tv/w²`.

**Reduction** (`no_positivePoint_of`): `¬ PositivePoint m n` follows from
* `S1 n m`: every point has `δ ∈ {1, 2b, (2b)²}·ℚ*³` (the φ̂-Selmer condition), and
* `S2 n m`: every primitive point of `H` with `w ≠ 0` has `L₁ = s(√−3)^j γ³` (the φ-condition).

**Uniform certificates.**
* `delta_val_crit`: `3 ∣ v_p(δ)` at a prime `p` as soon as `c₂ ≤ 2c₁` and `3 ∣ c₁ + c₂` for
  `c₁ = v_p(6n)`, `c₂ = v_p(4m²/3)`; `S1_cube`: hence `S1 (k³) 3` for every `k` prime to 3.
* `class_inert`: if no prime `≡ 1 (mod 3)` divides `κ`, then `L₁ = s ζ^i (√−3)^j γ³`.
* `local3`: if `3 ∤ n` and `3 ∥ m`, the 3-adic condition forces `i = 0`.

**Family theorem** (`family_three_cube`): for every integer `k` with `3 ∤ k` such that no prime
`≡ 1 (mod 3)` divides `k(9 − k⁶)`, `E(3, k³)` has only its 3-torsion, and the perpendicular gap
ratios `3/k³` and `k³/3` are impossible in every sorted rational cube grid (`grid_three_cube`).
Members: `k = 1, 2, 11, 17, 23, 41, 46, 80, 82, 173, …`; `k = 2` (ratio `3/8`) is new.
-/

namespace OMA.SemiMagicCubes.RatioDescentFamily

open WeierstrassCurve WeierstrassCurve.Affine RectangleQuotientRankDual NumberField
open RatioThreeTripling (N_three N_pow N_unit dom N_one_add N_pos N_eq_zpow)
open SuppliedFirstCurve (TriplingBound divisible_eq_zero_of torsion_of_weak3_of)

local notation "N" => padicNorm 3

/-! ## 3-adic integrality -/

/-- `q` is a 3-adic integer. -/
def I (q : ℚ) : Prop := N q ≤ 1

lemma I_add {p q : ℚ} (hp : I p) (hq : I q) : I (p + q) :=
  padicNorm.nonarchimedean.trans (max_le hp hq)

lemma I_mul {p q : ℚ} (hp : I p) (hq : I q) : I (p * q) := by
  unfold I; rw [padicNorm.mul]; exact mul_le_one₀ hp (padicNorm.nonneg _) hq

lemma I_neg {p : ℚ} (hp : I p) : I (-p) := by unfold I; rwa [padicNorm.neg]

lemma I_sub {p q : ℚ} (hp : I p) (hq : I q) : I (p - q) := by
  rw [sub_eq_add_neg]; exact I_add hp (I_neg hq)

lemma I_pow {p : ℚ} (hp : I p) (k : ℕ) : I (p ^ k) := by
  unfold I; rw [N_pow]; exact pow_le_one₀ (padicNorm.nonneg _) hp

lemma I_ofNat (k : ℕ) [k.AtLeastTwo] : I (OfNat.ofNat k : ℚ) := by
  unfold I
  have := padicNorm.of_nat (p := 3) (OfNat.ofNat k)
  rwa [Nat.cast_ofNat] at this

lemma I_one : I 1 := by unfold I; rw [padicNorm.one]

lemma I_intCast (z : ℤ) : I (z : ℚ) := padicNorm.of_int z

/-- Closes `I e` for a polynomial expression `e` in 3-adic integers. -/
macro "int3" : tactic => `(tactic| repeat' (first
  | (with_reducible assumption)
  | (exact I_one)
  | (with_reducible apply I_add)
  | (with_reducible apply I_sub)
  | (with_reducible apply I_mul)
  | (with_reducible apply I_neg)
  | (with_reducible apply I_pow)
  | (with_reducible_and_instances apply I_ofNat)))

/-- `1 + c` is a 3-adic unit when `‖c‖ < 1`. -/
lemma N_one_add_small {c : ℚ} (hc : N c < 1) : N (1 + c) = 1 := by
  rw [dom (by rw [padicNorm.one]; exact hc), padicNorm.one]

lemma N_pow3_mul {k : ℕ} {u : ℚ} (hu : I u) : N (3 ^ k * u) ≤ 3⁻¹ ^ k := by
  rw [padicNorm.mul, N_pow, N_three]
  exact mul_le_of_le_one_right (by positivity) hu

lemma small_unit {k : ℕ} (hk : 1 ≤ k) {u : ℚ} (hu : I u) : N (1 + 3 ^ k * u) = 1 := by
  have h : (3⁻¹ : ℚ) ^ k < 1 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by norm_num)
  exact N_one_add_small ((N_pow3_mul hu).trans_lt h)

/-! ## The curve `Y² = X³ + (aX + b)²` and tripling -/

/-- `Y² = X³ + (aX + b)²`. -/
abbrev Wab (a b : ℚ) : WeierstrassCurve ℚ := ⟨0, a ^ 2, 0, 2 * a * b, b ^ 2⟩

def f (a b x : ℚ) : ℚ := x ^ 3 + (a * x + b) ^ 2

/-- The 3-division polynomial (`b₈ = 0`). -/
def psi3 (a b x : ℚ) : ℚ := 3 * x ^ 4 + 4 * a ^ 2 * x ^ 3 + 12 * a * b * x ^ 2 + 12 * b ^ 2 * x

/-- `φ₃ = xψ₃² − ψ₂ψ₄`. -/
def phi3 (a b x : ℚ) : ℚ :=
  x ^ 9 - 24 * a * b * x ^ 7 - (16 * a ^ 3 * b + 96 * b ^ 2) * x ^ 6 - 96 * a ^ 2 * b ^ 2 * x ^ 5 -
    48 * a * b ^ 3 * x ^ 4 + (64 * a ^ 3 * b ^ 3 + 48 * b ^ 4) * x ^ 3 +
    192 * a ^ 2 * b ^ 4 * x ^ 2 + 192 * a * b ^ 5 * x + 64 * b ^ 6

section Curve

variable {a b : ℚ}

theorem equation_iff (x y : ℚ) : (Wab a b).toAffine.Equation x y ↔ y ^ 2 = f a b x := by
  rw [Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + a ^ 2 * x ^ 2 + 2 * a * b * x + b ^ 2 ↔ _
  unfold f
  constructor <;> intro h <;> linear_combination h

theorem disc_eq : (Wab a b).Δ = 16 * b ^ 3 * (4 * a ^ 3 - 27 * b) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem nonsingular_of (hΔ : (Wab a b).Δ ≠ 0) {x y : ℚ} (h : y ^ 2 = f a b x) :
    (Wab a b).toAffine.Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ((equation_iff x y).mpr h)

theorem negY_eq (x y : ℚ) : (Wab a b).toAffine.negY x y = -y := by
  simp only [Affine.negY]; ring

theorem three_nsmul (P : (Wab a b).toAffine.Point) : (3 : ℕ) • P = P + P + P := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]

/-- Tripling: `x(3P) ψ₃(x)² = φ₃(x)`, from Mathlib's chord-tangent formulas. -/
theorem triple_some {x y : ℚ} (h : (Wab a b).toAffine.Nonsingular x y) (hy : y ≠ 0)
    (hψ : psi3 a b x ≠ 0) :
    ∃ (x' y' : ℚ) (h' : (Wab a b).toAffine.Nonsingular x' y'),
      (3 : ℕ) • Point.some x y h = Point.some x' y' h' ∧ x' * psi3 a b x ^ 2 = phi3 a b x := by
  have heq : y ^ 2 = f a b x := (equation_iff x y).mp h.1
  have hf : f a b x ≠ 0 := heq ▸ pow_ne_zero 2 hy
  have hneg : y ≠ (Wab a b).toAffine.negY x y := by
    rw [negY_eq]; intro h'; apply hy; linarith
  have hℓ : (Wab a b).toAffine.slope x x y y =
      (3 * x ^ 2 + 2 * a ^ 2 * x + 2 * a * b) / (2 * y) := by
    rw [slope_of_Y_ne rfl hneg, negY_eq]
    change (3 * x ^ 2 + 2 * a ^ 2 * x + 2 * a * b - 0 * y) / (y - -y) = _
    congr 1 <;> ring
  have hx₂ : (Wab a b).toAffine.addX x x ((Wab a b).toAffine.slope x x y y) =
      ((3 * x ^ 2 + 2 * a ^ 2 * x + 2 * a * b) / (2 * y)) ^ 2 - a ^ 2 - 2 * x := by
    rw [hℓ]; simp only [Affine.addX]; ring
  have hy₂ : (Wab a b).toAffine.addY x x y ((Wab a b).toAffine.slope x x y y) =
      -((3 * x ^ 2 + 2 * a ^ 2 * x + 2 * a * b) / (2 * y) *
        ((Wab a b).toAffine.addX x x ((Wab a b).toAffine.slope x x y y) - x) + y) := by
    rw [Affine.addY, negY_eq, hℓ]; simp only [Affine.negAddY]
  have hd : (Wab a b).toAffine.addX x x ((Wab a b).toAffine.slope x x y y) - x =
      -psi3 a b x / (4 * f a b x) := by
    rw [hx₂, div_pow, mul_pow, heq]
    field_simp
    simp only [psi3, f]
    ring
  have hdne : (Wab a b).toAffine.addX x x ((Wab a b).toAffine.slope x x y y) ≠ x := by
    intro h'
    have : -psi3 a b x / (4 * f a b x) = 0 := by rw [← hd, h', sub_self]
    rcases div_eq_zero_iff.mp this with h0 | h0
    · exact hψ (neg_eq_zero.mp h0)
    · exact hf (by linarith)
  rw [three_nsmul, Point.add_self_of_Y_ne hneg, Point.add_of_X_ne hdne]
  refine ⟨_, _, _, rfl, ?_⟩
  rw [slope_of_X_ne hdne]
  generalize (Wab a b).toAffine.addY x x y ((Wab a b).toAffine.slope x x y y) = y₂ at hy₂ ⊢
  generalize (Wab a b).toAffine.addX x x ((Wab a b).toAffine.slope x x y y) = x₂ at hd hy₂ ⊢
  simp only [Affine.addX]
  have hℓ' : (y₂ - y) / (x₂ - x) =
      -((3 * x ^ 2 + 2 * a ^ 2 * x + 2 * a * b) / (2 * y)) + 8 * y * f a b x / psi3 a b x := by
    rw [hy₂, hd]
    field_simp
    ring
  have hx₂' : x₂ = x - psi3 a b x / (4 * f a b x) := by linear_combination hd
  have hsq : (-((3 * x ^ 2 + 2 * a ^ 2 * x + 2 * a * b) / (2 * y)) +
      8 * y * f a b x / psi3 a b x) ^ 2 =
      (3 * x ^ 2 + 2 * a ^ 2 * x + 2 * a * b) ^ 2 / (4 * f a b x) -
        8 * (3 * x ^ 2 + 2 * a ^ 2 * x + 2 * a * b) * f a b x / psi3 a b x +
          64 * f a b x ^ 3 / psi3 a b x ^ 2 := by
    have e : (-((3 * x ^ 2 + 2 * a ^ 2 * x + 2 * a * b) / (2 * y)) +
        8 * y * f a b x / psi3 a b x) ^ 2 =
        (3 * x ^ 2 + 2 * a ^ 2 * x + 2 * a * b) ^ 2 / (4 * y ^ 2) -
          8 * (3 * x ^ 2 + 2 * a ^ 2 * x + 2 * a * b) * f a b x / psi3 a b x +
            64 * y ^ 2 * f a b x ^ 2 / psi3 a b x ^ 2 := by
      field_simp
      ring
    rw [e, heq]
    ring
  rw [hℓ', hsq, hx₂']
  field_simp
  simp only [psi3, phi3, f]
  ring

/-- The points `(0, ±b)` are 3-torsion. -/
theorem triple_zero_abscissa (hb : b ≠ 0) {y : ℚ} (h : (Wab a b).toAffine.Nonsingular 0 y) :
    (3 : ℕ) • Point.some 0 y h = 0 := by
  have heq : y ^ 2 = b ^ 2 := by
    have := (equation_iff 0 y).mp h.1; simp only [f] at this; linarith
  have hy : y ≠ 0 := by
    rintro rfl
    apply hb
    have h0 : b ^ 2 = 0 := by rw [← heq]; ring
    exact pow_eq_zero_iff two_ne_zero |>.mp h0
  have hneg : y ≠ (Wab a b).toAffine.negY 0 y := by
    rw [negY_eq]; intro h'; apply hy; linarith
  rw [three_nsmul, Point.add_self_of_Y_ne hneg]
  have hℓ : (Wab a b).toAffine.slope 0 0 y y = a * b / y := by
    rw [slope_of_Y_ne rfl hneg, negY_eq]
    change (3 * 0 ^ 2 + 2 * a ^ 2 * 0 + 2 * a * b - 0 * y) / (y - -y) = _
    field_simp
    ring
  have hx : (Wab a b).toAffine.addX 0 0 ((Wab a b).toAffine.slope 0 0 y y) = 0 := by
    rw [hℓ]; simp only [Affine.addX]
    change (a * b / y) ^ 2 + 0 * (a * b / y) - a ^ 2 - 0 - 0 = 0
    field_simp
    linear_combination -a ^ 2 * heq
  apply Point.add_of_Y_eq hx
  rw [Affine.addY, hx, negY_eq, negY_eq]
  simp only [Affine.negAddY, hx]
  ring

/-- `δ(P + T) x³ = −(2b)² δ(P)` for `T = (0, b)` and `δ = y − ax − b`. -/
theorem add_T {x y : ℚ} (h : (Wab a b).toAffine.Nonsingular x y) (hx : x ≠ 0)
    (hT : (Wab a b).toAffine.Nonsingular 0 b) :
    ∃ (x' y' : ℚ) (h' : (Wab a b).toAffine.Nonsingular x' y'),
      Point.some x y h + Point.some 0 b hT = Point.some x' y' h' ∧
        (y' - a * x' - b) * x ^ 3 = -(2 * b) ^ 2 * (y - a * x - b) := by
  have heq : y ^ 2 = f a b x := (equation_iff x y).mp h.1
  rw [Point.add_of_X_ne hx]
  refine ⟨_, _, _, rfl, ?_⟩
  rw [slope_of_X_ne hx]
  simp only [Affine.addY, Affine.negAddY, Affine.addX, negY_eq]
  generalize hl : (y - b) / (x - 0) = l
  have hy : y = l * x + b := by rw [← hl, sub_zero]; field_simp; ring
  subst hy
  have hq : l ^ 2 * x + 2 * b * l - x ^ 2 - a ^ 2 * x - 2 * a * b = 0 := by
    have h1 : x * (l ^ 2 * x + 2 * b * l - x ^ 2 - a ^ 2 * x - 2 * a * b) = 0 := by
      simp only [f] at heq; linear_combination heq
    exact (mul_eq_zero.mp h1).resolve_left hx
  linear_combination ((-l - a) * x ^ 2 + 2 * b * x) * hq

end Curve

/-! ## Termination for the 3-adic family `‖a/3‖ ≤ 1`, `‖b/9‖ = 1` -/

section Adic

variable {a b : ℚ} (hα : N (a / 3) ≤ 1) (hβ : N (b / 9) = 1)
include hα hβ

theorem big_case {x : ℚ} (hx : 1 ≤ N x) :
    N (f a b x) = N x ^ 3 ∧ N (psi3 a b x) = N x ^ 4 / 3 ∧ N (phi3 a b x) = N x ^ 9 := by
  have hx0 : x ≠ 0 := by rintro rfl; rw [padicNorm.zero] at hx; norm_num at hx
  obtain ⟨s, hs⟩ : ∃ s, s = x⁻¹ := ⟨_, rfl⟩
  obtain ⟨α, hαd⟩ : ∃ α, α = a / 3 := ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β, β = b / 9 := ⟨_, rfl⟩
  have ha : a = 3 * α := by rw [hαd]; ring
  have hb : b = 9 * β := by rw [hβd]; ring
  have Iα : I α := by rw [hαd]; exact hα
  have Iβ : I β := by rw [hβd]; exact le_of_eq hβ
  have Is : I s := by
    unfold I; rw [hs, ← one_div, padicNorm.div, padicNorm.one]
    exact div_le_one_of_le₀ hx (padicNorm.nonneg _)
  have hxs : x * s = 1 := by rw [hs]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have e : f a b x = x ^ 3 * (1 + 3 ^ 2 * (s * (α ^ 2 + 6 * α * β * s + 9 * β ^ 2 * s ^ 2))) := by
      simp only [f, ha, hb, hs]; field_simp; ring
    have hu : I (s * (α ^ 2 + 6 * α * β * s + 9 * β ^ 2 * s ^ 2)) := by int3
    rw [e, padicNorm.mul, N_pow, small_unit (k := 2) (by norm_num) hu, mul_one]
  · have e : psi3 a b x =
        3 * x ^ 4 * (1 + 3 ^ 1 * (s * (4 * α ^ 2 + 36 * α * β * s + 108 * β ^ 2 * s ^ 2))) := by
      simp only [psi3, ha, hb, hs]; field_simp; ring
    have hu : I (s * (4 * α ^ 2 + 36 * α * β * s + 108 * β ^ 2 * s ^ 2)) := by int3
    rw [e, padicNorm.mul, padicNorm.mul, N_three, N_pow, small_unit (k := 1) (le_refl 1) hu]
    ring
  · have e : phi3 a b x = x ^ 9 * (1 + 3 ^ 4 * (s ^ 2 * (419904 * β ^ 6 * s ^ 7 +
        419904 * β ^ 5 * α * s ^ 6 + 139968 * β ^ 4 * α ^ 2 * s ^ 5 +
        (15552 * β ^ 3 * α ^ 3 + 3888 * β ^ 4) * s ^ 4 - 1296 * β ^ 3 * α * s ^ 3 -
        864 * β ^ 2 * α ^ 2 * s ^ 2 - (48 * β * α ^ 3 + 96 * β ^ 2) * s - 8 * β * α))) := by
      simp only [phi3, ha, hb, hs]; field_simp; ring
    have hu : I (s ^ 2 * (419904 * β ^ 6 * s ^ 7 +
        419904 * β ^ 5 * α * s ^ 6 + 139968 * β ^ 4 * α ^ 2 * s ^ 5 +
        (15552 * β ^ 3 * α ^ 3 + 3888 * β ^ 4) * s ^ 4 - 1296 * β ^ 3 * α * s ^ 3 -
        864 * β ^ 2 * α ^ 2 * s ^ 2 - (48 * β * α ^ 3 + 96 * β ^ 2) * s - 8 * β * α)) := by int3
    rw [e, padicNorm.mul, N_pow, small_unit (k := 4) (by norm_num) hu, mul_one]

/-- `v₃(x) = 1` does not occur. -/
theorem no_valuation_one {x y : ℚ} (h : y ^ 2 = f a b x) : N x ≠ 3⁻¹ := by
  intro hx
  have hx0 : x ≠ 0 := by rintro rfl; rw [padicNorm.zero] at hx; norm_num at hx
  obtain ⟨t, ht⟩ : ∃ t, t = x / 3 := ⟨_, rfl⟩
  obtain ⟨α, hαd⟩ : ∃ α, α = a / 3 := ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β, β = b / 9 := ⟨_, rfl⟩
  have Iα : I α := by rw [hαd]; exact hα
  have Iβ : I β := by rw [hβd]; exact le_of_eq hβ
  have hNt : N t = 1 := by rw [ht, padicNorm.div, hx, N_three]; norm_num
  have It : I t := le_of_eq hNt
  have e : f a b x = 3 ^ 3 * (t ^ 3 + 3 * (α * t + β) ^ 2) := by
    have hx' : x = 3 * t := by rw [ht]; ring
    have ha : a = 3 * α := by rw [hαd]; ring
    have hb : b = 9 * β := by rw [hβd]; ring
    simp only [f, hx', ha, hb]; ring
  have hu : N ((α * t + β) ^ 2) ≤ 1 := by have : I ((α * t + β) ^ 2) := by int3
                                          exact this
  have hlt : N (3 * (α * t + β) ^ 2) < N (t ^ 3) := by
    rw [N_pow, hNt, one_pow, padicNorm.mul, N_three]
    calc 3⁻¹ * N ((α * t + β) ^ 2) ≤ 3⁻¹ * 1 := mul_le_mul_of_nonneg_left hu (by norm_num)
      _ < 1 := by norm_num
  have hin : N (t ^ 3 + 3 * (α * t + β) ^ 2) = 1 := by rw [dom hlt, N_pow, hNt, one_pow]
  have hf : N (f a b x) = 3⁻¹ ^ 3 := by
    rw [e, padicNorm.mul, N_pow, N_three, hin, mul_one]
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [← h, zero_pow two_ne_zero, padicNorm.zero] at hf; norm_num at hf
  rw [← h, N_pow, N_eq_zpow hy0, ← zpow_natCast, ← zpow_mul,
    show (3⁻¹ : ℚ) ^ 3 = 3 ^ (-3 : ℤ) by norm_num] at hf
  have := zpow_right_injective₀ (a := (3 : ℚ)) (by norm_num) (by norm_num) hf
  omega

/-- The class reducing to the cusp, `v₃(x) ≥ 2`. -/
theorem small_case {x y : ℚ} (h : y ^ 2 = f a b x) (hx0 : x ≠ 0) (hx : N x < 1) :
    N x ≤ 9⁻¹ ∧ N (f a b x) = 3⁻¹ ^ 4 ∧ N (psi3 a b x) = N x / 243 ∧
      N (phi3 a b x) = 3⁻¹ ^ 12 := by
  have hv : 2 ≤ padicValRat 3 x := by
    have h1 := N_eq_zpow hx0
    have hlt : -padicValRat 3 x < 0 := by
      rw [h1, ← zpow_zero (3 : ℚ)] at hx
      exact (zpow_lt_zpow_iff_right₀ (by norm_num)).mp hx
    have hne : padicValRat 3 x ≠ 1 := by
      intro h1'
      apply no_valuation_one hα hβ h
      rw [h1, h1']; norm_num
    omega
  have hN : N x ≤ 9⁻¹ := by
    rw [N_eq_zpow hx0, show (9⁻¹ : ℚ) = 3 ^ (-2 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, t = x / 9 := ⟨_, rfl⟩
  obtain ⟨α, hαd⟩ : ∃ α, α = a / 3 := ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β, β = b / 9 := ⟨_, rfl⟩
  have Iα : I α := by rw [hαd]; exact hα
  have Nβ : N β = 1 := by rw [hβd]; exact hβ
  have Iβ : I β := le_of_eq Nβ
  have hx' : x = 9 * t := by rw [ht]; ring
  have ha : a = 3 * α := by rw [hαd]; ring
  have hb : b = 9 * β := by rw [hβd]; ring
  have h9 : N (9 : ℚ) = 9⁻¹ := by
    rw [show (9 : ℚ) = 3 ^ 2 by norm_num, N_pow, N_three]; norm_num
  have hNt' : N t = N x * 9 := by
    rw [ht, padicNorm.div, h9, div_inv_eq_mul]
  have It : I t := by unfold I; rw [hNt']; linarith
  have unit_add : ∀ u e : ℚ, N u = 1 → I e → N (u + 3 * e) = 1 := fun u e hu he => by
    have hlt : N (3 * e) < N u := by
      rw [padicNorm.mul, N_three, hu]
      calc 3⁻¹ * N e ≤ 3⁻¹ * 1 := mul_le_mul_of_nonneg_left he (by norm_num)
        _ < 1 := by norm_num
    rw [dom hlt, hu]
  have Nβ2 : N (β ^ 2) = 1 := by rw [N_pow, Nβ, one_pow]
  refine ⟨hN, ?_, ?_, ?_⟩
  · have e : f a b x = 3 ^ 4 * (β ^ 2 + 3 * (3 * t ^ 3 + 3 * α ^ 2 * t ^ 2 + 2 * α * β * t)) := by
      simp only [f, hx', ha, hb]; ring
    rw [e, padicNorm.mul, N_pow, N_three, unit_add _ _ Nβ2 (by int3), mul_one]
  · have e : psi3 a b x =
        3 ^ 7 * t * (4 * β ^ 2 + 3 * (3 * t ^ 3 + 4 * α ^ 2 * t ^ 2 + 4 * α * β * t)) := by
      simp only [psi3, hx', ha, hb]; ring
    have N4' : N (4 : ℚ) = 1 := N_unit 4 (by decide) (by norm_num)
    have N4 : N (4 * β ^ 2) = 1 := by rw [padicNorm.mul, Nβ2, mul_one, N4']
    rw [e, padicNorm.mul, padicNorm.mul, N_pow, N_three, unit_add _ _ N4 (by int3), hNt']
    ring
  · have e : phi3 a b x = 3 ^ 12 * (64 * β ^ 6 + 3 * ((576 * t ^ 3 * β ^ 3 - 1296 * t ^ 6 * β) *
        α ^ 3 + (576 * t ^ 2 * β ^ 4 - 2592 * t ^ 5 * β ^ 2) * α ^ 2 +
        (192 * t * β ^ 5 - 432 * t ^ 4 * β ^ 3 - 1944 * t ^ 7 * β) * α +
        (144 * t ^ 3 * β ^ 4 - 2592 * t ^ 6 * β ^ 2 + 243 * t ^ 9))) := by
      simp only [phi3, hx', ha, hb]; ring
    have N64' : N (64 : ℚ) = 1 := N_unit 64 (by decide) (by norm_num)
    have N64 : N (64 * β ^ 6) = 1 := by rw [padicNorm.mul, N_pow, Nβ, one_pow, mul_one, N64']
    rw [e, padicNorm.mul, N_pow, N_three, unit_add _ _ N64 (by int3), mul_one]

/-- Off the 3-torsion, `ψ₃(x) ≠ 0` and `y ≠ 0`. -/
theorem psi3_f_ne_zero {x y : ℚ} (heq : y ^ 2 = f a b x) (hx0 : x ≠ 0) :
    psi3 a b x ≠ 0 ∧ f a b x ≠ 0 := by
  have hNx := N_pos hx0
  by_cases hbig : 1 ≤ N x
  · obtain ⟨hf, hψ, -⟩ := big_case hα hβ hbig
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rw [h0, padicNorm.zero] at hψ; have := pow_pos hNx 4; linarith
    · rw [h0, padicNorm.zero] at hf; have := pow_pos hNx 3; linarith
  · obtain ⟨-, hf, hψ, -⟩ := small_case hα hβ heq hx0 (not_le.mp hbig)
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · rw [h0, padicNorm.zero] at hψ; linarith [div_pos hNx (by norm_num : (0:ℚ) < 243)]
    · rw [h0, padicNorm.zero] at hf; norm_num at hf

theorem triple_of_ne_zero {x y : ℚ} (h : (Wab a b).toAffine.Nonsingular x y) (hx0 : x ≠ 0) :
    ∃ (x' y' : ℚ) (h' : (Wab a b).toAffine.Nonsingular x' y'),
      (3 : ℕ) • Point.some x y h = Point.some x' y' h' ∧ x' * psi3 a b x ^ 2 = phi3 a b x := by
  have heq : y ^ 2 = f a b x := (equation_iff x y).mp h.1
  have key := psi3_f_ne_zero hα hβ heq hx0
  have hy : y ≠ 0 := by rintro rfl; exact key.2 (by rw [← heq]; ring)
  exact triple_some h hy key.1

omit hα in
theorem b_ne_zero : b ≠ 0 := by
  rintro rfl; rw [zero_div, padicNorm.zero] at hβ; norm_num at hβ

/-- **The tripling bound** for the whole 3-adic family. -/
theorem tripling_bound : TriplingBound (Wab a b) := by
  intro x y h
  by_cases hx0 : x = 0
  · subst hx0; exact Or.inl (triple_zero_abscissa (b_ne_zero hβ) h)
  right
  have heq : y ^ 2 = f a b x := (equation_iff x y).mp h.1
  have hNx := N_pos hx0
  obtain ⟨x', y', h', he, hx'⟩ := triple_of_ne_zero hα hβ h hx0
  refine ⟨x', y', h', he, ?_⟩
  by_cases hbig : 1 ≤ N x
  · obtain ⟨-, hψ, hφ⟩ := big_case hα hβ hbig
    have key : N x' * (N x ^ 4 / 3) ^ 2 = N x ^ 9 := by
      rw [← hψ, ← hφ, ← N_pow, ← padicNorm.mul, hx']
    have h8 : 0 < N x ^ 8 := pow_pos hNx 8
    have : N x ^ 8 * (N x' - 9 * N x) = 0 := by linear_combination 9 * key
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · rw [max_eq_right hbig]; linarith
  · replace hbig := not_le.mp hbig
    obtain ⟨hN9, -, hψ, hφ⟩ := small_case hα hβ heq hx0 hbig
    have key : N x' * (N x / 243) ^ 2 = 3⁻¹ ^ 12 := by
      rw [← hψ, ← hφ, ← N_pow, ← padicNorm.mul, hx']
    rw [max_eq_left hbig.le]
    by_contra hlt
    replace hlt := not_le.mp hlt
    have hc : 0 < (N x / 243) ^ 2 := by positivity
    have h1 : N x' * (N x / 243) ^ 2 < 9 * (N x / 243) ^ 2 := by nlinarith
    have h2 : 9 * (N x / 243) ^ 2 ≤ 3⁻¹ ^ 12 := by
      have : N x ^ 2 ≤ 9⁻¹ ^ 2 := pow_le_pow_left₀ hNx.le hN9 2
      norm_num at this ⊢; nlinarith
    linarith

theorem three_torsion_iff {x y : ℚ} (h : (Wab a b).toAffine.Nonsingular x y) :
    (3 : ℕ) • Point.some x y h = 0 ↔ x = 0 := by
  constructor
  · intro h3
    by_contra hx0
    obtain ⟨x', y', h', he, -⟩ := triple_of_ne_zero hα hβ h hx0
    rw [he] at h3
    exact Point.some_ne_zero h' h3
  · rintro rfl; exact triple_zero_abscissa (b_ne_zero hβ) h

end Adic

/-! ## The cover `H : t³ − v³ − 6ntvw = 2bw³` and division by `φ` -/

/-- `L₁ = (v − 2nw) + (t + v)ζ`. -/
def L1 (n t v w : ℤ) : ℤ × ℤ := (v - 2 * n * w, t + v)

/-- The cover `H = E/⟨T⟩` of `E(3n, b)`. -/
def OnH (n b t v w : ℤ) : Prop := t ^ 3 - v ^ 3 - 6 * n * t * v * w = 2 * b * w ^ 3

/-- `L₀ · N(L₁) = κw³ + H`, `κ = 2b − 8n³`. -/
theorem norm_L1 (n b t v w : ℤ) :
    (t - v - 2 * n * w) * znorm (L1 n t v w) =
      (2 * b - 8 * n ^ 3) * w ^ 3 + (t ^ 3 - v ^ 3 - 6 * n * t * v * w - 2 * b * w ^ 3) := by
  simp only [znorm, L1]; ring

/-- The cubic model `D₁` of `E`. -/
def D1 (n b F G M : ℚ) : ℚ :=
  (3 * F ^ 2 * G - 3 * F * G ^ 2 - 2 * (F ^ 3 + G ^ 3 - 3 * F * G ^ 2)) -
    6 * n * (F ^ 2 - F * G + G ^ 2) * M - (2 * b - 8 * n ^ 3) * M ^ 3

open RatioThreeDescent (F54 G54) in
/-- `D₁(F, G, w) = H(t, v, w)` and `Γ³ = N(Γ) L₁` for the point attached to `L₁ = s(√−3)^j γ³`. -/
theorem D1_eq {n b t v w s : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hdec : L1 n t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))) :
    D1 n b (F54 s γ j) (G54 s γ j) w = t ^ 3 - v ^ 3 - 6 * n * t * v * w - 2 * b * w ^ 3 ∧
      zcube (F54 s γ j, G54 s γ j) = zsmul (znorm (F54 s γ j, G54 s γ j)) (L1 n t v w) := by
  have h1 : v - 2 * n * w = s * (zmul (sqrt3pow j) (zcube γ)).1 := congrArg Prod.fst hdec
  have h2 : t + v = s * (zmul (sqrt3pow j) (zcube γ)).2 := congrArg Prod.snd hdec
  have hv : v = s * (zmul (sqrt3pow j) (zcube γ)).1 + 2 * n * w := by linarith
  have ht : t = s * (zmul (sqrt3pow j) (zcube γ)).2 - s * (zmul (sqrt3pow j) (zcube γ)).1 -
      2 * n * w := by linarith
  subst hv ht
  obtain ⟨f, g⟩ := γ
  rcases j with ⟨_ | _ | j, hj⟩
  · refine ⟨?_, ?_⟩
    · simp only [D1, F54, G54, zmul, zcube, sqrt3pow, znorm]; push_cast; ring
    · simp only [F54, G54, zmul, zcube, sqrt3pow, znorm, zsmul, L1, Prod.mk.injEq]
      constructor <;> ring
  · refine ⟨?_, ?_⟩
    · simp only [D1, F54, G54, zmul, zcube, sqrt3pow, znorm]; push_cast; ring
    · simp only [F54, G54, zmul, zcube, sqrt3pow, znorm, zsmul, L1, Prod.mk.injEq]
      constructor <;> ring
  · omega

theorem ell_ne_zero {n b F G M : ℚ} (hb : b ≠ 0) (hD : D1 n b F G M = 0) (hM : M ≠ 0) :
    F - 2 * G + 2 * n * M ≠ 0 := by
  intro hl
  have hF : F = 2 * G - 2 * n * M := by linarith
  rw [hF] at hD
  have : -2 * b * M ^ 3 = 0 := by rw [← hD]; simp only [D1]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact hb (by linarith)
  · exact hM (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h)

/-- Division by `φ`: `X = −2bM/ℓ`, `Y = −3bF/ℓ` is a point of `E(3n, b)`. -/
theorem E_point {n b F G M : ℚ} (hD : D1 n b F G M = 0) (hl : F - 2 * G + 2 * n * M ≠ 0) :
    (-3 * b * F / (F - 2 * G + 2 * n * M)) ^ 2 =
      f (3 * n) b (-2 * b * M / (F - 2 * G + 2 * n * M)) := by
  set l := F - 2 * G + 2 * n * M with hldef
  set X := -2 * b * M / l with hXdef
  set Y := -3 * b * F / l with hYdef
  have hX : l * X = -2 * b * M := by rw [hXdef]; field_simp
  have hY : l * Y = -3 * b * F := by rw [hYdef]; field_simp
  have h1 : l ^ 3 * (Y ^ 2 - f (3 * n) b X) = 0 := by
    have e : l ^ 3 * (Y ^ 2 - f (3 * n) b X) = l * (l * Y) ^ 2 - (l * X) ^ 3 -
        l * (3 * n * (l * X) + b * l) ^ 2 := by simp only [f]; ring
    rw [e, hX, hY, hldef]
    simp only [D1] at hD
    linear_combination (-4 * b ^ 2) * hD
  have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 3 hl)
  linear_combination h2

/-- `l⁹ φ₃(X/l)`. -/
def PhiH (a b X l : ℚ) : ℚ :=
  X ^ 9 - 24 * a * b * X ^ 7 * l ^ 2 - (16 * a ^ 3 * b + 96 * b ^ 2) * X ^ 6 * l ^ 3 -
    96 * a ^ 2 * b ^ 2 * X ^ 5 * l ^ 4 - 48 * a * b ^ 3 * X ^ 4 * l ^ 5 +
    (64 * a ^ 3 * b ^ 3 + 48 * b ^ 4) * X ^ 3 * l ^ 6 + 192 * a ^ 2 * b ^ 4 * X ^ 2 * l ^ 7 +
    192 * a * b ^ 5 * X * l ^ 8 + 64 * b ^ 6 * l ^ 9

/-- `l⁴ ψ₃(X/l)`. -/
def PsiH (a b X l : ℚ) : ℚ :=
  3 * X ^ 4 + 4 * a ^ 2 * X ^ 3 * l + 12 * a * b * X ^ 2 * l ^ 2 + 12 * b ^ 2 * X * l ^ 3

theorem phi3_div {a b X l : ℚ} (hl : l ≠ 0) : phi3 a b (X / l) = PhiH a b X l / l ^ 9 := by
  rw [eq_div_iff (pow_ne_zero 9 hl)]
  obtain ⟨x, hxdef⟩ : ∃ x, x = X / l := ⟨_, rfl⟩
  have hx : X = x * l := by rw [hxdef]; field_simp
  rw [← hxdef, hx]; simp only [phi3, PhiH]; ring

theorem psi3_div {a b X l : ℚ} (hl : l ≠ 0) : psi3 a b (X / l) = PsiH a b X l / l ^ 4 := by
  rw [eq_div_iff (pow_ne_zero 4 hl)]
  obtain ⟨x, hxdef⟩ : ∃ x, x = X / l := ⟨_, rfl⟩
  have hx : X = x * l := by rw [hxdef]; field_simp
  rw [← hxdef, hx]; simp only [psi3, PsiH]; ring

/-- **`φ̂ ∘ φ = [3]` in abscissas**, for every `n, b`: on `D₁`, with `N = N(F + Gζ)` and
`(F + Gζ)³ = c₁ + c₂ζ`, `x(3Q)` at `Q = (−2bM/ℓ, ·)` is `(c₂ − c₁ − 2nMN)(c₁ + 2nMN)/(MN)²`. -/
theorem composite {n b F G M : ℚ} (hD : D1 n b F G M = 0) (hl : F - 2 * G + 2 * n * M ≠ 0) :
    phi3 (3 * n) b (-2 * b * M / (F - 2 * G + 2 * n * M)) * (M * (F ^ 2 - F * G + G ^ 2)) ^ 2 =
      psi3 (3 * n) b (-2 * b * M / (F - 2 * G + 2 * n * M)) ^ 2 *
        ((3 * F ^ 2 * G - 3 * F * G ^ 2) - (F ^ 3 - 3 * F * G ^ 2 + G ^ 3) -
          2 * n * M * (F ^ 2 - F * G + G ^ 2)) *
        ((F ^ 3 - 3 * F * G ^ 2 + G ^ 3) + 2 * n * M * (F ^ 2 - F * G + G ^ 2)) := by
  have key : PhiH (3 * n) b (-2 * b * M) (F - 2 * G + 2 * n * M) *
      (M * (F ^ 2 - F * G + G ^ 2)) ^ 2 =
      (F - 2 * G + 2 * n * M) * PsiH (3 * n) b (-2 * b * M) (F - 2 * G + 2 * n * M) ^ 2 *
        ((3 * F ^ 2 * G - 3 * F * G ^ 2) - (F ^ 3 - 3 * F * G ^ 2 + G ^ 3) -
          2 * n * M * (F ^ 2 - F * G + G ^ 2)) *
        ((F ^ 3 - 3 * F * G ^ 2 + G ^ 3) + 2 * n * M * (F ^ 2 - F * G + G ^ 2)) := by
    simp only [D1] at hD
    simp only [PhiH, PsiH]
    linear_combination ((4096*M^8*F^4-8192*M^8*G*F^3+12288*M^8*G^2*F^2-8192*M^8*G^3*F+4096*M^8*G^4)*b^6*n^6+(-18432*M^7*F^5+129024*M^7*G*F^4-350208*M^7*G^2*F^3+479232*M^7*G^3*F^2-368640*M^7*G^4*F+147456*M^7*G^5)*b^6*n^5+(-24576*M^6*F^6+211968*M^6*G*F^5-728064*M^6*G^2*F^4+1277952*M^6*G^3*F^3-1253376*M^6*G^4*F^2+737280*M^6*G^5*F-245760*M^6*G^6)*b^6*n^4+((-2048*M^8*F^4+4096*M^8*G*F^3-6144*M^8*G^2*F^2+4096*M^8*G^3*F-2048*M^8*G^4)*b^7+(-6656*M^5*F^7+71680*M^5*G*F^6-313344*M^5*G^2*F^5+714752*M^5*G^3*F^4-916480*M^5*G^4*F^3+681984*M^5*G^5*F^2-315392*M^5*G^6*F+90112*M^5*G^7)*b^6)*n^3+(4608*M^7*F^5-32256*M^7*G*F^4+87552*M^7*G^2*F^3-119808*M^7*G^3*F^2+92160*M^7*G^4*F-36864*M^7*G^5)*b^7*n^2+((6144*M^6*F^6-52992*M^6*G*F^5+182016*M^6*G^2*F^4-319488*M^6*G^3*F^3+313344*M^6*G^4*F^2-184320*M^6*G^5*F+61440*M^6*G^6)*b^7+(-768*M^3*F^9+10368*M^3*G*F^8-58752*M^3*G^2*F^7+177408*M^3*G^3*F^6-290304*M^3*G^4*F^5+193536*M^3*G^5*F^4+129024*M^3*G^6*F^3-331776*M^3*G^7*F^2+221184*M^3*G^8*F-49152*M^3*G^9)*b^6)*n+((256*M^8*F^4-512*M^8*G*F^3+768*M^8*G^2*F^2-512*M^8*G^3*F+256*M^8*G^4)*b^8+(1664*M^5*F^7-17920*M^5*G*F^6+78336*M^5*G^2*F^5-178688*M^5*G^3*F^4+229120*M^5*G^4*F^3-170496*M^5*G^5*F^2+78848*M^5*G^6*F-22528*M^5*G^7)*b^7+(-320*M^2*F^10+5056*M^2*G*F^9-34176*M^2*G^2*F^8+127104*M^2*G^3*F^7-273600*M^2*G^4*F^6+304896*M^2*G^5*F^5-29952*M^2*G^6*F^4-380928*M^2*G^7*F^3+494592*M^2*G^8*F^2-266240*M^2*G^9*F+53248*M^2*G^10)*b^6)) * hD
  rw [phi3_div hl, psi3_div hl, div_pow, ← pow_mul]
  simp only [div_mul_eq_mul_div]
  rw [div_eq_div_iff (pow_ne_zero _ hl) (pow_ne_zero _ hl)]
  linear_combination (F - 2 * G + 2 * n * M) ^ 8 * key

section Descent

variable {n b : ℤ} (hα : N ((3 * (n : ℚ)) / 3) ≤ 1) (hβ : N ((b : ℚ) / 9) = 1)
  (hΔ : (Wab (3 * n) b).Δ ≠ 0)

open RatioThreeDescent (F54 G54) in
include hα hβ hΔ in
/-- **A trivial φ-class gives a third** in Mathlib's group law: `x(3Q) = tv/w²`. -/
theorem triple_of_trivial_class {t v w s : ℤ} {γ : ℤ × ℤ} {j : Fin 2}
    (hH : OnH n b t v w) (hw : w ≠ 0)
    (hdec : L1 n t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))) :
    ∃ (xQ yQ : ℚ) (hQ : (Wab (3 * n) b).toAffine.Nonsingular xQ yQ) (x' y' : ℚ)
      (h' : (Wab (3 * n) b).toAffine.Nonsingular x' y'),
      (3 : ℕ) • Point.some xQ yQ hQ = Point.some x' y' h' ∧ x' * (w : ℚ) ^ 2 = t * v := by
  obtain ⟨hD, hcube⟩ := D1_eq (b := b) hdec
  set F : ℤ := F54 s γ j
  set G : ℤ := G54 s γ j
  have hDq : D1 n b F G w = 0 := by
    have h0 : (t : ℚ) ^ 3 - v ^ 3 - 6 * n * t * v * w = 2 * b * w ^ 3 := by
      unfold OnH at hH; exact_mod_cast hH
    rw [hD]; linarith
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hbq : (b : ℚ) ≠ 0 := b_ne_zero hβ
  have hl := ell_ne_zero hbq hDq hwq
  have hN : (znorm (F, G) : ℚ) ≠ 0 := by
    intro h0
    have hz : znorm (F, G) = 0 := by exact_mod_cast h0
    have hΓ := znorm_eq_zero hz
    simp only [Prod.mk.injEq] at hΓ
    rw [hΓ.1, hΓ.2] at hDq
    simp only [D1] at hDq
    push_cast at hDq
    have hκ : 2 * (b : ℚ) - 8 * (n : ℚ) ^ 3 ≠ 0 := by
      intro h; apply hΔ; rw [disc_eq]
      have hb4 : (b : ℚ) = 4 * (n : ℚ) ^ 3 := by linarith
      rw [hb4]; ring
    have : (2 * (b : ℚ) - 8 * (n : ℚ) ^ 3) * (w : ℚ) ^ 3 = 0 := by linear_combination -hDq
    rcases mul_eq_zero.mp this with h | h
    · exact hκ h
    · exact hwq (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h)
  have hP := E_point hDq hl
  have hQ := nonsingular_of hΔ hP
  have hx0 : -2 * (b : ℚ) * w / (F - 2 * G + 2 * n * w) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hbq) hwq) hl
  obtain ⟨x', y', h', he, hx'⟩ := triple_of_ne_zero hα hβ hQ hx0
  refine ⟨_, _, hQ, x', y', h', he, ?_⟩
  have hc := composite hDq hl
  have c1 : ((F : ℚ) ^ 3 - 3 * F * G ^ 2 + G ^ 3) = (znorm (F, G) : ℚ) * (v - 2 * n * w) := by
    have := congrArg Prod.fst hcube
    simp only [zcube, zmul, zsmul, L1] at this
    rw [show ((F : ℚ) ^ 3 - 3 * F * G ^ 2 + G ^ 3) =
      ((F * (F * F - G * G) - G * (F * G + G * F - G * G) : ℤ) : ℚ) by push_cast; ring, this]
    push_cast; ring
  have c2 : (3 * (F : ℚ) ^ 2 * G - 3 * F * G ^ 2) = (znorm (F, G) : ℚ) * (t + v) := by
    have := congrArg Prod.snd hcube
    simp only [zcube, zmul, zsmul, L1] at this
    rw [show (3 * (F : ℚ) ^ 2 * G - 3 * F * G ^ 2) =
      ((F * (F * G + G * F - G * G) + G * (F * F - G * G) - G * (F * G + G * F - G * G) : ℤ) : ℚ)
        by push_cast; ring, this]
    push_cast; ring
  have hNq : (znorm (F, G) : ℚ) = (F : ℚ) ^ 2 - F * G + G ^ 2 := by simp [znorm]
  rw [c1, c2, ← hNq] at hc
  have hψ : psi3 (3 * n) b (-2 * (b : ℚ) * w / (F - 2 * G + 2 * n * w)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (psi3_f_ne_zero hα hβ hP hx0).1
  have : (x' * (w : ℚ) ^ 2 - t * v) *
      (psi3 (3 * n) b (-2 * (b : ℚ) * w / (F - 2 * G + 2 * n * w)) ^ 2 *
        (znorm (F, G) : ℚ) ^ 2) = 0 := by
    rw [← hx'] at hc; linear_combination hc
  rcases mul_eq_zero.mp this with h0 | h0
  · linarith
  · exact absurd h0 (mul_ne_zero hψ (pow_ne_zero 2 hN))

/-- A point with `δ` a cube lifts to a primitive point of `H` with `tv/w² = x`. -/
theorem H_point_of_cube {x y U : ℚ} (heq : y ^ 2 = f (3 * n) b x) (hx : x ≠ 0)
    (hU : y - 3 * n * x - b = U ^ 3) :
    ∃ t v w : ℤ, Primitive t v w ∧ OnH n b t v w ∧ w ≠ 0 ∧ (t * v : ℚ) = x * w ^ 2 := by
  have hAB : (y - 3 * n * x - b) * (y + 3 * n * x + b) = x ^ 3 := by
    simp only [f] at heq; linear_combination heq
  have hU0 : U ≠ 0 := by
    rintro rfl
    rw [hU] at hAB
    exact pow_ne_zero 3 hx (by rw [← hAB]; ring)
  set V := x / U with hVdef
  have hVU : V * U = x := by rw [hVdef]; field_simp
  have hV3 : V ^ 3 = y + 3 * n * x + b := by
    have : V ^ 3 * U ^ 3 = (y + 3 * n * x + b) * U ^ 3 := by
      rw [← mul_pow, hVU, ← hU, ← hAB]; ring
    exact mul_right_cancel₀ (pow_ne_zero 3 hU0) this
  have hcurve : V ^ 3 - U ^ 3 - 6 * n * V * U = 2 * b := by
    rw [hV3, ← hU, show 6 * (n : ℚ) * V * U = 6 * n * (V * U) by ring, hVU]; ring
  obtain ⟨t₁, ht₁def⟩ : ∃ t₁ : ℤ, t₁ = V.num * U.den := ⟨_, rfl⟩
  obtain ⟨v₁, hv₁def⟩ : ∃ v₁ : ℤ, v₁ = U.num * V.den := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁def⟩ : ∃ w₁ : ℤ, w₁ = (V.den : ℤ) * U.den := ⟨_, rfl⟩
  have hw₁ : w₁ ≠ 0 := by
    rw [hw₁def]; exact mul_ne_zero (by exact_mod_cast V.den_nz) (by exact_mod_cast U.den_nz)
  have ht₁ : (t₁ : ℚ) = V * w₁ := by
    rw [ht₁def, hw₁def]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hv₁ : (v₁ : ℚ) = U * w₁ := by
    rw [hv₁def, hw₁def]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hH₁ : t₁ ^ 3 - v₁ ^ 3 - 6 * n * t₁ * v₁ * w₁ = 2 * b * w₁ ^ 3 := by
    have : (t₁ : ℚ) ^ 3 - v₁ ^ 3 - 6 * n * t₁ * v₁ * w₁ = 2 * b * w₁ ^ 3 := by
      rw [ht₁, hv₁]; linear_combination (w₁ : ℚ) ^ 3 * hcurve
    exact_mod_cast this
  obtain ⟨g, t, v, w, hg, rfl, rfl, rfl, hprim⟩ :=
    RatioThreeDescent.exists_primitive t₁ v₁ w₁ hw₁
  have hw : w ≠ 0 := by rintro rfl; exact hw₁ (by ring)
  refine ⟨t, v, w, hprim, ?_, hw, ?_⟩
  · have h3 : g ^ 3 * (t ^ 3 - v ^ 3 - 6 * n * t * v * w) = g ^ 3 * (2 * b * w ^ 3) := by
      linear_combination hH₁
    exact mul_left_cancel₀ (pow_ne_zero 3 hg.ne') h3
  · have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    have h2 : (g : ℚ) ^ 2 * (t * v) = (g : ℚ) ^ 2 * (x * w ^ 2) := by
      have e1 : ((g * t : ℤ) : ℚ) * ((g * v : ℤ) : ℚ) = V * U * ((g * w : ℤ) : ℚ) ^ 2 := by
        rw [ht₁, hv₁]; ring
      rw [hVU] at e1; push_cast at e1; linear_combination e1
    exact mul_left_cancel₀ (pow_ne_zero 2 hgq) h2

/-- (S1) the φ̂-condition: `δ = y − 3nx − b ∈ {1, 2b, (2b)²}·ℚ*³` on every point with `x ≠ 0`. -/
def S1 (n b : ℤ) : Prop :=
  ∀ x y : ℚ, y ^ 2 = f (3 * n) b x → x ≠ 0 →
    ∃ i : ℕ, i < 3 ∧ ∃ U : ℚ, y - 3 * n * x - b = (2 * b) ^ i * U ^ 3

/-- (S2) the φ-condition: every primitive point of `H` with `w ≠ 0` has `L₁ = s(√−3)^j γ³`. -/
def S2 (n b : ℤ) : Prop :=
  ∀ t v w : ℤ, Primitive t v w → OnH n b t v w → w ≠ 0 →
    ∃ (s : ℤ) (γ : ℤ × ℤ) (j : Fin 2), L1 n t v w = zsmul s (zmul (sqrt3pow j) (zcube γ))

include hα hβ hΔ in
/-- **The cycle closes**: a point with `δ` a cube is three times a rational point. -/
theorem third_of_cube (h2 : S2 n b) {x y U : ℚ} (h : (Wab (3 * n) b).toAffine.Nonsingular x y)
    (hx : x ≠ 0) (hU : y - 3 * n * x - b = U ^ 3) :
    ∃ Q, Point.some x y h = (3 : ℕ) • Q := by
  have heq : y ^ 2 = f (3 * n) b x := (equation_iff x y).mp h.1
  obtain ⟨t, v, w, hprim, hH, hw, htv⟩ := H_point_of_cube heq hx hU
  obtain ⟨s, γ, j, hdec⟩ := h2 t v w hprim hH hw
  obtain ⟨xQ, yQ, hQ, x', y', h', he, hx'⟩ := triple_of_trivial_class hα hβ hΔ hH hw hdec
  have hwq : (w : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hw)
  have hxx : x' = x := mul_right_cancel₀ hwq (by rw [hx', htv])
  rcases (Point.X_eq_iff (h₁ := h') (h₂ := h)).mp hxx with h1 | h1
  · exact ⟨Point.some xQ yQ hQ, by rw [he, h1]⟩
  · exact ⟨-Point.some xQ yQ hQ, by rw [neg_nsmul, he, h1, neg_neg]⟩

include hα hβ hΔ in
/-- **`E(ℚ) = 3E(ℚ) + E(ℚ)[3]`** from the two Selmer conditions. -/
theorem weak3 (h1 : S1 n b) (h2 : S2 n b) (P : (Wab (3 * n) b).toAffine.Point) :
    ∃ Q t : (Wab (3 * n) b).toAffine.Point, (3 : ℕ) • t = 0 ∧ P = (3 : ℕ) • Q + t := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, 0, nsmul_zero 3, by rw [nsmul_zero, add_zero]; rfl⟩
  by_cases hx : x = 0
  · exact ⟨0, Point.some x y h, (three_torsion_iff hα hβ h).mpr hx, by
      rw [nsmul_zero, zero_add]⟩
  have heq : y ^ 2 = f (3 * n) b x := (equation_iff x y).mp h.1
  have hT : (Wab (3 * n) b).toAffine.Nonsingular 0 b := nonsingular_of hΔ (by simp [f])
  have hbq : (b : ℚ) ≠ 0 := b_ne_zero hβ
  have three_T : (3 : ℕ) • Point.some (0 : ℚ) (b : ℚ) hT = 0 := triple_zero_abscissa hbq hT
  obtain ⟨i, hi, U, hU⟩ := h1 x y heq hx
  obtain ⟨x₁, y₁, h₁, e₁, d₁⟩ := add_T h hx hT
  have hx₁ : x₁ ≠ 0 := by
    intro h0
    apply hx; apply (three_torsion_iff hα hβ h).mp
    have := (three_torsion_iff hα hβ h₁).mpr h0
    rw [← e₁, nsmul_add, three_T, add_zero] at this; exact this
  obtain ⟨x₂, y₂, h₂, e₂, d₂⟩ := add_T h₁ hx₁ hT
  have hx₂ : x₂ ≠ 0 := by
    intro h0
    apply hx; apply (three_torsion_iff hα hβ h).mp
    have := (three_torsion_iff hα hβ h₂).mpr h0
    rw [← e₂, ← e₁, nsmul_add, nsmul_add, three_T, add_zero, add_zero] at this; exact this
  interval_cases i
  · obtain ⟨Q, hQ⟩ := third_of_cube hα hβ hΔ h2 h hx (U := U) (by rw [hU]; ring)
    exact ⟨Q, 0, nsmul_zero 3, by rw [hQ, add_zero]⟩
  · obtain ⟨Q, hQ⟩ := third_of_cube hα hβ hΔ h2 h₁ hx₁ (U := -2 * b * U / x) (by
      rw [div_pow, eq_div_iff (pow_ne_zero 3 hx)]
      linear_combination d₁ - (2 * (b : ℚ)) ^ 2 * hU)
    refine ⟨Q, -Point.some 0 (b : ℚ) hT, ?_, ?_⟩
    · rw [neg_nsmul, three_T, neg_zero]
    · rw [← hQ, ← e₁]; abel
  · obtain ⟨Q, hQ⟩ := third_of_cube hα hβ hΔ h2 h₂ hx₂
      (U := (2 * b) ^ 2 * U / (x * x₁)) (by
      rw [div_pow, eq_div_iff (pow_ne_zero 3 (mul_ne_zero hx hx₁))]
      linear_combination x ^ 3 * d₂ - (2 * (b : ℚ)) ^ 2 * d₁ +
        (2 * (b : ℚ)) ^ 2 * (2 * (b : ℚ)) ^ 2 * hU)
    refine ⟨Q, -(Point.some 0 (b : ℚ) hT + Point.some 0 (b : ℚ) hT), ?_, ?_⟩
    · rw [neg_nsmul, nsmul_add, three_T, add_zero, neg_zero]
    · rw [← hQ, ← e₂, ← e₁]; abel

include hα hβ hΔ in
/-- **`E(ℚ) = E(ℚ)[3]`**: every rational point of `E(3n, b)` is 3-torsion. -/
theorem rational_points (h1 : S1 n b) (h2 : S2 n b) (P : (Wab (3 * n) b).toAffine.Point) :
    (3 : ℕ) • P = 0 :=
  torsion_of_weak3_of (tripling_bound hα hβ) (weak3 hα hβ hΔ h1 h2) P

include hα hβ hΔ in
/-- No rational point of `E(3n, b)` has `X ≠ 0`. -/
theorem no_point (h1 : S1 n b) (h2 : S2 n b) {X Y : ℚ} (hXY : Y ^ 2 = f (3 * n) b X) :
    X = 0 :=
  (three_torsion_iff hα hβ (nonsingular_of hΔ hXY)).mp (rational_points hα hβ hΔ h1 h2 _)

end Descent

/-! ## Uniform certificates -/

/-- **The valuation criterion for (S1).** At a prime `p`, with `c₁ = v_p(6n)` and
`c₂ = v_p(b/(3n))`, the conditions `c₂ ≤ 2c₁` and `3 ∣ c₁ + c₂` force `3 ∣ v_p(δ)`. -/
theorem delta_val_crit {n b : ℚ} (hn : n ≠ 0) (hb : b ≠ 0) {x y : ℚ}
    (heq : y ^ 2 = f (3 * n) b x) (hx : x ≠ 0) {p : ℕ} [Fact p.Prime]
    (hc : padicValRat p (b / (3 * n)) ≤ 2 * padicValRat p (6 * n))
    (h3 : (3 : ℤ) ∣ padicValRat p (6 * n) + padicValRat p (b / (3 * n))) :
    (3 : ℤ) ∣ padicValRat p (y - 3 * n * x - b) := by
  have hAB : (y - 3 * n * x - b) * (y + 3 * n * x + b) = x ^ 3 := by
    simp only [f] at heq; linear_combination heq
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hA : y - 3 * n * x - b ≠ 0 := fun h => hx3 (by rw [← hAB, h, zero_mul])
  have hB : y + 3 * n * x + b ≠ 0 := fun h => hx3 (by rw [← hAB, h, mul_zero])
  have e1 : padicValRat p (y - 3 * n * x - b) + padicValRat p (y + 3 * n * x + b) =
      3 * padicValRat p x := by
    rw [← padicValRat.mul hA hB, hAB, padicValRat.pow]; push_cast; ring
  have hr : b / (3 * n) ≠ 0 := div_ne_zero hb (mul_ne_zero (by norm_num) hn)
  have h6 : (6 : ℚ) * n ≠ 0 := mul_ne_zero (by norm_num) hn
  have h3n : (3 * n) * (b / (3 * n)) = b := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ b (mul_ne_zero (by norm_num) hn)]
  by_cases hxr : x + b / (3 * n) = 0
  · have hBA : y + 3 * n * x + b = y - 3 * n * x - b := by
      have : 3 * n * x + b = 3 * n * (x + b / (3 * n)) := by rw [mul_add, h3n]
      rw [hxr, mul_zero] at this; linarith
    rw [hBA] at e1
    omega
  have hBA : (y + 3 * n * x + b) + -(y - 3 * n * x - b) = (6 * n) * (x + b / (3 * n)) := by
    rw [show (6 : ℚ) * n * (x + b / (3 * n)) = 2 * (3 * n * x + (3 * n) * (b / (3 * n))) by ring,
      h3n]
    ring
  have hBA0 : (y + 3 * n * x + b) + -(y - 3 * n * x - b) ≠ 0 := by
    rw [hBA]; exact mul_ne_zero h6 hxr
  have e2 : padicValRat p ((y + 3 * n * x + b) + -(y - 3 * n * x - b)) =
      padicValRat p (6 * n) + padicValRat p (x + b / (3 * n)) := by
    rw [hBA, padicValRat.mul h6 hxr]
  have e3 : padicValRat p (y - 3 * n * x - b) ≠ padicValRat p (y + 3 * n * x + b) →
      padicValRat p ((y + 3 * n * x + b) + -(y - 3 * n * x - b)) =
        min (padicValRat p (y + 3 * n * x + b)) (padicValRat p (y - 3 * n * x - b)) :=
    fun hne => by
      rw [padicValRat.add_eq_min hBA0 hB (neg_ne_zero.mpr hA)
        (by rw [padicValRat.neg]; exact hne.symm), padicValRat.neg]
  have e4 := padicValRat.min_le_padicValRat_add (p := p) hBA0
  rw [padicValRat.neg] at e4
  have e5 : padicValRat p x ≠ padicValRat p (b / (3 * n)) →
      padicValRat p (x + b / (3 * n)) = min (padicValRat p x) (padicValRat p (b / (3 * n))) :=
    fun hne => padicValRat.add_eq_min hxr hx hr hne
  have e6 := padicValRat.min_le_padicValRat_add (p := p) hxr
  have m1 := min_le_left (padicValRat p (y + 3 * n * x + b)) (padicValRat p (y - 3 * n * x - b))
  have m2 := min_le_right (padicValRat p (y + 3 * n * x + b)) (padicValRat p (y - 3 * n * x - b))
  have m3 := min_choice (padicValRat p (y + 3 * n * x + b)) (padicValRat p (y - 3 * n * x - b))
  have m4 := min_le_left (padicValRat p x) (padicValRat p (b / (3 * n)))
  have m5 := min_le_right (padicValRat p x) (padicValRat p (b / (3 * n)))
  have m6 := min_choice (padicValRat p x) (padicValRat p (b / (3 * n)))
  generalize min (padicValRat p (y + 3 * n * x + b)) (padicValRat p (y - 3 * n * x - b)) = m
    at e3 e4 m1 m2 m3
  generalize min (padicValRat p x) (padicValRat p (b / (3 * n))) = m' at e5 e6 m4 m5 m6
  omega

lemma val_six_cube {p : ℕ} [hp : Fact p.Prime] {k : ℤ} (hk : k ≠ 0) :
    padicValRat p (6 * ((k : ℚ) ^ 3)) = padicValRat p 6 + 3 * padicValRat p (k : ℚ) := by
  rw [padicValRat.mul (by norm_num) (pow_ne_zero 3 (by exact_mod_cast hk)), padicValRat.pow]
  push_cast; ring

/-- **(S1) for the family `m = 3`, `n = k³`.** Every prime `p ≠ 3` passes the valuation
criterion, so `δ = 3^i U³`, and `2b = 72k³ = 9(2k)³` has the class of `9`. -/
theorem S1_cube (k : ℤ) (hk : ¬ (3 : ℤ) ∣ k) : S1 (k ^ 3) (36 * k ^ 3) := by
  intro x y heq hx
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero 3)
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
  have hn : ((k ^ 3 : ℤ) : ℚ) ≠ 0 := by push_cast; exact pow_ne_zero 3 hkq
  have hb : ((36 * k ^ 3 : ℤ) : ℚ) ≠ 0 := by
    push_cast; exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hkq)
  have hr : ((36 * k ^ 3 : ℤ) : ℚ) / (3 * ((k ^ 3 : ℤ) : ℚ)) = 12 := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) hn)]; push_cast; ring
  have h6 : (6 : ℚ) * ((k ^ 3 : ℤ) : ℚ) = 6 * (k : ℚ) ^ 3 := by norm_cast
  have hA : y - 3 * ((k ^ 3 : ℤ) : ℚ) * x - ((36 * k ^ 3 : ℤ) : ℚ) ≠ 0 := by
    have hAB : (y - 3 * ((k ^ 3 : ℤ) : ℚ) * x - ((36 * k ^ 3 : ℤ) : ℚ)) *
        (y + 3 * ((k ^ 3 : ℤ) : ℚ) * x + ((36 * k ^ 3 : ℤ) : ℚ)) = x ^ 3 := by
      simp only [f] at heq; linear_combination heq
    intro h; exact pow_ne_zero 3 hx (by rw [← hAB, h, zero_mul])
  obtain ⟨i, U, hi, hU⟩ := RatioThreeDescent.rat_cube hA fun p hp hp3 => by
    have := Fact.mk hp
    have hvk : 0 ≤ padicValRat p (k : ℚ) := by
      rw [padicValRat.of_int]; exact_mod_cast Nat.zero_le _
    refine delta_val_crit hn hb heq hx ?_ ?_ <;> rw [hr, h6, val_six_cube hk0]
    · by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨v6, v12⟩ := RatioThreeDescent.vp_two
        rw [v6, v12]; omega
      · obtain ⟨v6, v12⟩ := RatioThreeDescent.vp_small hp2 hp3
        rw [v6, v12]; omega
    · by_cases hp2 : p = 2
      · subst hp2
        obtain ⟨v6, v12⟩ := RatioThreeDescent.vp_two
        rw [v6, v12]; omega
      · obtain ⟨v6, v12⟩ := RatioThreeDescent.vp_small hp2 hp3
        rw [v6, v12]; omega
  have h2b : (2 * ((36 * k ^ 3 : ℤ) : ℚ)) = 9 * (2 * (k : ℚ)) ^ 3 := by push_cast; ring
  interval_cases i
  · exact ⟨0, by norm_num, U, by rw [hU]; ring⟩
  · refine ⟨2, by norm_num, U / (12 * (k : ℚ) ^ 2), ?_⟩
    rw [hU, h2b, div_pow, ← mul_div_assoc,
      eq_div_iff (pow_ne_zero 3 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hkq)))]
    ring
  · refine ⟨1, by norm_num, U / (2 * (k : ℚ)), ?_⟩
    rw [hU, h2b, div_pow, ← mul_div_assoc,
      eq_div_iff (pow_ne_zero 3 (mul_ne_zero (by norm_num) hkq))]
    ring

/-! ### (S2): the Eisenstein class when `κ` has no prime `≡ 1 (mod 3)` -/

section Eisenstein

open RectangleQuotientRankFactorization

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

local notation3 "η" => hζ.toInteger

omit [IsCyclotomicExtension {3} ℚ K] in
lemma prod_eq {n b t v w : ℤ} (hH : OnH n b t v w) :
    ((t : 𝓞 K) - v - 2 * n * w) * (ev (η : 𝓞 K) (L1 n t v w) * ev ((η : 𝓞 K) ^ 2) (L1 n t v w)) =
      ((2 * b - 8 * n ^ 3 : ℤ) : 𝓞 K) * (w : 𝓞 K) ^ 3 := by
  rw [ev_norm (eta_rel hζ)]
  have h : (t - v - 2 * n * w) * znorm (L1 n t v w) = (2 * b - 8 * n ^ 3) * w ^ 3 := by
    unfold OnH at hH; linear_combination norm_L1 n b t v w + hH
  exact_mod_cast h

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
lemma ev_L1 (n t v w : ℤ) {z : 𝓞 K} :
    ev z (L1 n t v w) = ((v : 𝓞 K) - 2 * n * w) + ((t : 𝓞 K) + v) * z := by
  simp only [ev, L1]; push_cast; ring

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- No prime `z ∤ 3κ` divides two of `ℓ₀ = T − V − uW`, `X = L₁(η)`, `X̄ = L₁(η²)`. -/
lemma support {T V W u κ z : 𝓞 K} (hz : Prime z) (hκ : ¬ z ∣ κ) (h3 : ¬ z ∣ 3)
    (hprod : (T - V - u * W) * (((V - u * W) + (T + V) * η) *
      ((V - u * W) + (T + V) * η ^ 2)) = κ * W ^ 3)
    (hbez : ∃ a b c : 𝓞 K, a * T + b * V + c * W = 1) :
    ¬ (z ∣ (V - u * W) + (T + V) * η ∧ z ∣ T - V - u * W) ∧
    ¬ (z ∣ (V - u * W) + (T + V) * η ∧ z ∣ (V - u * W) + (T + V) * η ^ 2) := by
  obtain ⟨a, b, c, hbez⟩ := hbez
  have hrel := eta_rel hζ
  have hW : ∀ y, z ∣ y → y ∣ κ * W ^ 3 → z ∣ W := fun y hy hyk =>
    hz.dvd_of_dvd_pow ((hz.dvd_or_dvd (hy.trans hyk)).resolve_left hκ)
  have hfin : z ∣ T → z ∣ V → z ∣ W → False := fun h1 h2' h3' =>
    hz.not_isUnit (isUnit_of_dvd_one (by
      rw [← hbez]; exact dvd_add (dvd_add (h1.mul_left a) (h2'.mul_left b)) (h3'.mul_left c)))
  have hsq : ∀ y : 𝓞 K, y * y = -3 → z ∣ y → False := fun y hy hzy => h3 (by
    have e : (3 : 𝓞 K) = -(y * y) := by rw [hy, neg_neg]
    rw [e]; exact dvd_neg.mpr (dvd_mul_of_dvd_left hzy y))
  refine ⟨fun ⟨hX, hA⟩ => ?_, fun ⟨hX, hY⟩ => ?_⟩
  · have hW' := hW _ hA ⟨_, hprod.symm⟩
    have hTV : z ∣ T - V := by
      have e : T - V = (T - V - u * W) + u * W := by ring
      rw [e]; exact dvd_add hA (hW'.mul_left _)
    have hV : z ∣ V := by
      have e : V * (1 + 2 * η) = ((V - u * W) + (T + V) * η) - (T - V - u * W) * η +
          u * W * (1 - η) := by ring
      have h1 : z ∣ V * (1 + 2 * η) := by
        rw [e]; exact dvd_add (dvd_sub hX (hA.mul_right _)) ((hW'.mul_left _).mul_right _)
      rcases hz.dvd_or_dvd h1 with h1 | h1
      · exact h1
      · exact (hsq _ (by linear_combination 4 * hrel) h1).elim
    have hT : z ∣ T := by
      have e : T = (T - V) + V := by ring
      rw [e]; exact dvd_add hTV hV
    exact hfin hT hV hW'
  · have hW' := hW _ hX ⟨(T - V - u * W) * ((V - u * W) + (T + V) * η ^ 2), by
      rw [← hprod]; ring⟩
    have hS : z ∣ T + V := by
      have e : (T + V) * (η - η ^ 2) =
          ((V - u * W) + (T + V) * η) - ((V - u * W) + (T + V) * η ^ 2) := by ring
      have h1 : z ∣ (T + V) * (η - η ^ 2) := by rw [e]; exact dvd_sub hX hY
      rcases hz.dvd_or_dvd h1 with h1 | h1
      · exact h1
      · exact (hsq _ (by linear_combination ((η : 𝓞 K) ^ 2 - 3 * η + 3) * hrel) h1).elim
    have hV : z ∣ V := by
      have e : V = ((V - u * W) + (T + V) * η) + u * W - (T + V) * η := by ring
      rw [e]; exact dvd_sub (dvd_add hX (hW'.mul_left _)) (hS.mul_right _)
    have hT : z ∣ T := by
      have e : T = (T + V) - V := by ring
      rw [e]; exact dvd_sub hS hV
    exact hfin hT hV hW'

/-- Strip the inert primes of a finite set: `X = r·G` with `r ∈ ℤ`, no `p ∈ S` dividing `G`,
and `G` coprime to `r`. -/
lemma strip (S : Finset ℕ) (hS : ∀ p ∈ S, Irreducible (p : 𝓞 K)) {X : 𝓞 K} (hX : X ≠ 0) :
    ∃ (r : ℤ) (G : 𝓞 K), X = (r : 𝓞 K) * G ∧ G ≠ 0 ∧ (∀ p ∈ S, ¬ (p : 𝓞 K) ∣ G) ∧
      IsCoprime G (r : 𝓞 K) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, X, by simp, hX, by simp, by simpa using isCoprime_one_right⟩
  | insert p S hpS ih =>
    obtain ⟨r, G, hXG, hG, hnd, hcop⟩ := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hp := hS p (Finset.mem_insert_self p S)
    obtain ⟨k, G', hk, hG'⟩ := WfDvdMonoid.max_power_factor' hG hp.not_isUnit
    have hG'0 : G' ≠ 0 := by rintro rfl; exact hG (by rw [hG', mul_zero])
    have hdvd : G' ∣ G := Dvd.intro_left _ hG'.symm
    refine ⟨r * p ^ k, G', by rw [hXG, hG']; push_cast; ring, hG'0, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hk
      · exact fun h => hnd q hq (h.trans hdvd)
    · push_cast
      exact (hcop.of_isCoprime_of_dvd_left hdvd).mul_right (hp.coprime_pow_of_not_dvd k hk)

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in
/-- A prime of `𝓞 K` dividing a nonzero integer divides one of its rational prime factors. -/
lemma prime_dvd_int {κ : ℤ} (hκ : κ ≠ 0) {z : 𝓞 K} (hz : Prime z) (h : z ∣ (κ : 𝓞 K)) :
    ∃ q ∈ κ.natAbs.primeFactors, z ∣ (q : 𝓞 K) := by
  have hn : κ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hκ
  have hd : (κ : 𝓞 K) ∣ ((κ.natAbs : ℤ) : 𝓞 K) :=
    map_dvd (Int.castRingHom (𝓞 K)) Int.dvd_natAbs_self
  have h' : z ∣ (κ.natAbs : 𝓞 K) := by
    have := h.trans hd; simpa using this
  have hprod : (κ.natAbs : 𝓞 K) =
      ∏ q ∈ κ.natAbs.primeFactors, (q : 𝓞 K) ^ (κ.natAbs.factorization q) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  rw [hprod] at h'
  obtain ⟨q, hq, hzq⟩ := (Prime.dvd_finsetProd_iff hz _).mp h'
  exact ⟨q, hq, hz.dvd_of_dvd_pow hzq⟩

include hζ in
/-- **The φ-class when `κ` has no prime `≡ 1 (mod 3)`**: `L₁ = s ζ^i (√−3)^j γ³`. -/
theorem class_inert_aux {n b t v w : ℤ} (hprim : Primitive t v w) (hH : OnH n b t v w)
    (hw : w ≠ 0) (hκ0 : 2 * b - 8 * n ^ 3 ≠ 0)
    (hinert : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 * b - 8 * n ^ 3 → p = 3 ∨ p % 3 = 2) :
    ∃ (s : ℤ) (γ : ℤ × ℤ) (i : Fin 3) (j : Fin 2),
      L1 n t v w = zsmul s (zmul (RatioThreeDescent.e54 i j) (zcube γ)) := by
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℤ, κ = 2 * b - 8 * n ^ 3 := ⟨_, rfl⟩
  rw [← hκdef] at hκ0 hinert
  have hprod := prod_eq hζ hH
  rw [← hκdef] at hprod
  have hprod' := hprod
  simp only [ev_L1] at hprod'
  set X := ev (η : 𝓞 K) (L1 n t v w) with hXdef
  set Y := ev ((η : 𝓞 K) ^ 2) (L1 n t v w) with hYdef
  set A : 𝓞 K := (t : 𝓞 K) - v - 2 * n * w with hAdef
  have hW0 : (w : 𝓞 K) ≠ 0 := by exact_mod_cast hw
  have hκK : (κ : 𝓞 K) ≠ 0 := by exact_mod_cast hκ0
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at hprod
    exact mul_ne_zero hκK (pow_ne_zero 3 hW0) hprod.symm
  -- strip the inert primes of `κ`
  set S := κ.natAbs.primeFactors.filter (· ≠ 3) with hSdef
  have hS : ∀ p ∈ S, Irreducible (p : 𝓞 K) := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpp, hpd, -⟩, hp3⟩ := hp
    have hpd' : (p : ℤ) ∣ κ := Int.natCast_dvd.mpr hpd
    rcases hinert p hpp hpd' with h | h
    · exact absurd h hp3
    · exact irreducible_inert hζ hpp (by exact_mod_cast h)
  obtain ⟨r, G₁, hXG, hG₁, hnd, hcop⟩ := strip S hS hX0
  have il := lam_irreducible hζ
  obtain ⟨e, G, he, hG₁e⟩ := WfDvdMonoid.max_power_factor' hG₁ il.not_isUnit
  have hG : G ≠ 0 := by rintro rfl; exact hG₁ (by rw [hG₁e, mul_zero])
  have hGG₁ : G ∣ G₁ := Dvd.intro_left _ hG₁e.symm
  have hGX : G ∣ X := hGG₁.trans (Dvd.intro_left _ hXG.symm)
  have hu3 : IsUnit (-((η : 𝓞 K) ^ 2)) :=
    IsUnit.of_mul_eq_one (-(η : 𝓞 K)) (by linear_combination eta_cube hζ)
  have no3 : ∀ z : 𝓞 K, Prime z → z ∣ G → ¬ z ∣ 3 := fun z hz hzG h => by
    rw [RatioThreeDescent.three_eq_lam hζ] at h
    rcases hz.dvd_or_dvd h with h | h
    · exact hz.not_isUnit (isUnit_of_dvd_unit h hu3)
    · exact he ((hz.irreducible.associated_of_dvd il (hz.dvd_of_dvd_pow h)).symm.dvd.trans hzG)
  have noκ : ∀ z : 𝓞 K, Prime z → z ∣ G → ¬ z ∣ (κ : 𝓞 K) := fun z hz hzG h => by
    obtain ⟨q, hq, hzq⟩ := prime_dvd_int hκ0 hz h
    by_cases hq3 : q = 3
    · subst hq3; exact no3 z hz hzG (by simpa using hzq)
    · have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hq, hq3⟩
      exact hnd q hqS ((hz.irreducible.associated_of_dvd (hS q hqS) hzq).symm.dvd.trans
        (hzG.trans hGG₁))
  obtain ⟨a, b', c, habc⟩ := RectangleQuotientRankFactorization.primitive_bezout hprim
  have hbez : ∃ a b c : 𝓞 K, a * t + b * v + c * w = 1 := ⟨a, b', c, by exact_mod_cast habc⟩
  have cA : IsCoprime G A := isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzA => by
    obtain ⟨n1, -⟩ := support hζ hz (noκ z hz hzG) (no3 z hz hzG) hprod' hbez
    exact n1 ⟨by rw [← ev_L1]; exact hzG.trans hGX, hzA⟩
  have cY : IsCoprime G Y := isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzY => by
    obtain ⟨-, n2⟩ := support hζ hz (noκ z hz hzG) (no3 z hz hzG) hprod' hbez
    exact n2 ⟨by rw [← ev_L1]; exact hzG.trans hGX, by rw [← ev_L1]; exact hzY⟩
  have cr : IsCoprime G (r : 𝓞 K) := hcop.of_isCoprime_of_dvd_left hGG₁
  have cl : IsCoprime G ((η : 𝓞 K) - 1) :=
    (il.coprime_iff_not_dvd.mpr he).symm
  have cκ : IsCoprime G ((κ : 𝓞 K) ^ 2) :=
    IsCoprime.pow_right (isCoprime_of_prime_dvd (fun h => hG h.1) fun z hz hzG hzk =>
      noκ z hz hzG hzk)
  have hXB : X = ((r : 𝓞 K) * ((η : 𝓞 K) - 1) ^ e) * G := by rw [hXG, hG₁e]; ring
  have hcube : G * (A * Y * ((r : 𝓞 K) * ((η : 𝓞 K) - 1) ^ e) * (κ : 𝓞 K) ^ 2) =
      ((κ : 𝓞 K) * w) ^ 3 := by
    rw [hXB] at hprod
    linear_combination (κ : 𝓞 K) ^ 2 * hprod
  obtain ⟨d, u, hd⟩ := exists_associated_pow_of_mul_eq_pow'
    (((cA.mul_right cY).mul_right (cr.mul_right cl.pow_right)).mul_right cκ) hcube
  obtain ⟨sl, kl, j, gl, hl⟩ := lam_pow hζ e
  obtain ⟨su, ku, hu⟩ := unit_form hζ u
  obtain ⟨γ, hγ⟩ := ev_surj hζ (gl * d)
  refine ⟨r * sl * su, γ, ⟨(kl + ku) % 3, Nat.mod_lt _ (by norm_num)⟩, j, ev_inj hζ ?_⟩
  have hk : (η : 𝓞 K) ^ ((kl + ku) % 3) = η ^ kl * η ^ ku := by
    rw [← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (kl + ku) 3, pow_add, pow_mul, eta_cube hζ, one_pow,
      mul_one]
  rw [ev_zsmul, ev_zmul (eta_rel hζ), ev_zcube (eta_rel hζ), hγ, RatioThreeDescent.e54,
    ev_zmul (eta_rel hζ), ev_zpowζ hζ, ← hXdef, hXB, ← hd, hl, hu]
  rw [hk]
  push_cast
  ring

end Eisenstein

set_option backward.isDefEq.respectTransparency false in
/-- The φ-class when no prime `≡ 1 (mod 3)` divides `κ = 2b − 8n³`. -/
theorem class_inert {n b t v w : ℤ} (hprim : Primitive t v w) (hH : OnH n b t v w)
    (hw : w ≠ 0) (hκ0 : 2 * b - 8 * n ^ 3 ≠ 0)
    (hinert : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 * b - 8 * n ^ 3 → p = 3 ∨ p % 3 = 2) :
    ∃ (s : ℤ) (γ : ℤ × ℤ) (i : Fin 3) (j : Fin 2),
      L1 n t v w = zsmul s (zmul (RatioThreeDescent.e54 i j) (zcube γ)) :=
  class_inert_aux (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)) hprim hH hw hκ0
    hinert

open RatioThreeDescent in
/-- **The uniform 3-adic condition.** If `3 ∤ n` and `9 ∣ b`, a factorization
`L₁ = s ζ^i (√−3)^j γ³` of a primitive point of `H` has `i = 0`. -/
theorem local3 {n b t v w s : ℤ} {γ : ℤ × ℤ} {i : Fin 3} {j : Fin 2} (hn3 : ¬ (3 : ℤ) ∣ n)
    (hb9 : (9 : ℤ) ∣ b) (hprim : Primitive t v w) (hH : OnH n b t v w)
    (hdec : L1 n t v w = zsmul s (zmul (RatioThreeDescent.e54 i j) (zcube γ))) : i = 0 := by
  obtain ⟨a, c⟩ := γ
  unfold OnH at hH
  obtain ⟨b₀, hb₀⟩ := hb9
  have h1 : v - 2 * n * w = s * (zmul (e54 i j) (zcube (a, c))).1 := congrArg Prod.fst hdec
  have h2 : t + v = s * (zmul (e54 i j) (zcube (a, c))).2 := congrArg Prod.snd hdec
  have hp3 : ¬ ((3 : ℤ) ∣ t ∧ (3 : ℤ) ∣ v ∧ (3 : ℤ) ∣ w) := by
    exact_mod_cast hprim 3 Nat.prime_three
  obtain ⟨m, hm⟩ : (3 : ℤ) ∣ t - v := by
    have hc := congrArg (Int.cast : ℤ → ZMod 3) hH
    push_cast at hc
    rw [hb₀] at hc; push_cast at hc
    have : ((t - v : ℤ) : ZMod 3) = 0 := by
      push_cast
      revert hc
      generalize (t : ZMod 3) = T; generalize (v : ZMod 3) = V; generalize (w : ZMod 3) = W
      generalize (n : ZMod 3) = Nn; generalize (b₀ : ZMod 3) = B
      revert T V W Nn B; decide
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp this
  have ht : t = v + 3 * m := by linarith
  set Q := zmul (zpowζ i) (zcube (a, c)) with hQ
  by_cases hw3 : (3 : ℤ) ∣ w
  · obtain ⟨w', hw'⟩ := hw3
    have hv3 : ¬ (3 : ℤ) ∣ v := fun hv =>
      hp3 ⟨by rw [ht]; exact dvd_add hv (dvd_mul_right 3 m), hv, ⟨w', hw'⟩⟩
    obtain ⟨n', hn'⟩ : (3 : ℤ) ∣ m - 2 * n * w' := by
      have e9 : 9 * (v ^ 2 * (m - 2 * n * w') + 3 * (m ^ 2 * v + m ^ 3 - 2 * n * m * v * w' -
          2 * b * w' ^ 3)) = 9 * 0 := by
        rw [ht, hw'] at hH; linear_combination hH
      have e := mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) e9
      have hd : (3 : ℤ) ∣ v ^ 2 * (m - 2 * n * w') :=
        ⟨-(m ^ 2 * v + m ^ 3 - 2 * n * m * v * w' - 2 * b * w' ^ 3), by linear_combination e⟩
      rcases Int.prime_three.dvd_or_dvd hd with h | h
      · exact absurd (three_dvd_of_sq h) hv3
      · exact h
    have hvz := cast_ne_zero_of_not_dvd hv3
    rcases j with ⟨_ | _ | j, hj⟩
    · exfalso
      rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl, e54_zero] at h1 h2
      refine cube_mod3' i s a c v hvz ?_ ?_
      · rw [← h1, hw']; push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
      · rw [← h2, ht]; push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
    · rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl, e54_one] at h1 h2
      simp only at h1 h2
      rw [← hQ] at h1 h2
      have q1 : s * Q.1 = v + 6 * n * w' + 6 * n' := by
        have : 3 * (s * Q.1) = 3 * (v + 6 * n * w' + 6 * n') := by
          linear_combination h1 - 2 * h2 + 2 * ht + 2 * n * hw' + 6 * hn'
        exact mul_left_cancel₀ (by norm_num) this
      have q2 : s * Q.2 = 6 * n * w' + 3 * n' := by
        have : 3 * (s * Q.2) = 3 * (6 * n * w' + 3 * n') := by
          linear_combination 2 * h1 - h2 + ht + 4 * n * hw' + 3 * hn'
        exact mul_left_cancel₀ (by norm_num) this
      refine cube_mod3 i s a c v hvz ?_ ?_
      · rw [← hQ, q1]; push_cast; rw [show (6 : ZMod 3) = 0 by decide]; ring
      · rw [← hQ, q2]; push_cast; rw [show (6 : ZMod 3) = 0 by decide,
          show (3 : ZMod 3) = 0 by decide]; ring
    · omega
  · have hv3 : (3 : ℤ) ∣ v := by
      have e3 : 3 * (2 * n * v ^ 2 * w) =
          3 * (3 * (m * v ^ 2 + 3 * m ^ 2 * v + 3 * m ^ 3 - 2 * n * m * v * w - 2 * b₀ * w ^ 3)) := by
        rw [ht, hb₀] at hH; linear_combination -hH
      have e := mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) e3
      have hd : (3 : ℤ) ∣ 2 * n * v ^ 2 * w := ⟨_, e⟩
      rcases Int.prime_three.dvd_or_dvd hd with h | h
      · rcases Int.prime_three.dvd_or_dvd h with h | h
        · rcases Int.prime_three.dvd_or_dvd h with h | h
          · exact absurd h (by decide)
          · exact absurd h hn3
        · exact three_dvd_of_sq h
      · exact absurd h hw3
    obtain ⟨v', hv'⟩ := hv3
    have hc : ((-2 * n * w : ℤ) : ZMod 3) ≠ 0 := by
      push_cast
      have h1' := cast_ne_zero_of_not_dvd hw3
      have h2' := cast_ne_zero_of_not_dvd hn3
      revert h1' h2'; generalize (w : ZMod 3) = W; generalize (n : ZMod 3) = Nn
      revert W Nn; decide
    rcases j with ⟨_ | _ | j, hj⟩
    · rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl, e54_zero] at h1 h2
      refine cube_mod3 i s a c (-2 * n * w) hc ?_ ?_
      · rw [← h1, hv']; push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
      · rw [← h2, ht, hv']; push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
    · exfalso
      rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl, e54_one] at h1 h2
      simp only at h1 h2
      apply hc
      have htz : (t : ZMod 3) = 0 := by
        rw [ht, hv']; push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
      have hvz : (v : ZMod 3) = 0 := by
        rw [hv']; push_cast; rw [show (3 : ZMod 3) = 0 by decide]; ring
      have c1 := congrArg (Int.cast : ℤ → ZMod 3) h1
      have c2 := congrArg (Int.cast : ℤ → ZMod 3) h2
      push_cast at c1 c2 ⊢
      rw [hvz] at c1
      rw [htz, hvz] at c2
      have := lin_mod3 _ _ _ _ c1.symm (by linear_combination -c2)
      linear_combination this
    · omega

/-! ## The family `m = 3`, `n = k³` -/

/-- `κ = 2b − 8n³ = 8k³(9 − k⁶)` for `n = k³`, `b = 36k³`. -/
lemma kappa_cube (k : ℤ) : 2 * (36 * k ^ 3) - 8 * (k ^ 3) ^ 3 = 8 * k ^ 2 * (k * (9 - k ^ 6)) := by
  ring

/-- **Family theorem.** For `3 ∤ k` such that no prime `≡ 1 (mod 3)` divides `k(9 − k⁶)`,
`E(3, k³)` has no rational point with `X > 0`. -/
theorem family_three_cube (k : ℤ) (hk : ¬ (3 : ℤ) ∣ k)
    (hinert : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k * (9 - k ^ 6) → p % 3 = 2) :
    ¬ RectangleQuotient.PositivePoint 3 ((k : ℚ) ^ 3) := by
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero 3)
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
  have hk6 : k ^ 6 ≠ 9 := fun h => hk (Int.prime_three.dvd_of_dvd_pow (n := 6) ⟨3, by rw [h]; norm_num⟩)
  have hα : N ((3 * ((k ^ 3 : ℤ) : ℚ)) / 3) ≤ 1 := by
    rw [show (3 * ((k ^ 3 : ℤ) : ℚ)) / 3 = ((k ^ 3 : ℤ) : ℚ) by ring]
    exact padicNorm.of_int _
  have hβ : N (((36 * k ^ 3 : ℤ) : ℚ) / 9) = 1 := by
    rw [show ((36 * k ^ 3 : ℤ) : ℚ) / 9 = ((4 * k ^ 3 : ℤ) : ℚ) by push_cast; ring]
    apply N_unit (4 * k ^ 3) _ rfl
    intro h
    rcases Int.prime_three.dvd_or_dvd h with h | h
    · exact absurd h (by decide)
    · exact hk (Int.prime_three.dvd_of_dvd_pow h)
  have hΔ : (Wab (3 * ((k ^ 3 : ℤ) : ℚ)) ((36 * k ^ 3 : ℤ) : ℚ)).Δ ≠ 0 := by
    rw [disc_eq]
    have : (16 * ((36 * k ^ 3 : ℤ) : ℚ) ^ 3 *
        (4 * (3 * ((k ^ 3 : ℤ) : ℚ)) ^ 3 - 27 * ((36 * k ^ 3 : ℤ) : ℚ))) =
        ((16 * (36 * k ^ 3) ^ 3 * (108 * k ^ 3 * (k ^ 6 - 9)) : ℤ) : ℚ) := by push_cast; ring
    rw [this]
    have h69 : k ^ 6 - 9 ≠ 0 := sub_ne_zero.mpr hk6
    exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (mul_ne_zero
      (by norm_num) (pow_ne_zero 3 hk0)))) (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 3 hk0)) h69)
  have hS2 : S2 (k ^ 3) (36 * k ^ 3) := by
    intro t v w hprim hH hw
    have hκ0 : 2 * (36 * k ^ 3) - 8 * (k ^ 3) ^ 3 ≠ 0 := by
      rw [kappa_cube]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk0))
        (mul_ne_zero hk0 (by intro h; apply hk6; linarith))
    have hin : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 * (36 * k ^ 3) - 8 * (k ^ 3) ^ 3 →
        p = 3 ∨ p % 3 = 2 := by
      intro p hp hd
      rw [kappa_cube] at hd
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpz.dvd_or_dvd hd with h | h
      · rcases hpz.dvd_or_dvd h with h | h
        · right
          have : p ∣ 8 := by exact_mod_cast h
          have h2 : p ∣ 2 ^ 3 := by simpa using this
          rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)]
        · right; exact hinert p hp (dvd_mul_of_dvd_left (hpz.dvd_of_dvd_pow h) _)
      · right; exact hinert p hp h
    obtain ⟨s, γ, i, j, hdec⟩ := class_inert hprim hH hw hκ0 hin
    have hi := local3 (b := 36 * k ^ 3) (fun h => hk (Int.prime_three.dvd_of_dvd_pow h))
      ⟨4 * k ^ 3, by ring⟩ hprim hH hdec
    subst hi
    rw [RatioThreeDescent.e54_zero'] at hdec
    exact ⟨s, γ, j, hdec⟩
  unfold RectangleQuotient.PositivePoint
  rintro ⟨X, Y, hX, hXY⟩
  have hXY' : Y ^ 2 = f (3 * ((k ^ 3 : ℤ) : ℚ)) ((36 * k ^ 3 : ℤ) : ℚ) X := by
    simp only [f]; push_cast; linear_combination hXY
  exact hX.ne' (no_point hα hβ hΔ (S1_cube k hk) hS2 hXY')

/-- **Grid form.** For such `k > 0`, the perpendicular gap ratios `3/k³` and `k³/3` are impossible
in every sorted rational cube grid. -/
theorem grid_three_cube (k : ℤ) (hk : ¬ (3 : ℤ) ∣ k) (hkpos : 0 < k)
    (hinert : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k * (9 - k ^ 6) → p % 3 = 2)
    {x : ResearchClaims.Grid ℚ} (hx : ResearchClaims.SortedRootGrid x) {i k' j l : Fin 3}
    (hik : i < k') (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k' j ^ 3 - x i j ^ 3) ≠ 3 / (k : ℚ) ^ 3 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k' j ^ 3 - x i j ^ 3) ≠ (k : ℚ) ^ 3 / 3 :=
  RectangleGapRatio.excluded (by norm_num) (pow_pos (by exact_mod_cast hkpos) 3)
    (family_three_cube k hk hinert)
    hx hik hjl

/-- Prime factors of `k(9 − k⁶)` from an explicit factorization into primes `≡ 2 (mod 3)`. -/
lemma inert_of_factors {M : ℤ} (L : List ℕ) (hL : ∀ q ∈ L, q.Prime ∧ q % 3 = 2)
    (hN : M.natAbs = L.prod) {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ M) : p % 3 = 2 := by
  have hpd : p ∣ L.prod := by
    rw [← hN]; have := Int.natAbs_dvd_natAbs.mpr hd; simpa using this
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp hpd
  rw [(Nat.prime_dvd_prime_iff_eq hp (hL q hq).1).mp hpq]
  exact (hL q hq).2

/-- **New example: ratio `3/8`.** `k = 2`, `k(9 − k⁶) = −110 = −2·5·11`. -/
theorem no_positivePoint_3_8 : ¬ RectangleQuotient.PositivePoint 3 8 := by
  have h := family_three_cube 2 (by decide) fun p hp hd =>
    inert_of_factors [2, 5, 11] (by intro q hq; fin_cases hq <;> norm_num) (by norm_num) hp hd
  norm_num at h
  exact h

/-- The perpendicular gap ratios `3/8` and `8/3` are impossible in every sorted rational cube
grid. -/
theorem grid_3_8 {x : ResearchClaims.Grid ℚ} (hx : ResearchClaims.SortedRootGrid x)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 3 / 8 ∧
      (x i l ^ 3 - x i j ^ 3) / (x k j ^ 3 - x i j ^ 3) ≠ 8 / 3 :=
  RectangleGapRatio.excluded (by norm_num) (by norm_num) no_positivePoint_3_8 hx hik hjl

/-- `k = 11`: `k(9 − k⁶) = −2⁵·11·23·29·83`; ratio `3/1331`. -/
theorem no_positivePoint_3_1331 : ¬ RectangleQuotient.PositivePoint 3 1331 := by
  have h := family_three_cube 11 (by decide) fun p hp hd =>
    inert_of_factors [2, 2, 2, 2, 2, 11, 23, 29, 83] (by intro q hq; fin_cases hq <;> norm_num)
      (by norm_num) hp hd
  norm_num at h
  exact h

/-- `k = 17`: `k(9 − k⁶) = −2³·5·17·491·1229`; ratio `3/4913`. -/
theorem no_positivePoint_3_4913 : ¬ RectangleQuotient.PositivePoint 3 4913 := by
  have h := family_three_cube 17 (by decide) fun p hp hd =>
    inert_of_factors [2, 2, 2, 5, 17, 491, 1229] (by intro q hq; fin_cases hq <;> norm_num)
      (by norm_num) hp hd
  norm_num at h
  exact h

end OMA.SemiMagicCubes.RatioDescentFamily

#print axioms OMA.SemiMagicCubes.RatioDescentFamily.triple_some
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.add_T
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.tripling_bound
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.composite
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.triple_of_trivial_class
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.weak3
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.rational_points
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.no_point
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.delta_val_crit
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.S1_cube
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.class_inert
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.local3
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.family_three_cube
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.grid_three_cube
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.no_positivePoint_3_8
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.grid_3_8
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.no_positivePoint_3_1331
#print axioms OMA.SemiMagicCubes.RatioDescentFamily.no_positivePoint_3_4913
