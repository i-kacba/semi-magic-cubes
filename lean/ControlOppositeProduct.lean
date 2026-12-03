import ControlGlobalObstruction

/-!
# The opposite-product curve: 2-descent kernel and 2-adic termination

`E : y² = x³ − 607500x + 1524217500` (`ControlGlobalObstruction.OnMordellWeilCurve`) has no rational
2-torsion and no rational isogeny. Its 2-division field is `K = ℚ(φ)`, `φ³ = 60`, and
`θ = −45φ − 75φ²` is a root of the cubic, so `x − θ = x + 45φ + 75φ²`. This file kernel-checks
every step of a complete 2-descent except the image of the descent map, using Mathlib's group law
on `E(ℚ)`. `ControlOppositeProductLocal` then checks the local conditions and reduces that image
to an explicit 8-element group.

* `f_ne_zero`: the cubic has no rational root (mod 7), so `E(ℚ)[2] = 0`.
* `val_double`: every rational point has `v₂(x) ≤ 0`, and `v₂(x(2P)) = v₂(x) − 2`. In integral
  coordinates `(X/Z², Y/Z³)` both `X` and `Y` are odd (mod 16), and the numerator of `x(2P)` is
  odd.
* `divisible_eq_zero`: no nonzero rational point is divisible by every power of 2. This is the
  termination step; it needs no height and no torsion input.
* `halve`: the kernel of the 2-descent map `P ↦ x − θ ∈ K*/K*²` lies in `2E(ℚ)`. If
  `x − θ = γ²`, `γ = a + bφ + cφ²`, then `Q = (x_Q, y_Q)` with `x_Q = (Tr(γ)² − x)/2 = 4a² − 60bc`
  and `y_Q = (γ₁ + γ₂)(γ₂ + γ₃)(γ₃ + γ₁)` is a rational point with tangent slope `Tr(γ) = 3a`, so
  `2Q = ±P`. Two polynomial identities with explicit certificates check this.
* `DescentTrivial`: `x − θ ∈ K*²` for every rational point, i.e. the 2-descent map is trivial
  (`Sel²(E) = 0`).
* `no_point`, `excluded`, `grid`, `four_cubes`: under `DescentTrivial`, `E(ℚ) = {O}`. This gives
  the hypotheses of `ControlGlobalObstruction.excluded_of_curve`, `grid_excludes_ratios` and
  `four_cubes_iff_diagonal`.
-/

namespace OMA.SemiMagicCubes.ControlOppositeProduct

open WeierstrassCurve WeierstrassCurve.Affine ControlGlobalObstruction

/-- `E : y² = x³ − 607500x + 1524217500`. -/
abbrev E : WeierstrassCurve ℚ := ⟨0, 0, 0, -607500, 1524217500⟩

/-- Rational points of `E` with Mathlib's group law. -/
abbrev Pt : Type := E.toAffine.Point

theorem a₁_eq : E.toAffine.a₁ = 0 := rfl
theorem a₂_eq : E.toAffine.a₂ = 0 := rfl
theorem a₃_eq : E.toAffine.a₃ = 0 := rfl
theorem a₄_eq : E.toAffine.a₄ = -607500 := rfl
theorem a₆_eq : E.toAffine.a₆ = 1524217500 := rfl

theorem equation_iff (x y : ℚ) : E.toAffine.Equation x y ↔ OnMordellWeilCurve x y := by
  rw [Affine.equation_iff, a₁_eq, a₃_eq, a₂_eq, a₄_eq, a₆_eq]
  unfold OnMordellWeilCurve
  constructor <;> intro h <;> linear_combination h

theorem disc_ne_zero : E.toAffine.Δ ≠ 0 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

theorem nonsingular_of {x y : ℚ} (h : OnMordellWeilCurve x y) : E.toAffine.Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero disc_ne_zero).mp ((equation_iff x y).mpr h)

theorem negY_eq (x y : ℚ) : E.toAffine.negY x y = -y := by
  simp only [Affine.negY]; ring

/- ## Integral model and the absence of 2-torsion -/

/-- Every rational point is `(X/Z², Y/Z³)` with `X, Z` coprime and `Z > 0`. -/
theorem integral_model {x y : ℚ} (h : OnMordellWeilCurve x y) :
    ∃ X Y Z : ℤ, 0 < Z ∧ IsCoprime X Z ∧ x = X / Z ^ 2 ∧ y = Y / Z ^ 3 := by
  have hXq := Rat.mul_den_eq_num x
  have hYq := Rat.mul_den_eq_num y
  have key : y.num ^ 2 * (x.den : ℤ) ^ 3
      = (y.den : ℤ) ^ 2 * (x.num ^ 3 + x.den * (-607500 * x.num * x.den +
        1524217500 * x.den ^ 2)) := by
    have : ((y.num ^ 2 * (x.den : ℤ) ^ 3 : ℤ) : ℚ)
        = (((y.den : ℤ) ^ 2 * (x.num ^ 3 + x.den * (-607500 * x.num * x.den +
          1524217500 * x.den ^ 2)) : ℤ) : ℚ) := by
      push_cast
      rw [← hXq, ← hYq]
      unfold OnMordellWeilCurve at h
      linear_combination ((y.den : ℚ) ^ 2 * (x.den : ℚ) ^ 3) * h
    exact_mod_cast this
  have hrs : IsCoprime y.num (y.den : ℤ) := Rat.isCoprime_num_den y
  have hpq : IsCoprime x.num (x.den : ℤ) := Rat.isCoprime_num_den x
  have h1 : (y.den : ℤ) ^ 2 ∣ (x.den : ℤ) ^ 3 :=
    (hrs.symm.pow).dvd_of_dvd_mul_left ⟨_, key⟩
  have h2 : (x.den : ℤ) ^ 3 ∣ (y.den : ℤ) ^ 2 := by
    have hd : (x.den : ℤ) ^ 3 ∣ (y.den : ℤ) ^ 2 *
        (x.num ^ 3 + x.den * (-607500 * x.num * x.den + 1524217500 * x.den ^ 2)) :=
      ⟨y.num ^ 2, by rw [← key]; ring⟩
    have hc : IsCoprime ((x.den : ℤ) ^ 3)
        (x.num ^ 3 + x.den * (-607500 * x.num * x.den + 1524217500 * x.den ^ 2)) :=
      IsCoprime.pow_left (IsCoprime.add_mul_left_right_iff.mpr hpq.symm.pow_right)
    exact hc.dvd_of_dvd_mul_right hd
  have hsq : y.den ^ 2 = x.den ^ 3 := by
    have := Int.dvd_antisymm (by positivity) (by positivity) h1 h2
    exact_mod_cast this
  obtain ⟨c, hcs, hcq⟩ :=
    Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow (by norm_num : Nat.Coprime 2 3) hsq
  have hc0 : 0 < c := Nat.pos_of_ne_zero (fun h0 => x.den_ne_zero (by rw [hcq, h0]; norm_num))
  refine ⟨x.num, y.num, c, by exact_mod_cast hc0, ?_, ?_, ?_⟩
  · rw [hcq] at hpq
    push_cast at hpq
    exact (IsCoprime.pow_right_iff (by norm_num)).mp hpq
  · conv_lhs => rw [← Rat.num_div_den x]
    rw [hcq]; push_cast; ring
  · conv_lhs => rw [← Rat.num_div_den y]
    rw [hcs]; push_cast; ring

theorem int_eq {x y : ℚ} {X Y Z : ℤ} (hZ : (Z : ℚ) ≠ 0) (hx : x = X / Z ^ 2) (hy : y = Y / Z ^ 3)
    (h : OnMordellWeilCurve x y) :
    Y ^ 2 = X ^ 3 - 607500 * X * Z ^ 4 + 1524217500 * Z ^ 6 := by
  have hX : (X : ℚ) = x * Z ^ 2 := by rw [hx]; exact (div_mul_cancel₀ _ (pow_ne_zero 2 hZ)).symm
  have hY : (Y : ℚ) = y * Z ^ 3 := by rw [hy]; exact (div_mul_cancel₀ _ (pow_ne_zero 3 hZ)).symm
  have : ((Y ^ 2 : ℤ) : ℚ) = ((X ^ 3 - 607500 * X * Z ^ 4 + 1524217500 * Z ^ 6 : ℤ) : ℚ) := by
    push_cast
    rw [hX, hY]
    unfold OnMordellWeilCurve at h
    linear_combination (Z : ℚ) ^ 6 * h
  exact_mod_cast this

/-- The cubic has no rational root: its homogenization has no nonzero zero mod 7. -/
theorem f_ne_zero (x : ℚ) : x ^ 3 - 607500 * x + 1524217500 ≠ 0 := by
  intro h0
  have hXq := Rat.mul_den_eq_num x
  have key : x.num ^ 3 - 607500 * x.num * x.den ^ 2 + 1524217500 * x.den ^ 3 = 0 := by
    have : ((x.num ^ 3 - 607500 * x.num * x.den ^ 2 + 1524217500 * x.den ^ 3 : ℤ) : ℚ) = 0 := by
      push_cast
      rw [← hXq]
      linear_combination ((x.den : ℚ) ^ 3) * h0
    exact_mod_cast this
  have h7 := congrArg (Int.cast : ℤ → ZMod 7) key
  push_cast at h7
  have test : ∀ a b : ZMod 7, a ^ 3 - 607500 * a * b ^ 2 + 1524217500 * b ^ 3 = 0 →
      a = 0 ∧ b = 0 := by decide
  obtain ⟨ha, hb⟩ := test _ _ h7
  have hpq := (Rat.isCoprime_num_den x).intCast (R := ZMod 7)
  push_cast at hpq
  rw [ha, hb] at hpq
  have : Fact (1 < 7) := ⟨by norm_num⟩
  exact not_isCoprime_zero_zero hpq

theorem y_ne_zero {x y : ℚ} (h : OnMordellWeilCurve x y) : y ≠ 0 := by
  rintro rfl
  unfold OnMordellWeilCurve at h
  exact f_ne_zero x (by linear_combination -h)

/- ## Doubling -/

/-- Doubling in coordinates, from Mathlib's chord-tangent formulas. -/
theorem double_some {x y : ℚ} (h : E.toAffine.Nonsingular x y) :
    ∃ (x' y' : ℚ) (h' : E.toAffine.Nonsingular x' y'),
      (2 : ℕ) • Point.some x y h = Point.some x' y' h' ∧
        x' = ((3 * x ^ 2 - 607500) / (2 * y)) ^ 2 - 2 * x := by
  have hy : y ≠ 0 := y_ne_zero ((equation_iff x y).mp h.1)
  have hneg : y ≠ E.toAffine.negY x y := by
    rw [negY_eq]; intro h'; apply hy; linarith
  have hℓ : E.toAffine.slope x x y y = (3 * x ^ 2 - 607500) / (2 * y) := by
    rw [slope_of_Y_ne rfl hneg, negY_eq, a₂_eq, a₄_eq, a₁_eq]
    congr 1 <;> ring
  rw [two_nsmul, Point.add_self_of_Y_ne hneg]
  refine ⟨_, _, _, rfl, ?_⟩
  rw [hℓ]; simp only [Affine.addX]; ring

/- ## 2-adic depth -/

instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- In integral coordinates `X` and `Y` are odd. -/
theorem odd_coords {X Y Z : ℤ} (hXZ : IsCoprime X Z)
    (h : Y ^ 2 = X ^ 3 - 607500 * X * Z ^ 4 + 1524217500 * Z ^ 6) :
    ¬ (2 : ℤ) ∣ X ∧ ¬ (2 : ℤ) ∣ Y := by
  have par : ∀ n : ℤ, ¬ (2 : ℤ) ∣ n ↔ (n : ZMod 16).val % 2 = 1 := fun n => by
    have h16 := ZMod.val_intCast (n := 16) n
    constructor <;> intro h' <;> omega
  by_cases hZ : (2 : ℤ) ∣ Z
  · have hX : ¬ (2 : ℤ) ∣ X := fun hX => Int.prime_two.not_isUnit (hXZ.isUnit_of_dvd' hX hZ)
    refine ⟨hX, fun hY => hX (Int.prime_two.dvd_of_dvd_pow (n := 3) ?_)⟩
    obtain ⟨z, rfl⟩ := hZ
    have e : X ^ 3 = Y ^ 2 + 2 * (303750 * X * 16 * z ^ 4 - 762108750 * 64 * z ^ 6) := by
      linear_combination -h
    rw [e]
    exact dvd_add (dvd_pow hY two_ne_zero) (dvd_mul_right 2 _)
  · have h16 := congrArg (Int.cast : ℤ → ZMod 16) h
    push_cast at h16
    have key : ∀ a b d : ZMod 16, d.val % 2 = 1 →
        b ^ 2 = a ^ 3 - 607500 * a * d ^ 4 + 1524217500 * d ^ 6 →
        a.val % 2 = 1 ∧ b.val % 2 = 1 := by decide +kernel
    obtain ⟨ha, hb⟩ := key _ _ _ ((par Z).mp hZ) h16
    exact ⟨(par X).mpr ha, (par Y).mpr hb⟩

theorem val_odd (n : ℤ) (hn : ¬ (2 : ℤ) ∣ n) : padicValRat 2 (n : ℚ) = 0 := by
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (by exact_mod_cast hn)]
  rfl

theorem val_four : padicValRat 2 (4 : ℚ) = 2 := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, h2]
  norm_num

/-- **Depth.** Every rational point has `v₂(x) ≤ 0`, and doubling lowers `v₂(x)` by exactly 2. -/
theorem val_double {x y x' y' : ℚ} {h : E.toAffine.Nonsingular x y}
    {h' : E.toAffine.Nonsingular x' y'}
    (e : (2 : ℕ) • Point.some x y h = Point.some x' y' h') :
    padicValRat 2 x ≤ 0 ∧ padicValRat 2 x' = padicValRat 2 x - 2 := by
  have hc := (equation_iff x y).mp h.1
  obtain ⟨x₂, y₂, h₂, e₂, hx₂⟩ := double_some h
  have hxx : x' = x₂ := by
    rw [e₂] at e
    exact ((Point.some.injEq _ _ _ _ _ _).mp e).1.symm
  obtain ⟨X, Y, Z, hZ, hXZ, hX, hY⟩ := integral_model hc
  have hZq : (Z : ℚ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hint := int_eq hZq hX hY hc
  obtain ⟨hXo, hYo⟩ := odd_coords hXZ hint
  have hXq : (X : ℚ) ≠ 0 := fun h0 =>
    hXo (by rw [show X = 0 by exact_mod_cast h0]; exact dvd_zero 2)
  have hYq : (Y : ℚ) ≠ 0 := fun h0 =>
    hYo (by rw [show Y = 0 by exact_mod_cast h0]; exact dvd_zero 2)
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = X ^ 4 + 1215000 * X ^ 2 * Z ^ 4 - 12193740000 * X * Z ^ 6 +
      369056250000 * Z ^ 8 := ⟨_, rfl⟩
  have hNo : ¬ (2 : ℤ) ∣ N := by
    intro hN2
    apply hXo
    apply Int.prime_two.dvd_of_dvd_pow (n := 4)
    have e' : X ^ 4 = N - 2 * (607500 * X ^ 2 * Z ^ 4 - 6096870000 * X * Z ^ 6 +
        184528125000 * Z ^ 8) := by rw [hN]; ring
    rw [e']
    exact dvd_sub hN2 (dvd_mul_right 2 _)
  have hNq : (N : ℚ) ≠ 0 := fun h0 =>
    hNo (by rw [show N = 0 by exact_mod_cast h0]; exact dvd_zero 2)
  -- The numerator of `x(2P)`, before using the curve equation, equals `N`.
  have hNN : (3 * X ^ 2 - 607500 * Z ^ 4) ^ 2 - 8 * X * Y ^ 2 = N := by
    rw [hN]; linear_combination (-8 * X) * hint
  have hx' : x' = (N : ℚ) / (4 * (Y : ℚ) ^ 2 * (Z : ℚ) ^ 2) := by
    rw [hxx, hx₂, ← hNN, hX, hY]
    push_cast
    field_simp
    ring
  have hvx : padicValRat 2 x = -2 * padicValRat 2 (Z : ℚ) := by
    rw [hX, padicValRat.div hXq (pow_ne_zero 2 hZq), padicValRat.pow, val_odd X hXo]
    push_cast; ring
  have hvx' : padicValRat 2 x' = -2 - 2 * padicValRat 2 (Z : ℚ) := by
    have hY2 : (Y : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hYq
    have hZ2 : (Z : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hZq
    have h4Y : (4 : ℚ) * (Y : ℚ) ^ 2 ≠ 0 := mul_ne_zero four_ne_zero hY2
    rw [hx', padicValRat.div hNq (mul_ne_zero h4Y hZ2), padicValRat.mul h4Y hZ2,
      padicValRat.mul four_ne_zero hY2, padicValRat.pow, padicValRat.pow, val_four,
      val_odd Y hYo, val_odd N hNo]
    push_cast; ring
  have hvZ : 0 ≤ padicValRat 2 (Z : ℚ) := by rw [padicValRat.of_int]; positivity
  exact ⟨by rw [hvx]; linarith, by rw [hvx', hvx]; ring⟩

/-- After `k` doublings the abscissa has `v₂ ≤ −2k`. -/
theorem val_pow (Q : Pt) : ∀ (k : ℕ) (x y : ℚ) (h : E.toAffine.Nonsingular x y),
    (2 ^ k : ℕ) • Q = Point.some x y h → padicValRat 2 x ≤ -2 * k := by
  intro k
  induction k with
  | zero =>
    intro x y h _
    obtain ⟨x₂, y₂, h₂, e₂, -⟩ := double_some h
    have := (val_double e₂).1
    simpa using this
  | succ k ih =>
    intro x y h e
    rw [pow_succ, mul_nsmul] at e
    rcases hP : (2 ^ k : ℕ) • Q with _ | ⟨x₀, y₀, h₀⟩
    · rw [hP] at e
      change (2 : ℕ) • (0 : Pt) = _ at e
      rw [nsmul_zero] at e
      exact absurd e.symm (Point.some_ne_zero h)
    · rw [hP] at e
      have h1 := ih x₀ y₀ h₀ hP
      have h2 := (val_double e).2
      push_cast
      linarith

/-- **Termination.** No nonzero rational point is divisible by every power of 2. -/
theorem divisible_eq_zero (P : Pt) (hP : ∀ k : ℕ, ∃ Q : Pt, P = (2 ^ k : ℕ) • Q) : P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · exfalso
    obtain ⟨Q, hQ⟩ := hP ((padicValRat 2 x).natAbs + 1)
    have h1 := val_pow Q _ x y h hQ.symm
    have h2 : (((padicValRat 2 x).natAbs + 1 : ℕ) : ℤ) = |padicValRat 2 x| + 1 := by
      rw [Nat.cast_add, Int.natCast_natAbs, Nat.cast_one]
    rw [h2] at h1
    linarith [abs_nonneg (padicValRat 2 x), neg_abs_le (padicValRat 2 x)]

/-- Weak Mordell–Weil for `[2]`: `E(ℚ) = 2E(ℚ)`. -/
def Weak2 : Prop := ∀ P : Pt, ∃ Q : Pt, P = (2 : ℕ) • Q

theorem eq_zero_of_weak2 (hW : Weak2) (P : Pt) : P = 0 := by
  apply divisible_eq_zero
  intro k
  induction k generalizing P with
  | zero => exact ⟨P, by rw [pow_zero, one_nsmul]⟩
  | succ k ih =>
    obtain ⟨Q₁, hQ₁⟩ := hW P
    obtain ⟨Q, hQ⟩ := ih Q₁
    exact ⟨Q, by rw [hQ₁, hQ, ← mul_nsmul, ← pow_succ]⟩

/- ## The kernel of the 2-descent map -/

/-- `x − θ` is a square in `K = ℚ(φ)`, `φ³ = 60`, where `θ = −45φ − 75φ²` is a root of the cubic:
`(a + bφ + cφ²)² = x + 45φ + 75φ²`, coefficient by coefficient. -/
def CubicSquare (x : ℚ) : Prop :=
  ∃ a b c : ℚ, a ^ 2 + 120 * b * c = x ∧ 2 * a * b + 60 * c ^ 2 = 45 ∧ b ^ 2 + 2 * a * c = 75

/-- `x_Q = (Tr(γ)² − x)/2` with `Tr(γ) = 3a`. -/
def halfX (a b c : ℚ) : ℚ := 4 * a ^ 2 - 60 * b * c

/-- `y_Q = Tr(γ) e₂(γ) − N(γ) = (γ₁ + γ₂)(γ₂ + γ₃)(γ₃ + γ₁)`. -/
def halfY (a b c : ℚ) : ℚ := 8 * a ^ 3 - 360 * a * b * c - 60 * b ^ 3 - 3600 * c ^ 3

theorem half_on_curve {a b c : ℚ} (h1 : 2 * a * b + 60 * c ^ 2 = 45)
    (h2 : b ^ 2 + 2 * a * c = 75) : OnMordellWeilCurve (halfX a b c) (halfY a b c) := by
  unfold OnMordellWeilCurve halfX halfY
  linear_combination
    (-1440 * a ^ 3 * c - 480 * a ^ 2 * b ^ 2 + 50400 * a * b * c ^ 2 + 5400 * a * b +
      18000 * b ^ 3 * c - 540000 * b * c + 216000 * c ^ 4 + 162000 * c ^ 2 + 121500) * h1 +
    (14400 * a ^ 2 * c ^ 2 - 32400 * a ^ 2 + 540000 * a * c + 3600 * b ^ 4 + 270000 * b ^ 2 -
      432000 * b * c ^ 3 + 810000 * b * c + 20250000) * h2

theorem half_slope {a b c : ℚ} (h1 : 2 * a * b + 60 * c ^ 2 = 45)
    (h2 : b ^ 2 + 2 * a * c = 75) :
    3 * halfX a b c ^ 2 - 607500 = 2 * (3 * a) * halfY a b c := by
  unfold halfX halfY
  linear_combination (360 * a * c + 180 * b ^ 2) * h1 + 8100 * h2

/-- **Halving.** The kernel of the 2-descent map lies in `2E(ℚ)`. -/
theorem halve {x y : ℚ} (h : E.toAffine.Nonsingular x y) (hc : CubicSquare x) :
    ∃ Q : Pt, Point.some x y h = (2 : ℕ) • Q := by
  obtain ⟨a, b, c, hx, h1, h2⟩ := hc
  have hQc := half_on_curve h1 h2
  have hQ := nonsingular_of hQc
  have hyQ := y_ne_zero hQc
  obtain ⟨x', y', h', e, hx'⟩ := double_some hQ
  have hs : (3 * halfX a b c ^ 2 - 607500) / (2 * halfY a b c) = 3 * a := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hyQ), half_slope h1 h2]; ring
  have hxx : x' = x := by
    rw [hx', hs, ← hx]; unfold halfX; ring
  have hc0 := (equation_iff x y).mp h.1
  have hc' := (equation_iff x' y').mp h'.1
  rw [hxx] at hc'
  have hyy : (y' - y) * (y' + y) = 0 := by
    unfold OnMordellWeilCurve at hc0 hc'
    linear_combination hc' - hc0
  rcases mul_eq_zero.mp hyy with h0 | h0
  · refine ⟨Point.some _ _ hQ, ?_⟩
    rw [e]
    simp only [Point.some.injEq]
    exact ⟨hxx.symm, by linarith⟩
  · refine ⟨-Point.some _ _ hQ, ?_⟩
    rw [neg_nsmul, e, Point.neg_some]
    simp only [Point.some.injEq]
    refine ⟨hxx.symm, ?_⟩
    rw [negY_eq]
    linarith

/- ## The remaining input and its consequences -/

/-- The 2-descent map `P ↦ x − θ ∈ K*/K*²` is trivial (`Sel²(E) = 0`).
`ControlOppositeProductLocal.descentTrivial_of_image` derives it from the global half alone, the
image lying in an explicit 8-element subgroup of `K(S, 2)`, by kernel-checking the local
conditions at 2, 47 and 53. -/
def DescentTrivial : Prop := ∀ x y : ℚ, OnMordellWeilCurve x y → CubicSquare x

theorem weak2_of_descent (hD : DescentTrivial) : Weak2 := by
  intro P
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, by rw [nsmul_zero]; rfl⟩
  · exact halve h (hD x y ((equation_iff x y).mp h.1))

/-- Under `DescentTrivial`, `E(ℚ) = {O}`: there is no affine rational point. -/
theorem no_point (hD : DescentTrivial) (x y : ℚ) : ¬ OnMordellWeilCurve x y := fun hc =>
  Point.some_ne_zero (nonsingular_of hc) (eq_zero_of_weak2 (weak2_of_descent hD) _)

/-- The rectangle `0, 47, 53, 100` and the 36-quotient control are not realizable. -/
theorem excluded (hD : DescentTrivial) :
    ¬ ShapeTranslate.Realizable corners ∧
      ¬ ShapeTranslate.Realizable CommonBaseDenominator.shape :=
  excluded_of_curve fun x y _ => no_point hD x y

/-- Perpendicular cube-gap ratios `47/53` and `53/47` are excluded in every sorted root grid. -/
theorem grid (hD : DescentTrivial) {g : ResearchClaims.Grid ℚ}
    (hg : ResearchClaims.SortedRootGrid g) {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    (g i l ^ 3 - g i j ^ 3) / (g k j ^ 3 - g i j ^ 3) ≠ 47 / 53 ∧
      (g i l ^ 3 - g i j ^ 3) / (g k j ^ 3 - g i j ^ 3) ≠ 53 / 47 :=
  grid_excludes_ratios (fun x y _ => no_point hD x y) hg hik hjl

/-- Four cubes at offsets `0, 47, 53, 100` are in arithmetic proportion only on the diagonal. -/
theorem four_cubes (hD : DescentTrivial) (u v w z : ℚ) :
    (53 * (v ^ 3 - u ^ 3) = 47 * (w ^ 3 - u ^ 3) ∧ 100 * (v ^ 3 - u ^ 3) = 47 * (z ^ 3 - u ^ 3)) ↔
      u = v ∧ v = w ∧ w = z :=
  four_cubes_iff_diagonal (no_point hD) u v w z

end OMA.SemiMagicCubes.ControlOppositeProduct

#print axioms OMA.SemiMagicCubes.ControlOppositeProduct.f_ne_zero
#print axioms OMA.SemiMagicCubes.ControlOppositeProduct.val_double
#print axioms OMA.SemiMagicCubes.ControlOppositeProduct.divisible_eq_zero
#print axioms OMA.SemiMagicCubes.ControlOppositeProduct.eq_zero_of_weak2
#print axioms OMA.SemiMagicCubes.ControlOppositeProduct.halve
#print axioms OMA.SemiMagicCubes.ControlOppositeProduct.weak2_of_descent
#print axioms OMA.SemiMagicCubes.ControlOppositeProduct.no_point
#print axioms OMA.SemiMagicCubes.ControlOppositeProduct.excluded
#print axioms OMA.SemiMagicCubes.ControlOppositeProduct.grid
#print axioms OMA.SemiMagicCubes.ControlOppositeProduct.four_cubes
