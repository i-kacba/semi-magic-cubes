import RectangleQuotient

/-!
# Perpendicular gap ratio 3

A sorted root grid with a vertical gap equal to three times a horizontal gap, or the reverse,
contains four positive rational cubes at the offsets `T, T + L, T + 3L, T + 4L` (`0, 1, 3, 4`, no
three in arithmetic progression).

* `four_cubes_cubic` (unconditional): such cubes `a < b < c < d` give the point
  `(P : Q : R) = (ac : bd : ab − cd)` with `R < 0` on the plane cubic
  `D : 3P³ − 3Q³ − R³ = 3PQR`. This is the descent step: both factors `Y ∓ (3X + 36)` of the
  rectangle point on `Y² = X³ + (3X + 36)²` are cubes, `−(6P/R)³` and `−(6Q/R)³`.
* `cubic_to_quotient` (unconditional): a point of `D` with `R ≠ 0` and `PQ > 0` maps to the
  point `(36PQ/R², −108(P³+Q³)/R³)` with positive abscissa on `Y² = X³ + (3X + 36)²`, the
  `RectangleQuotient.PositivePoint 3 1` curve.
* `minimal_model`: the change of variables `X = 4x − 4`, `Y = 8y + 4x` takes Cremona's model
  `y² + xy = x³ − x² + 12x + 8` to `Y² = X³ + (3X + 36)²`; its discriminant is `−2³·3⁹`.

* `general_factor_cubes` (all ratios `m/n`): every rectangle gives a point of
  `m P³ − m Q³ − n R³ = 3n PQR`, and both factors `Y ∓ (3nX + 4nm²)` of the image point are the
  cubes `−(2mP/R)³` and `−(2mQ/R)³`.
* Descent on `D` (unconditional): for an integral point `3 ∣ R` (`three_dvd_R`); with `R = 3T`,
  `s = P − Q − T` and `N = P² + Q² + T² + PQ − QT + PT` satisfy `s·N = (2T)³`
  (`fourier_identity`; this is `x³ + y³ + z³ − 3xyz = (2T)³` for `(x, y, z) = (P, −Q, −T)`);
  for a primitive point every common prime of `s` and `N` is 2 or 3 (`fourier_support`); hence
  at every prime `p ≥ 5` both `s` and `N` have valuation divisible by 3 (`fourier_valuation`).
* `primitive_reduction`: `OnlyBasePoint` follows from its integral form `PrimitiveTrivial`.

Here the exclusion (`grid_ratio_three`) is stated under the hypothesis `OnlyBasePoint` (the only
rational point of `D` is `(1 : 1 : 0)`), or under `¬ PositivePoint 3 1` (`grid_ratio_three'`).
The second hypothesis is proved in `RatioThreeDescent` by a complete 3-isogeny descent, so
`RatioThreeDescent.grid_ratio_three` is unconditional. The curves in this isogeny class have no
complex multiplication, since `j = 9261/8` is not an algebraic integer and isogenies preserve
CM. So no isogeny reaches a cube-sum curve.
-/

namespace OMA.SemiMagicCubes.RatioThreeExclusion

open ResearchClaims RectangleQuotient

/-- The plane cubic `D : 3P³ − 3Q³ − R³ = 3PQR` reached by the descent. -/
def OnD (P Q R : ℚ) : Prop := 3 * P ^ 3 - 3 * Q ^ 3 - R ^ 3 = 3 * P * Q * R

/-- **Outstanding hypothesis.** `(1 : 1 : 0)` is the only rational point of `D`. -/
def OnlyBasePoint : Prop := ∀ P Q R : ℚ, OnD P Q R → R = 0

/-- The ratio-3 quotient of `RectangleQuotient` is `Y² = X³ + (3X + 36)²`. -/
theorem positivePoint_three_one :
    PositivePoint 3 1 ↔ ∃ X Y : ℚ, 0 < X ∧ Y ^ 2 = X ^ 3 + (3 * X + 36) ^ 2 := by
  unfold PositivePoint
  constructor <;> rintro ⟨X, Y, hX, h⟩ <;> exact ⟨X, Y, hX, by linear_combination h⟩

/-- Cremona's minimal model `y² + xy = x³ − x² + 12x + 8` maps onto the quotient curve by
`X = 4x − 4`, `Y = 8y + 4x`; its discriminant is `−2³·3⁹`. -/
theorem minimal_model (x y : ℚ) (h : y ^ 2 + x * y = x ^ 3 - x ^ 2 + 12 * x + 8) :
    (8 * y + 4 * x) ^ 2 = (4 * x - 4) ^ 3 + (3 * (4 * x - 4) + 36) ^ 2 := by
  linear_combination 64 * h

theorem minimal_model_disc : (WeierstrassCurve.mk (1 : ℚ) (-1) 0 12 8).Δ = -(2 ^ 3 * 3 ^ 9) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

/-- The discriminant of `Y² = X³ + 9X² + 216X + 1296` is `−2¹⁵·3⁹`. -/
theorem quotient_disc : (WeierstrassCurve.mk (0 : ℚ) 9 0 216 1296).Δ = -(2 ^ 15 * 3 ^ 9) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

/-- The two affine points with abscissa zero are the rational 3-torsion. -/
theorem torsion_points : (36 : ℚ) ^ 2 = 0 ^ 3 + (3 * 0 + 36) ^ 2 ∧
    (-36 : ℚ) ^ 2 = 0 ^ 3 + (3 * 0 + 36) ^ 2 := by norm_num

/-- **Descent step.** Four positive rational cubes at `T, T + L, T + 3L, T + 4L` give a point of
`D` with `R = ab − cd < 0` and `P, Q > 0`. -/
theorem four_cubes_cubic {a b c d L : ℚ} (ha : 0 < a) (hL : 0 < L) (hb : b ^ 3 = a ^ 3 + L)
    (hc : c ^ 3 = a ^ 3 + 3 * L) (hd : d ^ 3 = a ^ 3 + 4 * L) :
    OnD (a * c) (b * d) (a * b - c * d) ∧ a * b - c * d < 0 ∧ 0 < a * c ∧ 0 < b * d := by
  have mono := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  have ab : a < b := mono.lt_iff_lt.mp (by linarith)
  have ac : a < c := mono.lt_iff_lt.mp (by linarith)
  have bd : b < d := mono.lt_iff_lt.mp (by linarith)
  have hb0 : 0 < b := ha.trans ab
  have hc0 : 0 < c := ha.trans ac
  have hd0 : 0 < d := hb0.trans bd
  refine ⟨?_, ?_, mul_pos ha hc0, mul_pos hb0 hd0⟩
  · unfold OnD
    -- 3(a³c³ − b³d³) = a³b³ − c³d³ on the rectangle
    have key : 3 * (a ^ 3 * c ^ 3 - b ^ 3 * d ^ 3) = a ^ 3 * b ^ 3 - c ^ 3 * d ^ 3 := by
      rw [hb, hc, hd]; ring
    linear_combination key
  · have : a * b < c * d := mul_lt_mul'' ac bd ha.le hb0.le
    linarith

/-- The two cube factors of the rectangle point: `D` maps to the quotient curve. -/
theorem cubic_to_quotient {P Q R : ℚ} (h : OnD P Q R) (hR : R ≠ 0) (hPQ : 0 < P * Q) :
    PositivePoint 3 1 := by
  rw [positivePoint_three_one]
  have hR2 : 0 < R ^ 2 := lt_of_le_of_ne (sq_nonneg R) (Ne.symm (pow_ne_zero 2 hR))
  refine ⟨36 * P * Q / R ^ 2, -108 * (P ^ 3 + Q ^ 3) / R ^ 3,
    div_pos (by linarith) hR2, ?_⟩
  unfold OnD at h
  have key : R * (R ^ 2 + 3 * P * Q) = 3 * (P ^ 3 - Q ^ 3) := by linear_combination -h
  have k2 : R ^ 2 * (R ^ 2 + 3 * P * Q) ^ 2 = 9 * (P ^ 3 - Q ^ 3) ^ 2 := by
    rw [show R ^ 2 * (R ^ 2 + 3 * P * Q) ^ 2 = (R * (R ^ 2 + 3 * P * Q)) ^ 2 by ring, key]; ring
  have e : (-108 * (P ^ 3 + Q ^ 3) / R ^ 3) ^ 2 -
      ((36 * P * Q / R ^ 2) ^ 3 + (3 * (36 * P * Q / R ^ 2) + 36) ^ 2) =
      (11664 * (P ^ 3 + Q ^ 3) ^ 2 - 46656 * P ^ 3 * Q ^ 3 -
        1296 * (R ^ 2 * (R ^ 2 + 3 * P * Q) ^ 2)) / R ^ 6 := by
    field_simp; ring
  rw [k2] at e
  have e0 : (11664 * (P ^ 3 + Q ^ 3) ^ 2 - 46656 * P ^ 3 * Q ^ 3 -
      1296 * (9 * (P ^ 3 - Q ^ 3) ^ 2)) = 0 := by ring
  rw [e0, zero_div] at e
  linarith

/-- Four positive rational cubes at offsets `0, 1, 3, 4` contradict `OnlyBasePoint`. -/
theorem four_cubes_excluded (hD : OnlyBasePoint) {a b c d L : ℚ} (ha : 0 < a) (hL : 0 < L)
    (hb : b ^ 3 = a ^ 3 + L) (hc : c ^ 3 = a ^ 3 + 3 * L) (hd : d ^ 3 = a ^ 3 + 4 * L) : False := by
  obtain ⟨hD', hR, -, -⟩ := four_cubes_cubic ha hL hb hc hd
  exact hR.ne (hD _ _ _ hD')

/-- The same under the note's hypothesis on the quotient curve. -/
theorem four_cubes_excluded' (hE : ¬ PositivePoint 3 1) {a b c d L : ℚ} (ha : 0 < a)
    (hL : 0 < L) (hb : b ^ 3 = a ^ 3 + L) (hc : c ^ 3 = a ^ 3 + 3 * L)
    (hd : d ^ 3 = a ^ 3 + 4 * L) : False := by
  obtain ⟨hD', hR, hP, hQ⟩ := four_cubes_cubic ha hL hb hc hd
  exact hE (cubic_to_quotient hD' hR.ne (mul_pos hP hQ))

/-- A sorted grid with a horizontal gap `H` and a vertical gap `3H`, or the reverse, contains
four positive cubes at offsets `0, 1, 3, 4`. -/
theorem grid_four_cubes {x : Grid ℚ} (hx : SortedRootGrid x) {i k j l : Fin 3} (hik : i < k)
    (hjl : j < l)
    (h3 : x k 0 ^ 3 - x i 0 ^ 3 = 3 * (x 0 l ^ 3 - x 0 j ^ 3) ∨
      x 0 l ^ 3 - x 0 j ^ 3 = 3 * (x k 0 ^ 3 - x i 0 ^ 3)) :
    ∃ a b c d L : ℚ, 0 < a ∧ 0 < L ∧ b ^ 3 = a ^ 3 + L ∧ c ^ 3 = a ^ 3 + 3 * L ∧
      d ^ 3 = a ^ 3 + 4 * L := by
  obtain ⟨-, hpos, hrow, hcol, hadd⟩ := hx
  have mono := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  have hH : 0 < x 0 l ^ 3 - x 0 j ^ 3 := sub_pos.mpr (mono (hrow 0 hjl))
  have hV : 0 < x k 0 ^ 3 - x i 0 ^ 3 := sub_pos.mpr (mono (hcol 0 hik))
  have e1 := hadd i j
  have e2 := hadd i l
  have e3 := hadd k j
  have e4 := hadd k l
  rcases h3 with h | h
  · exact ⟨x i j, x i l, x k j, x k l, x 0 l ^ 3 - x 0 j ^ 3, hpos i j, hH,
      by linarith, by linarith, by linarith⟩
  · exact ⟨x i j, x k j, x i l, x k l, x k 0 ^ 3 - x i 0 ^ 3, hpos i j, hV,
      by linarith, by linarith, by linarith⟩

/-- **Universal exclusion of perpendicular gap ratio 3, both orientations**, under the exact
outstanding hypothesis `OnlyBasePoint`. -/
theorem grid_ratio_three (hD : OnlyBasePoint) {x : Grid ℚ} (hx : SortedRootGrid x)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    x k 0 ^ 3 - x i 0 ^ 3 ≠ 3 * (x 0 l ^ 3 - x 0 j ^ 3) ∧
      x 0 l ^ 3 - x 0 j ^ 3 ≠ 3 * (x k 0 ^ 3 - x i 0 ^ 3) := by
  constructor <;> intro h
  · obtain ⟨a, b, c, d, L, ha, hL, hb, hc, hd⟩ := grid_four_cubes hx hik hjl (Or.inl h)
    exact four_cubes_excluded hD ha hL hb hc hd
  · obtain ⟨a, b, c, d, L, ha, hL, hb, hc, hd⟩ := grid_four_cubes hx hik hjl (Or.inr h)
    exact four_cubes_excluded hD ha hL hb hc hd

/-- The same exclusion under the hypothesis `¬ PositivePoint 3 1` of the earlier note. -/
theorem grid_ratio_three' (hE : ¬ PositivePoint 3 1) {x : Grid ℚ} (hx : SortedRootGrid x)
    {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    x k 0 ^ 3 - x i 0 ^ 3 ≠ 3 * (x 0 l ^ 3 - x 0 j ^ 3) ∧
      x 0 l ^ 3 - x 0 j ^ 3 ≠ 3 * (x k 0 ^ 3 - x i 0 ^ 3) := by
  constructor <;> intro h
  · obtain ⟨a, b, c, d, L, ha, hL, hb, hc, hd⟩ := grid_four_cubes hx hik hjl (Or.inl h)
    exact four_cubes_excluded' hE ha hL hb hc hd
  · obtain ⟨a, b, c, d, L, ha, hL, hb, hc, hd⟩ := grid_four_cubes hx hik hjl (Or.inr h)
    exact four_cubes_excluded' hE ha hL hb hc hd

/-! ## The factor cubes for every gap ratio -/

/-- Every rectangle with gaps `nL` and `mL` gives a point of `m P³ − m Q³ − n R³ = 3n PQR`
at `(P, Q, R) = (ac, bd, ab − cd)`. -/
theorem general_rectangle_cubic {a b c d m n L : ℚ} (hb : b ^ 3 = a ^ 3 + n * L)
    (hc : c ^ 3 = a ^ 3 + m * L) (hd : d ^ 3 = a ^ 3 + m * L + n * L) :
    m * (a * c) ^ 3 - m * (b * d) ^ 3 - n * (a * b - c * d) ^ 3 =
      3 * n * (a * c) * (b * d) * (a * b - c * d) := by
  have key : m * (a ^ 3 * c ^ 3 - b ^ 3 * d ^ 3) = n * (a ^ 3 * b ^ 3 - c ^ 3 * d ^ 3) := by
    rw [hb, hc, hd]; ring
  linear_combination key

/-- **Factor cubes.** For a point of `m P³ − m Q³ − n R³ = 3n PQR` with `R ≠ 0`, the point
`X = 4m²PQ/R²`, `Y = −4m³(P³+Q³)/R³` lies on `Y² = X³ + (3nX + 4nm²)²`, and both factors are
cubes. -/
theorem general_factor_cubes {m n P Q R : ℚ}
    (h : m * P ^ 3 - m * Q ^ 3 - n * R ^ 3 = 3 * n * P * Q * R) (hR : R ≠ 0) :
    -4 * m ^ 3 * (P ^ 3 + Q ^ 3) / R ^ 3 - (3 * n * (4 * m ^ 2 * P * Q / R ^ 2) + 4 * n * m ^ 2) =
        -(2 * m * P / R) ^ 3 ∧
      -4 * m ^ 3 * (P ^ 3 + Q ^ 3) / R ^ 3 + (3 * n * (4 * m ^ 2 * P * Q / R ^ 2) + 4 * n * m ^ 2) =
        -(2 * m * Q / R) ^ 3 ∧
      (-4 * m ^ 3 * (P ^ 3 + Q ^ 3) / R ^ 3) ^ 2 =
        (4 * m ^ 2 * P * Q / R ^ 2) ^ 3 + (3 * n * (4 * m ^ 2 * P * Q / R ^ 2) + 4 * n * m ^ 2) ^ 2 := by
  have hR3 : R ^ 3 ≠ 0 := pow_ne_zero 3 hR
  have u : -4 * m ^ 3 * (P ^ 3 + Q ^ 3) / R ^ 3 - (3 * n * (4 * m ^ 2 * P * Q / R ^ 2) + 4 * n * m ^ 2) =
      -(2 * m * P / R) ^ 3 := by
    field_simp; linear_combination (4 * m ^ 2) * h
  have v : -4 * m ^ 3 * (P ^ 3 + Q ^ 3) / R ^ 3 + (3 * n * (4 * m ^ 2 * P * Q / R ^ 2) + 4 * n * m ^ 2) =
      -(2 * m * Q / R) ^ 3 := by
    field_simp; linear_combination (-4 * m ^ 2) * h
  refine ⟨u, v, ?_⟩
  have uv := congrArg₂ (· * ·) u v
  have : (4 * m ^ 2 * P * Q / R ^ 2) ^ 3 = (-(2 * m * P / R) ^ 3) * (-(2 * m * Q / R) ^ 3) := by
    field_simp; ring
  rw [this, ← uv]; ring

/-! ## Unconditional descent facts on `D` -/

theorem three_dvd_R {P Q R : ℤ} (h : 3 * P ^ 3 - 3 * Q ^ 3 - R ^ 3 = 3 * P * Q * R) : 3 ∣ R :=
  Int.prime_three.dvd_of_dvd_pow (n := 3) ⟨P ^ 3 - Q ^ 3 - P * Q * R, by linarith⟩

/-- The reduced equation after `R = 3T`. -/
theorem reduced_equation {P Q T : ℤ}
    (h : 3 * P ^ 3 - 3 * Q ^ 3 - (3 * T) ^ 3 = 3 * P * Q * (3 * T)) :
    P ^ 3 - Q ^ 3 - 9 * T ^ 3 = 3 * P * Q * T := by linarith

/-- **Fourier identity.** `x³ + y³ + z³ − 3xyz = (x+y+z)(x²+y²+z²−xy−yz−zx)` at
`(x, y, z) = (P, −Q, −T)` equals `(2T)³`. -/
theorem fourier_identity {P Q T : ℤ} (h : P ^ 3 - Q ^ 3 - 9 * T ^ 3 = 3 * P * Q * T) :
    (P - Q - T) * (P ^ 2 + Q ^ 2 + T ^ 2 + P * Q - Q * T + P * T) = (2 * T) ^ 3 := by
  linear_combination h

/-- **Fourier support.** For a primitive point, a prime dividing both factors is 2 or 3. -/
theorem fourier_support {P Q T : ℤ} (h : P ^ 3 - Q ^ 3 - 9 * T ^ 3 = 3 * P * Q * T)
    (hprim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P → (p : ℤ) ∣ Q → (p : ℤ) ∣ T → False)
    {p : ℕ} (hp : p.Prime) (hs : (p : ℤ) ∣ P - Q - T)
    (hN : (p : ℤ) ∣ P ^ 2 + Q ^ 2 + T ^ 2 + P * Q - Q * T + P * T) : p = 2 ∨ p = 3 := by
  by_contra hne
  push Not at hne
  obtain ⟨h2, h3⟩ := hne
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have not_dvd_small : ∀ k : ℕ, k.Prime → k ≠ p → ¬ (p : ℤ) ∣ (k : ℤ) := by
    intro k hk hkp hdvd
    exact hkp ((Nat.prime_dvd_prime_iff_eq hp hk).mp (by exact_mod_cast hdvd)).symm
  have n2 : ¬ (p : ℤ) ∣ 2 := by
    have := not_dvd_small 2 Nat.prime_two (Ne.symm h2); exact_mod_cast this
  have n3 : ¬ (p : ℤ) ∣ 3 := by
    have := not_dvd_small 3 Nat.prime_three (Ne.symm h3); exact_mod_cast this
  -- p ∣ T
  have hT : (p : ℤ) ∣ T := by
    have h8 : (p : ℤ) ∣ 2 ^ 3 * T ^ 3 := by
      rw [show (2 : ℤ) ^ 3 * T ^ 3 = (2 * T) ^ 3 by ring, ← fourier_identity h]
      exact hs.mul_right _
    rcases hpz.dvd_or_dvd h8 with h | h
    · exact absurd (hpz.dvd_of_dvd_pow h) n2
    · exact hpz.dvd_of_dvd_pow h
  -- p ∣ PQ − QT + PT
  have he : (p : ℤ) ∣ 3 * (P * Q - Q * T + P * T) := by
    have e : 3 * (P * Q - Q * T + P * T) =
        (P ^ 2 + Q ^ 2 + T ^ 2 + P * Q - Q * T + P * T) - (P - Q - T) ^ 2 := by ring
    rw [e]; exact dvd_sub hN (dvd_pow hs two_ne_zero)
  have he' : (p : ℤ) ∣ P * Q - Q * T + P * T := by
    rcases hpz.dvd_or_dvd he with h | h
    · exact absurd h n3
    · exact h
  have hPQ : (p : ℤ) ∣ P * Q := by
    have e2 : P * Q = (P * Q - Q * T + P * T) + Q * T - P * T := by ring
    rw [e2]; exact dvd_sub (dvd_add he' (hT.mul_left Q)) (hT.mul_left P)
  have hPmQ : (p : ℤ) ∣ P - Q := by
    have e3 : P - Q = (P - Q - T) + T := by ring
    rw [e3]; exact dvd_add hs hT
  rcases hpz.dvd_or_dvd hPQ with hP | hQ
  · exact hprim p hp hP (by simpa using dvd_sub hP hPmQ) hT
  · exact hprim p hp (by simpa using dvd_add hPmQ hQ) hQ hT

/-- **Cube valuations.** At every prime `p ≥ 5` both Fourier factors of a primitive point with
`T ≠ 0` have `p`-adic valuation divisible by 3. -/
theorem fourier_valuation {P Q T : ℤ} (h : P ^ 3 - Q ^ 3 - 9 * T ^ 3 = 3 * P * Q * T)
    (hprim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P → (p : ℤ) ∣ Q → (p : ℤ) ∣ T → False)
    (hT : T ≠ 0) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    3 ∣ padicValInt p (P - Q - T) ∧
      3 ∣ padicValInt p (P ^ 2 + Q ^ 2 + T ^ 2 + P * Q - Q * T + P * T) := by
  have : Fact p.Prime := ⟨hp⟩
  have hid := fourier_identity h
  have h8 : (2 * T) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero two_ne_zero hT)
  have hs0 : P - Q - T ≠ 0 := fun h0 => h8 (by rw [← hid, h0, zero_mul])
  have hN0 : P ^ 2 + Q ^ 2 + T ^ 2 + P * Q - Q * T + P * T ≠ 0 :=
    fun h0 => h8 (by rw [← hid, h0, mul_zero])
  have hv2 : padicValInt p 2 = 0 := padicValInt.eq_zero_of_not_dvd (by
    intro hd
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast hd)))
  have hcube : padicValInt p ((2 * T) ^ 3) = 3 * padicValInt p T := by
    rw [show (2 * T) ^ 3 = 2 * (2 * (2 * (T * (T * T)))) by ring]
    have hT2 : T * T ≠ 0 := mul_ne_zero hT hT
    rw [padicValInt.mul two_ne_zero (by positivity), padicValInt.mul two_ne_zero (by positivity),
      padicValInt.mul two_ne_zero (by positivity), padicValInt.mul hT (mul_ne_zero hT hT),
      padicValInt.mul hT hT, hv2]
    ring
  have hsum : padicValInt p (P - Q - T) +
      padicValInt p (P ^ 2 + Q ^ 2 + T ^ 2 + P * Q - Q * T + P * T) = 3 * padicValInt p T := by
    rw [← padicValInt.mul hs0 hN0, hid, hcube]
  by_cases hs : (p : ℤ) ∣ P - Q - T
  · have hN : ¬ (p : ℤ) ∣ P ^ 2 + Q ^ 2 + T ^ 2 + P * Q - Q * T + P * T := by
      intro hN
      rcases fourier_support h hprim hp hs hN with e | e
      · exact h2 e
      · exact h3 e
    rw [padicValInt.eq_zero_of_not_dvd hN] at hsum
    exact ⟨⟨padicValInt p T, by omega⟩, ⟨0, by rw [padicValInt.eq_zero_of_not_dvd hN]⟩⟩
  · rw [padicValInt.eq_zero_of_not_dvd hs] at hsum
    exact ⟨⟨0, by rw [padicValInt.eq_zero_of_not_dvd hs]⟩, ⟨padicValInt p T, by omega⟩⟩

/-- **Integral form of the outstanding hypothesis.** Every primitive integral point of the
reduced equation has `T = 0`. -/
def PrimitiveTrivial : Prop :=
  ∀ P Q T : ℤ, P ^ 3 - Q ^ 3 - 9 * T ^ 3 = 3 * P * Q * T →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ P → (p : ℤ) ∣ Q → (p : ℤ) ∣ T → False) → T = 0

/-- `PrimitiveTrivial` implies `OnlyBasePoint`: clear denominators, use `3 ∣ R`, and divide by
a common prime until the point is primitive. -/
theorem primitive_reduction (hP : PrimitiveTrivial) : OnlyBasePoint := by
  -- integral version for all (not necessarily primitive) points, by strong induction on |T|
  have hint : ∀ n : ℕ, ∀ P Q T : ℤ, T.natAbs = n → P ^ 3 - Q ^ 3 - 9 * T ^ 3 = 3 * P * Q * T →
      T = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro P Q T hn h
    by_contra hT
    by_cases hex : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ P ∧ (p : ℤ) ∣ Q ∧ (p : ℤ) ∣ T
    · obtain ⟨p, hp, ⟨P', rfl⟩, ⟨Q', rfl⟩, ⟨T', rfl⟩⟩ := hex
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have h' : P' ^ 3 - Q' ^ 3 - 9 * T' ^ 3 = 3 * P' * Q' * T' := by
        have : (p : ℤ) ^ 3 * (P' ^ 3 - Q' ^ 3 - 9 * T' ^ 3) = (p : ℤ) ^ 3 * (3 * P' * Q' * T') := by
          linear_combination h
        exact mul_left_cancel₀ (pow_ne_zero 3 hp0) this
      have hT' : T' ≠ 0 := fun h0 => hT (by rw [h0, mul_zero])
      have hlt : T'.natAbs < n := by
        rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
        have := hp.two_le
        have := Int.natAbs_pos.mpr hT'
        nlinarith
      exact hT' (ih _ hlt P' Q' T' rfl h')
    · exact hT (hP P Q T h fun p hp a b c => hex ⟨p, hp, a, b, c⟩)
  intro P Q R hD
  by_contra hR
  -- clear denominators
  set k : ℤ := ((P.den * Q.den * R.den : ℕ) : ℤ) with hk
  have hk0 : (k : ℚ) ≠ 0 := by
    rw [hk]; push_cast; exact mul_ne_zero (mul_ne_zero (by positivity) (by positivity))
      (by positivity)
  have intP : ((P * k : ℚ)) = ((P.num * (Q.den * R.den : ℕ) : ℤ) : ℚ) := by
    rw [hk]; push_cast
    rw [← Rat.mul_den_eq_num P]; ring
  have intQ : ((Q * k : ℚ)) = ((Q.num * (P.den * R.den : ℕ) : ℤ) : ℚ) := by
    rw [hk]; push_cast
    rw [← Rat.mul_den_eq_num Q]; ring
  have intR : ((R * k : ℚ)) = ((R.num * (P.den * Q.den : ℕ) : ℤ) : ℚ) := by
    rw [hk]; push_cast
    rw [← Rat.mul_den_eq_num R]; ring
  set P1 := P.num * (Q.den * R.den : ℕ) with hP1
  set Q1 := Q.num * (P.den * R.den : ℕ) with hQ1
  set R1 := R.num * (P.den * Q.den : ℕ) with hR1
  have hD1 : 3 * P1 ^ 3 - 3 * Q1 ^ 3 - R1 ^ 3 = 3 * P1 * Q1 * R1 := by
    have : 3 * (P * k) ^ 3 - 3 * (Q * k) ^ 3 - (R * k) ^ 3 = 3 * (P * k) * (Q * k) * (R * k) := by
      unfold OnD at hD; linear_combination (k : ℚ) ^ 3 * hD
    rw [intP, intQ, intR] at this
    exact_mod_cast this
  obtain ⟨T1, hT1⟩ := three_dvd_R hD1
  have hred := reduced_equation (hT1 ▸ hD1)
  have hT10 : T1 ≠ 0 := by
    rintro rfl
    apply hR
    have hR10 : R1 = 0 := by rw [hT1, mul_zero]
    have : R * k = 0 := by rw [intR]; exact_mod_cast hR10
    exact (mul_eq_zero.mp this).resolve_right hk0
  exact hT10 (hint _ P1 Q1 T1 rfl hred)

/-- The universal exclusion under the integral hypothesis. -/
theorem grid_ratio_three_of_primitive (hP : PrimitiveTrivial) {x : Grid ℚ}
    (hx : SortedRootGrid x) {i k j l : Fin 3} (hik : i < k) (hjl : j < l) :
    x k 0 ^ 3 - x i 0 ^ 3 ≠ 3 * (x 0 l ^ 3 - x 0 j ^ 3) ∧
      x 0 l ^ 3 - x 0 j ^ 3 ≠ 3 * (x k 0 ^ 3 - x i 0 ^ 3) :=
  grid_ratio_three (primitive_reduction hP) hx hik hjl


end OMA.SemiMagicCubes.RatioThreeExclusion

#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.positivePoint_three_one
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.minimal_model
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.minimal_model_disc
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.quotient_disc
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.four_cubes_cubic
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.cubic_to_quotient
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.grid_four_cubes
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.grid_ratio_three
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.grid_ratio_three'
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.general_rectangle_cubic
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.general_factor_cubes
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.three_dvd_R
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.fourier_identity
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.fourier_support
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.fourier_valuation
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.primitive_reduction
#print axioms OMA.SemiMagicCubes.RatioThreeExclusion.grid_ratio_three_of_primitive
