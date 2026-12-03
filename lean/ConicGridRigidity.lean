import Mathlib

/-!
# No conic through a positive distinct cube grid: the global step from plane sections

This file formalizes the global part of `conic_exclusion.md`, from the sections
*The norms form a Latin square* and *The matching contradicts positivity and distinctness*,
starting from the exact output of the section *Constraints from a rank-three quadruple*.

## Setting

`E` is a real vector space (in the application `E = V*`, the linear forms on the
three-dimensional space `V` whose projectivization spans the conic `C`). The nine root
coordinates of the semi-magic square are `x i j : E`; position `(i, j)` is the cell in row `i`
and column `j` of the square (not the additive-grid layout of `AdditiveGrid.lean`).

* `G` is a symmetric bilinear form on `E`; in the application it is the form on `V*` inverse to
  the quadratic form `q` defining `C`. The *norm* of a form `f` is `G f f`.
* `ev : E →ₗ[ℝ] ℝ` is evaluation at a fixed positive representative of the point `P ∈ C`.
* The intersection centred at `(i, j)` has row forms `a = x i (j+1)`, `b = x i (j+2)` and column
  forms `c = x (i+1) j`, `d = x (i+2) j`. The equality of row `i` and column `j` cube sums is
  `a³ + b³ = c³ + d³` after cancelling the centre.

## The remaining geometric premise

`PlaneSection G a b c d` is the conclusion of *Constraints from a rank-three quadruple* at one
intersection: the plane of `C` contains one of the real lines `a = c, b = d` / `a = d, b = c`
(after interchanging `c, d`) / `a = -b, c = -d` of `a³ + b³ = c³ + d³`, expressed by the plane
relation `a - c = λ (d - b)` (resp. `a + b = λ (c + d)`), and with `u, v, s` as in the note the
quadratic factor `3λu² - 3v² + (λ³ - 1)s²` of `4(a³ + b³ - c³ - d³)` (`cubic_factor_across`,
`cubic_factor_within`) is proportional to `q`. Dually, `G` is diagonal in `u, v, s` with
`3λ G(u,u) = κ`, `3 G(v,v) = -κ`, `(λ³ - 1) G(s,s) = κ` for some `κ ≠ 0`.

Deriving `PlaneSection` at all nine intersections from a smooth real conic through `P` uses the
earlier sections of the note (exclusion of ranks one and two, the plane-section factorization
and `q ∣` the section cubic). Those steps are **not** formalized here.

## Main result

`no_conic_of_planeSections`: there is no positive distinct semi-magic cube square of forms with
`PlaneSection` at every intersection. The proof follows the note:

* `matched_of_planeSection`: each intersection splits into two matched pairs of equal norm with
  distinct norms, and a matched edge across row and column is nonisotropic.
* `latin`: the norm labels form one of the two Latin squares `i + j` and `j - i`.
* `triangle_contra`: the matched triangles of two classes are positively homothetic, and the
  cube identities at `P` contradict positivity and distinctness (`cubic_rigid`).
-/

namespace OMA.SemiMagicCubes.ConicGridRigidity

/-! ### The factorization of the section cubic (documentation of the premise) -/

/-- Across row and column: on the plane `a - c = λ (d - b)`, with `u = a + c`, `v = b + d`,
`s = d - b`. -/
theorem cubic_factor_across {R : Type*} [CommRing R] {a b c d l : R} (h : a = c + l * (d - b)) :
    4 * (a ^ 3 + b ^ 3 - c ^ 3 - d ^ 3) =
      (d - b) * (3 * l * (a + c) ^ 2 - 3 * (b + d) ^ 2 + (l ^ 3 - 1) * (d - b) ^ 2) := by
  subst h; ring

/-- Within row and column: on the plane `a + b = λ (c + d)`, with `u = a - b`, `v = c - d`,
`s = c + d`. -/
theorem cubic_factor_within {R : Type*} [CommRing R] {a b c d l : R} (h : a = l * (c + d) - b) :
    4 * (a ^ 3 + b ^ 3 - c ^ 3 - d ^ 3) =
      (c + d) * (3 * l * (a - b) ^ 2 - 3 * (c - d) ^ 2 + (l ^ 3 - 1) * (c + d) ^ 2) := by
  subst h; ring

/-! ### Real lemmas -/

/-- The ratio of a matched edge pair is positive: if `a - c = λ (d - b)` and `a³ + b³ = c³ + d³`
at positive values with `a ≠ c`, then `λ > 0`. -/
theorem ratio_pos {A B C D l : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hAC : A ≠ C) (hrel : A - C = l * (D - B)) (hcube : A ^ 3 + B ^ 3 = C ^ 3 + D ^ 3) :
    0 < l := by
  have hDB : D - B ≠ 0 := by
    intro h
    rw [h, mul_zero] at hrel
    exact hAC (sub_eq_zero.mp hrel)
  have hS1 : 0 < A ^ 2 + A * C + C ^ 2 := by positivity
  have hS2 : 0 < D ^ 2 + D * B + B ^ 2 := by positivity
  have h : (D - B) * (l * (A ^ 2 + A * C + C ^ 2) - (D ^ 2 + D * B + B ^ 2)) = 0 := by
    linear_combination (-(A ^ 2 + A * C + C ^ 2)) * hrel + hcube
  have h' := (mul_eq_zero.mp h).resolve_left hDB
  nlinarith

/-- The two norms at an intersection are distinct (the note's `(λ-1)(λ+1)(λ²+4λ+1) ≠ 0`). -/
theorem norm_gap {l k U V S : ℝ} (hk : k ≠ 0) (hl : 0 < l) (hU : 3 * l * U = k)
    (hV : 3 * V = -k) (hS : (l ^ 3 - 1) * S = k) : U + l ^ 2 * S ≠ V + S := by
  intro heq
  have hl1 : l - 1 ≠ 0 := by
    intro h
    apply hk
    rw [← hS, show l = 1 by linarith]
    ring
  have key : k * ((l - 1) * ((l + 1) * (l ^ 2 + 4 * l + 1))) = 0 := by
    linear_combination (3 * l * (l ^ 3 - 1)) * heq - (l ^ 3 - 1) * hU + l * (l ^ 3 - 1) * hV -
      3 * l * (l ^ 2 - 1) * hS
  have : (l + 1) * (l ^ 2 + 4 * l + 1) ≠ 0 := by positivity
  exact mul_ne_zero hk (mul_ne_zero hl1 this) key

/-- Norm bookkeeping at one intersection: two matched pairs of equal norm, distinct norms, and a
nonisotropic `s`. -/
theorem pairs_of_norms {k l U V S A C B D : ℝ} (hk : k ≠ 0) (hl : 0 < l) (hU : 3 * l * U = k)
    (hV : 3 * V = -k) (hS : (l ^ 3 - 1) * S = k) (hA : 4 * A = U + l ^ 2 * S)
    (hC : 4 * C = U + l ^ 2 * S) (hB : 4 * B = V + S) (hD : 4 * D = V + S) :
    A = C ∧ B = D ∧ A ≠ B ∧ S ≠ 0 :=
  ⟨by linarith, by linarith, fun h => norm_gap hk hl hU hV hS (by linarith),
    fun h => hk (by rw [← hS, h, mul_zero])⟩

/-- Positive homothety of cube translates: if the three distinct positive `u_i` and positive
`m u_i + b` satisfy `(m u_i + b)³ - u_i³ = D` with `0 < m ≤ 1`, then `m = 1` and `b = 0`. -/
theorem cubic_rigid_le {m b D u₀ u₁ u₂ : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (h₀ : 0 < u₀) (h₁ : 0 < u₁) (h₂ : 0 < u₂) (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (e₀ : (m * u₀ + b) ^ 3 - u₀ ^ 3 = D) (e₁ : (m * u₁ + b) ^ 3 - u₁ ^ 3 = D)
    (e₂ : (m * u₂ + b) ^ 3 - u₂ ^ 3 = D) : m = 1 ∧ b = 0 := by
  have d01 : (m ^ 3 - 1) * (u₀ ^ 2 + u₀ * u₁ + u₁ ^ 2) + 3 * m ^ 2 * b * (u₀ + u₁) +
      3 * m * b ^ 2 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h01) (by linear_combination e₀ - e₁)
  have d02 : (m ^ 3 - 1) * (u₀ ^ 2 + u₀ * u₂ + u₂ ^ 2) + 3 * m ^ 2 * b * (u₀ + u₂) +
      3 * m * b ^ 2 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h02) (by linear_combination e₀ - e₂)
  have d012 : (m ^ 3 - 1) * (u₀ + u₁ + u₂) + 3 * m ^ 2 * b = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h12) (by linear_combination d01 - d02)
  -- Viète: the second elementary symmetric function of the roots is `3 m b² / (m³ - 1)`.
  have V : 3 * m * b ^ 2 = (m ^ 3 - 1) * (u₀ * u₁ + u₁ * u₂ + u₂ * u₀) := by
    linear_combination d01 - (u₀ + u₁) * d012
  have hE : 0 < u₀ * u₁ + u₁ * u₂ + u₂ * u₀ := by positivity
  have hc : m ^ 3 - 1 ≤ 0 := by
    have : m ^ 3 ≤ 1 := pow_le_one₀ hm.le hm1
    linarith
  have hneg : (m ^ 3 - 1) * (u₀ * u₁ + u₁ * u₂ + u₂ * u₀) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc hE.le
  have hpos : 0 ≤ 3 * m * b ^ 2 := by positivity
  have hb2 : 3 * m * b ^ 2 = 0 := by linarith
  have hb : b = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp hb2).resolve_left (by positivity))
  have hm3 : (m ^ 3 - 1) * (u₀ * u₁ + u₁ * u₂ + u₂ * u₀) = 0 := by linarith
  have hm3' := (mul_eq_zero.mp hm3).resolve_right hE.ne'
  have hfac : (m - 1) * (m ^ 2 + m + 1) = 0 := by linear_combination hm3'
  have := (mul_eq_zero.mp hfac).resolve_right (by positivity)
  exact ⟨by linarith, hb⟩

/-- The same conclusion for every `m > 0`, exchanging the two triples when `m > 1`. -/
theorem cubic_rigid {m b D u₀ u₁ u₂ : ℝ} (hm : 0 < m)
    (h₀ : 0 < u₀) (h₁ : 0 < u₁) (h₂ : 0 < u₂)
    (w₀ : 0 < m * u₀ + b) (w₁ : 0 < m * u₁ + b) (w₂ : 0 < m * u₂ + b)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (e₀ : (m * u₀ + b) ^ 3 - u₀ ^ 3 = D) (e₁ : (m * u₁ + b) ^ 3 - u₁ ^ 3 = D)
    (e₂ : (m * u₂ + b) ^ 3 - u₂ ^ 3 = D) : m = 1 ∧ b = 0 := by
  rcases le_or_gt m 1 with hle | hlt
  · exact cubic_rigid_le hm hle h₀ h₁ h₂ h01 h02 h12 e₀ e₁ e₂
  · exfalso
    have key : ∀ u, m⁻¹ * (m * u + b) + -(b / m) = u := fun u => by field_simp; ring
    have inj : ∀ {u v : ℝ}, u ≠ v → m * u + b ≠ m * v + b := fun huv h =>
      huv (mul_left_cancel₀ hm.ne' (add_right_cancel h))
    have := cubic_rigid_le (b := -(b / m)) (D := -D) (inv_pos.mpr hm)
      (inv_le_one_of_one_le₀ hlt.le) w₀ w₁ w₂ (inj h01) (inj h02) (inj h12)
      (by rw [key]; linear_combination -e₀) (by rw [key]; linear_combination -e₁)
      (by rw [key]; linear_combination -e₂)
    have h1 : m = 1 := inv_eq_one.mp this.1
    linarith

/-- Scalar form of the noncollinearity argument. With `d₁ = q₂ - q₀`, `d₂ = q₁ - q₀`, the
relation `μ d₁ + ν d₂ = 0` is paired with `q₀`, `d₁`, `d₂` and `ev`; `N1`, `N2` are the equal
norms of `q₀, q₁, q₂`, and `n₁ ≠ 0` says `d₁` is nonisotropic. -/
theorem collinear_scalar {μ ν n₁ n₂ g a₁ a₂ e₁ e₂ : ℝ}
    (E1 : μ * e₁ + ν * e₂ = 0) (E2 : μ * a₁ + ν * a₂ = 0) (E3 : μ * n₁ + ν * g = 0)
    (E4 : μ * g + ν * n₂ = 0) (N1 : 2 * a₁ + n₁ = 0) (N2 : 2 * a₂ + n₂ = 0) (hn : n₁ ≠ 0)
    (he₂ : e₂ ≠ 0) (he : e₁ ≠ e₂) : μ = 0 ∧ ν = 0 := by
  have hν : ν = 0 := by
    by_contra hν
    have hg : n₂ = g :=
      mul_left_cancel₀ hν (by linear_combination (-2) * E2 + μ * N1 + ν * N2 - E3)
    have h4 : (μ + ν) * g = 0 := by linear_combination E4 - ν * hg
    rcases mul_eq_zero.mp h4 with h | h
    · have hμ : μ * (e₁ - e₂) = 0 := by linear_combination E1 - e₂ * h
      have := (mul_eq_zero.mp hμ).resolve_right (sub_ne_zero.mpr he)
      exact hν (by linarith)
    · have hμ : μ * n₁ = 0 := by linear_combination E3 - ν * h
      have hμ0 := (mul_eq_zero.mp hμ).resolve_right hn
      have : ν * e₂ = 0 := by linear_combination E1 - e₁ * hμ0
      exact hν ((mul_eq_zero.mp this).resolve_right he₂)
  have : μ * n₁ = 0 := by linear_combination E3 - g * hν
  exact ⟨(mul_eq_zero.mp this).resolve_right hn, hν⟩

/-! ### Forms and the bilinear norm -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem quad2 (G : LinearMap.BilinForm ℝ E) (hG : ∀ x y, G x y = G y x) (x y : E) (r t : ℝ) :
    G (r • x + t • y) (r • x + t • y) = r ^ 2 * G x x + 2 * r * t * G x y + t ^ 2 * G y y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hG y x]
  ring

theorem norm_of_two_smul (G : LinearMap.BilinForm ℝ E) (hG : ∀ x y, G x y = G y x)
    {x u s : E} {r t : ℝ} (h : (2 : ℝ) • x = r • u + t • s) (hr : r ^ 2 = 1) (hus : G u s = 0) :
    4 * G x x = G u u + t ^ 2 * G s s := by
  have h2 : G ((2 : ℝ) • x) ((2 : ℝ) • x) = 4 * G x x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [← h2, h, quad2 G hG, hus, hr]
  ring

/-- Across row and column, pairing `a ↔ c`, `b ↔ d`: the plane relation and the diagonal form of
`G` in `u = a + c`, `v = b + d`, `s = d - b`. -/
def AcrossDiag (G : LinearMap.BilinForm ℝ E) (l k : ℝ) (a b c d : E) : Prop :=
  a - c = l • (d - b) ∧ 3 * l * G (a + c) (a + c) = k ∧ 3 * G (b + d) (b + d) = -k ∧
    (l ^ 3 - 1) * G (d - b) (d - b) = k ∧ G (a + c) (b + d) = 0 ∧ G (a + c) (d - b) = 0 ∧
    G (b + d) (d - b) = 0

/-- Within row and column, pairing `a ↔ b`, `c ↔ d`: the plane relation and the diagonal form of
`G` in `u = a - b`, `v = c - d`, `s = c + d`. -/
def WithinDiag (G : LinearMap.BilinForm ℝ E) (l k : ℝ) (a b c d : E) : Prop :=
  a + b = l • (c + d) ∧ 3 * l * G (a - b) (a - b) = k ∧ 3 * G (c - d) (c - d) = -k ∧
    (l ^ 3 - 1) * G (c + d) (c + d) = k ∧ G (a - b) (c - d) = 0 ∧ G (a - b) (c + d) = 0 ∧
    G (c - d) (c + d) = 0

/-- **The plane-section premise** at an intersection with row forms `a, b` and column forms
`c, d`: one of the three real residual lines, with `G` (the inverse of `q`) diagonal as above for
some `κ ≠ 0`. The second alternative is the first with `c, d` interchanged. -/
def PlaneSection (G : LinearMap.BilinForm ℝ E) (a b c d : E) : Prop :=
  (∃ l k : ℝ, k ≠ 0 ∧ AcrossDiag G l k a b c d) ∨ (∃ l k : ℝ, k ≠ 0 ∧ AcrossDiag G l k a b d c) ∨
    ∃ l k : ℝ, k ≠ 0 ∧ WithinDiag G l k a b c d

/-- The output of the per-intersection analysis: two matched pairs of equal norm with distinct
norms; a pairing across row and column comes with its parallel edges and a nonisotropic edge. -/
def Matched (G : LinearMap.BilinForm ℝ E) (a b c d : E) : Prop :=
  (G a a = G c c ∧ G b b = G d d ∧ G a a ≠ G b b ∧ (∃ l : ℝ, a - c = l • (d - b)) ∧
      G (d - b) (d - b) ≠ 0) ∨
    (G a a = G d d ∧ G b b = G c c ∧ G a a ≠ G b b ∧ (∃ l : ℝ, a - d = l • (c - b)) ∧
      G (c - b) (c - b) ≠ 0) ∨
    (G a a = G b b ∧ G c c = G d d ∧ G a a ≠ G c c)

/-- Section *The norms form a Latin square*, first paragraph: the plane-section premise at a
positive distinct intersection gives the matched pairs. -/
theorem matched_of_planeSection (G : LinearMap.BilinForm ℝ E) (hG : ∀ x y, G x y = G y x)
    (ev : E →ₗ[ℝ] ℝ) {a b c d : E} (ha : 0 < ev a) (hb : 0 < ev b) (hc : 0 < ev c)
    (hd : 0 < ev d) (hac : ev a ≠ ev c) (had : ev a ≠ ev d)
    (hcube : ev a ^ 3 + ev b ^ 3 = ev c ^ 3 + ev d ^ 3) (h : PlaneSection G a b c d) :
    Matched G a b c d := by
  unfold PlaneSection AcrossDiag WithinDiag at h
  rcases h with ⟨l, k, hk, hrel, hU, hV, hS, -, hUS, hVS⟩ |
    ⟨l, k, hk, hrel, hU, hV, hS, -, hUS, hVS⟩ | ⟨l, k, hk, hrel, hU, hV, hS, -, hUS, hVS⟩
  · have hev : ev a - ev c = l * (ev d - ev b) := by
      have := congrArg ev hrel
      simp only [map_sub, map_smul, smul_eq_mul] at this
      exact this
    have hl : 0 < l := ratio_pos ha hb hc hd hac hev hcube
    have Na := norm_of_two_smul G hG (x := a) (u := a + c) (s := d - b) (r := 1) (t := l)
      (by rw [← hrel]; module) (by norm_num) hUS
    have Nc := norm_of_two_smul G hG (x := c) (u := a + c) (s := d - b) (r := 1) (t := -l)
      (by rw [neg_smul, ← hrel]; module) (by norm_num) hUS
    have Nb := norm_of_two_smul G hG (x := b) (u := b + d) (s := d - b) (r := 1) (t := -1)
      (by module) (by norm_num) hVS
    have Nd := norm_of_two_smul G hG (x := d) (u := b + d) (s := d - b) (r := 1) (t := 1)
      (by module) (by norm_num) hVS
    obtain ⟨e1, e2, e3, e4⟩ := pairs_of_norms hk hl hU hV hS Na (by rw [Nc]; ring)
      (by rw [Nb]; ring) (by rw [Nd]; ring)
    exact Or.inl ⟨e1, e2, e3, ⟨l, hrel⟩, e4⟩
  · have hev : ev a - ev d = l * (ev c - ev b) := by
      have := congrArg ev hrel
      simp only [map_sub, map_smul, smul_eq_mul] at this
      exact this
    have hl : 0 < l := ratio_pos ha hb hd hc had hev (by linear_combination hcube)
    have Na := norm_of_two_smul G hG (x := a) (u := a + d) (s := c - b) (r := 1) (t := l)
      (by rw [← hrel]; module) (by norm_num) hUS
    have Nd := norm_of_two_smul G hG (x := d) (u := a + d) (s := c - b) (r := 1) (t := -l)
      (by rw [neg_smul, ← hrel]; module) (by norm_num) hUS
    have Nb := norm_of_two_smul G hG (x := b) (u := b + c) (s := c - b) (r := 1) (t := -1)
      (by module) (by norm_num) hVS
    have Nc := norm_of_two_smul G hG (x := c) (u := b + c) (s := c - b) (r := 1) (t := 1)
      (by module) (by norm_num) hVS
    obtain ⟨e1, e2, e3, e4⟩ := pairs_of_norms hk hl hU hV hS Na (by rw [Nd]; ring)
      (by rw [Nb]; ring) (by rw [Nc]; ring)
    exact Or.inr (Or.inl ⟨e1, e2, e3, ⟨l, hrel⟩, e4⟩)
  · have hev : ev a + ev b = l * (ev c + ev d) := by
      have := congrArg ev hrel
      simp only [map_add, map_smul, smul_eq_mul] at this
      exact this
    have hl : 0 < l := by nlinarith
    have Na := norm_of_two_smul G hG (x := a) (u := a - b) (s := c + d) (r := 1) (t := l)
      (by rw [← hrel]; module) (by norm_num) hUS
    have Nb := norm_of_two_smul G hG (x := b) (u := a - b) (s := c + d) (r := -1) (t := l)
      (by rw [← hrel]; module) (by norm_num) hUS
    have Nc := norm_of_two_smul G hG (x := c) (u := c - d) (s := c + d) (r := 1) (t := 1)
      (by module) (by norm_num) hVS
    have Nd := norm_of_two_smul G hG (x := d) (u := c - d) (s := c + d) (r := -1) (t := 1)
      (by module) (by norm_num) hVS
    obtain ⟨e1, e2, e3, -⟩ := pairs_of_norms hk hl hU hV hS Na Nb
      (by rw [Nc]; ring) (by rw [Nd]; ring)
    exact Or.inr (Or.inr ⟨e1, e2, e3⟩)

/-! ### The Latin square -/

/-- The four non-central labels of an intersection form two equal pairs with distinct labels. -/
def Pairing {α : Type*} (a b c d : α) : Prop :=
  (a = c ∧ b = d ∧ a ≠ b) ∨ (a = d ∧ b = c ∧ a ≠ b) ∨ (a = b ∧ c = d ∧ a ≠ c)

theorem pairing_of_matched {G : LinearMap.BilinForm ℝ E} {a b c d : E} (h : Matched G a b c d) :
    Pairing (G a a) (G b b) (G c c) (G d d) := by
  rcases h with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)

/-- Section *The norms form a Latin square*: labels with the pairing property at all nine
intersections form the Latin square `i + j` or `j - i` built on the first row. In particular two
cells of a row never share a label, so every pairing is across row and column. -/
theorem latin {α : Type*} {l00 l01 l02 l10 l11 l12 l20 l21 l22 : α}
    (h00 : Pairing l01 l02 l10 l20) (h01 : Pairing l02 l00 l11 l21)
    (h02 : Pairing l00 l01 l12 l22) (h10 : Pairing l11 l12 l20 l00)
    (h11 : Pairing l12 l10 l21 l01) (h12 : Pairing l10 l11 l22 l02)
    (h20 : Pairing l21 l22 l00 l10) (h21 : Pairing l22 l20 l01 l11)
    (h22 : Pairing l20 l21 l02 l12) :
    l01 ≠ l02 ∧
      ((l10 = l01 ∧ l11 = l02 ∧ l12 = l00 ∧ l20 = l02 ∧ l21 = l00 ∧ l22 = l01) ∨
        (l10 = l02 ∧ l11 = l00 ∧ l12 = l01 ∧ l20 = l01 ∧ l21 = l02 ∧ l22 = l00)) := by
  unfold Pairing at *
  grind (splits := 200)

/-! ### Matched triangles -/

/-- Section *The matching contradicts positivity and distinctness*, for two classes
`p₀, p₁, p₂` and `q₀, q₁, q₂` (indexed by rows) matched at the three intersections of the third
class: `pᵢ - pᵢ₊₁ ∥ qᵢ₋₁ - qᵢ` with the cube identity `pᵢ³ + qᵢ³ = pᵢ₊₁³ + qᵢ₋₁³` at `P`. -/
theorem triangle_contra (G : LinearMap.BilinForm ℝ E) (hG : ∀ x y, G x y = G y x)
    (ev : E →ₗ[ℝ] ℝ) {p₀ p₁ p₂ q₀ q₁ q₂ : E} {l₀ l₁ l₂ : ℝ}
    (r₀ : p₀ - p₁ = l₀ • (q₂ - q₀)) (r₁ : p₁ - p₂ = l₁ • (q₀ - q₁))
    (r₂ : p₂ - p₀ = l₂ • (q₁ - q₂))
    (c₀ : ev p₀ ^ 3 + ev q₀ ^ 3 = ev p₁ ^ 3 + ev q₂ ^ 3)
    (c₁ : ev p₁ ^ 3 + ev q₁ ^ 3 = ev p₂ ^ 3 + ev q₀ ^ 3)
    (hp₀ : 0 < ev p₀) (hp₁ : 0 < ev p₁) (hp₂ : 0 < ev p₂)
    (hq₀ : 0 < ev q₀) (hq₁ : 0 < ev q₁) (hq₂ : 0 < ev q₂)
    (hp01 : ev p₀ ≠ ev p₁) (hq01 : ev q₀ ≠ ev q₁) (hq02 : ev q₀ ≠ ev q₂)
    (hq12 : ev q₁ ≠ ev q₂) (hpq : ev p₀ ≠ ev q₂)
    (n₁ : G q₁ q₁ = G q₀ q₀) (n₂ : G q₂ q₂ = G q₀ q₀) (iso : G (q₂ - q₀) (q₂ - q₀) ≠ 0) :
    False := by
  have s₀ : ev p₀ - ev p₁ = l₀ * (ev q₂ - ev q₀) := by
    have := congrArg ev r₀
    simp only [map_sub, map_smul, smul_eq_mul] at this
    exact this
  have s₁ : ev p₁ - ev p₂ = l₁ * (ev q₀ - ev q₁) := by
    have := congrArg ev r₁
    simp only [map_sub, map_smul, smul_eq_mul] at this
    exact this
  have hl₀ : 0 < l₀ := ratio_pos hp₀ hq₀ hp₁ hq₂ hp01 s₀ c₀
  -- The edges of each triangle sum to zero.
  have V : (l₀ - l₂) • (q₂ - q₀) + (l₂ - l₁) • (q₁ - q₀) = 0 := by
    have h : l₀ • (q₂ - q₀) + l₁ • (q₀ - q₁) + l₂ • (q₁ - q₂) = 0 := by
      rw [← r₀, ← r₁, ← r₂]
      abel
    rw [show (l₀ - l₂) • (q₂ - q₀) + (l₂ - l₁) • (q₁ - q₀) =
      l₀ • (q₂ - q₀) + l₁ • (q₀ - q₁) + l₂ • (q₁ - q₂) by module]
    exact h
  have E1 := congrArg ev V
  have E2 := congrArg (G q₀) V
  have E3 := congrArg (G (q₂ - q₀)) V
  have E4 := congrArg (G (q₁ - q₀)) V
  simp only [map_add, map_smul, smul_eq_mul, map_zero] at E1 E2 E3 E4
  rw [hG (q₁ - q₀) (q₂ - q₀)] at E4
  -- The `q` triangle has equal norms, so the norm along its sides is determined by `q₀`.
  have N1 : 2 * G q₀ (q₂ - q₀) + G (q₂ - q₀) (q₂ - q₀) = 0 := by
    have := quad2 G hG q₀ (q₂ - q₀) 1 1
    rw [show (1 : ℝ) • q₀ + (1 : ℝ) • (q₂ - q₀) = q₂ by module, n₂] at this
    linear_combination -this
  have N2 : 2 * G q₀ (q₁ - q₀) + G (q₁ - q₀) (q₁ - q₀) = 0 := by
    have := quad2 G hG q₀ (q₁ - q₀) 1 1
    rw [show (1 : ℝ) • q₀ + (1 : ℝ) • (q₁ - q₀) = q₁ by module, n₁] at this
    linear_combination -this
  have he₂ : ev (q₁ - q₀) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr hq01.symm
  have he : ev (q₂ - q₀) ≠ ev (q₁ - q₀) := by
    rw [map_sub, map_sub]
    intro h
    exact hq12 (by linarith)
  -- Noncollinearity forces one homothety ratio `m = l₀`.
  obtain ⟨hμ, hν⟩ := collinear_scalar E1 E2 E3 E4 N1 N2 iso he₂ he
  have hl₁ : l₁ = l₀ := by linarith
  rw [hl₁] at s₁
  have w₀ : 0 < l₀ * ev q₂ + (ev p₀ - l₀ * ev q₂) := by linarith
  have w₁ : 0 < l₀ * ev q₀ + (ev p₀ - l₀ * ev q₂) := by linarith
  have w₂ : 0 < l₀ * ev q₁ + (ev p₀ - l₀ * ev q₂) := by linarith
  have e₀ : (l₀ * ev q₂ + (ev p₀ - l₀ * ev q₂)) ^ 3 - ev q₂ ^ 3 = ev p₀ ^ 3 - ev q₂ ^ 3 := by
    ring
  have e₁ : (l₀ * ev q₀ + (ev p₀ - l₀ * ev q₂)) ^ 3 - ev q₀ ^ 3 = ev p₀ ^ 3 - ev q₂ ^ 3 := by
    rw [show l₀ * ev q₀ + (ev p₀ - l₀ * ev q₂) = ev p₁ by linear_combination s₀]
    linear_combination -c₀
  have e₂ : (l₀ * ev q₁ + (ev p₀ - l₀ * ev q₂)) ^ 3 - ev q₁ ^ 3 = ev p₀ ^ 3 - ev q₂ ^ 3 := by
    rw [show l₀ * ev q₁ + (ev p₀ - l₀ * ev q₂) = ev p₂ by linear_combination s₀ + s₁]
    linear_combination -c₀ - c₁
  obtain ⟨hm, hb⟩ := cubic_rigid hl₀ hq₂ hq₀ hq₁ w₀ w₁ w₂ hq02.symm hq12.symm hq01 e₀ e₁ e₂
  rw [hm] at hb
  exact hpq (by linarith)

/-! ### Main theorem -/

/-- **No conic through a positive distinct cube square, from its plane sections.** Let the nine
root forms `x i j` (square layout) be positive and pairwise distinct at `P`, with equal row and
column cube sums at `P`. Then the plane-section premise cannot hold at all nine intersections. -/
theorem no_conic_of_planeSections (G : LinearMap.BilinForm ℝ E) (hG : ∀ x y, G x y = G y x)
    (ev : E →ₗ[ℝ] ℝ) (x : Fin 3 → Fin 3 → E) (hpos : ∀ i j, 0 < ev (x i j))
    (hinj : Function.Injective2 fun i j => ev (x i j))
    (hmagic : ∀ i j, ∑ k, ev (x i k) ^ 3 = ∑ k, ev (x k j) ^ 3)
    (hsec : ∀ i j, PlaneSection G (x i (j + 1)) (x i (j + 2)) (x (i + 1) j) (x (i + 2) j)) :
    False := by
  have hne : ∀ i j k l : Fin 3, (i, j) ≠ (k, l) → ev (x i j) ≠ ev (x k l) :=
    fun i j k l h e => h (Prod.ext_iff.mpr (@hinj i k j l e))
  have hcross : ∀ i j, ev (x i (j + 1)) ^ 3 + ev (x i (j + 2)) ^ 3 =
      ev (x (i + 1) j) ^ 3 + ev (x (i + 2) j) ^ 3 := by
    intro i j
    have h := hmagic i j
    simp only [Fin.sum_univ_three] at h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith
  have d1 : ∀ i j : Fin 3, (i, j + 1) ≠ (i + 1, j) := by decide
  have d2 : ∀ i j : Fin 3, (i, j + 1) ≠ (i + 2, j) := by decide
  have hm : ∀ i j, Matched G (x i (j + 1)) (x i (j + 2)) (x (i + 1) j) (x (i + 2) j) :=
    fun i j => matched_of_planeSection G hG ev (hpos _ _) (hpos _ _) (hpos _ _) (hpos _ _)
      (hne _ _ _ _ (d1 i j)) (hne _ _ _ _ (d2 i j)) (hcross i j) (hsec i j)
  have m00 : Matched G (x 0 1) (x 0 2) (x 1 0) (x 2 0) := hm 0 0
  have m01 : Matched G (x 0 2) (x 0 0) (x 1 1) (x 2 1) := hm 0 1
  have m02 : Matched G (x 0 0) (x 0 1) (x 1 2) (x 2 2) := hm 0 2
  have m10 : Matched G (x 1 1) (x 1 2) (x 2 0) (x 0 0) := hm 1 0
  have m11 : Matched G (x 1 2) (x 1 0) (x 2 1) (x 0 1) := hm 1 1
  have m12 : Matched G (x 1 0) (x 1 1) (x 2 2) (x 0 2) := hm 1 2
  have m20 : Matched G (x 2 1) (x 2 2) (x 0 0) (x 1 0) := hm 2 0
  have m21 : Matched G (x 2 2) (x 2 0) (x 0 1) (x 1 1) := hm 2 1
  have m22 : Matched G (x 2 0) (x 2 1) (x 0 2) (x 1 2) := hm 2 2
  obtain ⟨h12, hcase⟩ := latin (pairing_of_matched m00) (pairing_of_matched m01)
    (pairing_of_matched m02) (pairing_of_matched m10) (pairing_of_matched m11)
    (pairing_of_matched m12) (pairing_of_matched m20) (pairing_of_matched m21)
    (pairing_of_matched m22)
  rcases hcase with ⟨e10, e11, -, e20, -, e22⟩ | ⟨e10, -, e12, e20, e21, -⟩
  · -- Latin square `i + j`: classes `p = (x01, x10, x22)`, `q = (x02, x11, x20)`, centres of
    -- the class of `x00` at `(0,0), (1,2), (2,1)`.
    obtain ⟨l₀, r₀, iso⟩ : ∃ l, x 0 1 - x 1 0 = l • (x 2 0 - x 0 2) ∧
        G (x 2 0 - x 0 2) (x 2 0 - x 0 2) ≠ 0 := by
      rcases m00 with ⟨-, -, -, ⟨l, r⟩, iso⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨l, r, iso⟩
      · exact absurd (h.trans e20) h12
      · exact absurd h h12
    obtain ⟨l₁, r₁⟩ : ∃ l, x 1 0 - x 2 2 = l • (x 0 2 - x 1 1) := by
      rcases m12 with ⟨-, -, -, hr, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hr
      · exact absurd (e10.symm.trans h) h12
      · exact absurd (e10.symm.trans (h.trans e11)) h12
    obtain ⟨l₂, r₂⟩ : ∃ l, x 2 2 - x 0 1 = l • (x 1 1 - x 2 0) := by
      rcases m21 with ⟨-, -, -, hr, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hr
      · exact absurd (e22.symm.trans (h.trans e11)) h12
      · exact absurd (e22.symm.trans (h.trans e20)) h12
    exact triangle_contra G hG ev r₀ r₁ r₂ (hcross 0 0) (hcross 1 2)
      (hpos 0 1) (hpos 1 0) (hpos 2 2) (hpos 0 2) (hpos 1 1) (hpos 2 0)
      (hne 0 1 1 0 (by decide)) (hne 0 2 1 1 (by decide)) (hne 0 2 2 0 (by decide))
      (hne 1 1 2 0 (by decide)) (hne 0 1 2 0 (by decide)) e11 e20 iso
  · -- Latin square `j - i`: classes `p = (x01, x20, x12)`, `q = (x02, x21, x10)`, centres of
    -- the class of `x00` on the diagonal.
    obtain ⟨l₀, r₀, iso⟩ : ∃ l, x 0 1 - x 2 0 = l • (x 1 0 - x 0 2) ∧
        G (x 1 0 - x 0 2) (x 1 0 - x 0 2) ≠ 0 := by
      rcases m00 with ⟨h, -⟩ | ⟨-, -, -, ⟨l, r⟩, iso⟩ | ⟨h, -⟩
      · exact absurd (h.trans e10) h12
      · exact ⟨l, r, iso⟩
      · exact absurd h h12
    obtain ⟨l₁, r₁⟩ : ∃ l, x 2 0 - x 1 2 = l • (x 0 2 - x 2 1) := by
      rcases m22 with ⟨h, -⟩ | ⟨-, -, -, hr, -⟩ | ⟨h, -⟩
      · exact absurd (e20.symm.trans h) h12
      · exact hr
      · exact absurd (e20.symm.trans (h.trans e21)) h12
    obtain ⟨l₂, r₂⟩ : ∃ l, x 1 2 - x 0 1 = l • (x 2 1 - x 1 0) := by
      rcases m11 with ⟨h, -⟩ | ⟨-, -, -, hr, -⟩ | ⟨h, -⟩
      · exact absurd (e12.symm.trans (h.trans e21)) h12
      · exact hr
      · exact absurd (e12.symm.trans (h.trans e10)) h12
    have h00 : ev (x 0 1) ^ 3 + ev (x 0 2) ^ 3 = ev (x 1 0) ^ 3 + ev (x 2 0) ^ 3 := hcross 0 0
    have h22 : ev (x 2 0) ^ 3 + ev (x 2 1) ^ 3 = ev (x 0 2) ^ 3 + ev (x 1 2) ^ 3 := hcross 2 2
    have c₀ : ev (x 0 1) ^ 3 + ev (x 0 2) ^ 3 = ev (x 2 0) ^ 3 + ev (x 1 0) ^ 3 := by
      linear_combination h00
    have c₁ : ev (x 2 0) ^ 3 + ev (x 2 1) ^ 3 = ev (x 1 2) ^ 3 + ev (x 0 2) ^ 3 := by
      linear_combination h22
    exact triangle_contra G hG ev r₀ r₁ r₂ c₀ c₁
      (hpos 0 1) (hpos 2 0) (hpos 1 2) (hpos 0 2) (hpos 2 1) (hpos 1 0)
      (hne 0 1 2 0 (by decide)) (hne 0 2 2 1 (by decide)) (hne 0 2 1 0 (by decide))
      (hne 2 1 1 0 (by decide)) (hne 0 1 1 0 (by decide)) e21 e10 iso

end OMA.SemiMagicCubes.ConicGridRigidity

#print axioms OMA.SemiMagicCubes.ConicGridRigidity.cubic_factor_across
#print axioms OMA.SemiMagicCubes.ConicGridRigidity.cubic_factor_within
#print axioms OMA.SemiMagicCubes.ConicGridRigidity.ratio_pos
#print axioms OMA.SemiMagicCubes.ConicGridRigidity.norm_gap
#print axioms OMA.SemiMagicCubes.ConicGridRigidity.cubic_rigid
#print axioms OMA.SemiMagicCubes.ConicGridRigidity.collinear_scalar
#print axioms OMA.SemiMagicCubes.ConicGridRigidity.matched_of_planeSection
#print axioms OMA.SemiMagicCubes.ConicGridRigidity.latin
#print axioms OMA.SemiMagicCubes.ConicGridRigidity.triangle_contra
#print axioms OMA.SemiMagicCubes.ConicGridRigidity.no_conic_of_planeSections
