import ConicSectionLines
import ConicGridRigidity

/-!
# Plane sections of a smooth real conic in the cube variety

Model of the conic. A smooth real conic with a real point is the image of `P¹` under
`(s : t) ↦ (s², st, t²)` in the plane it spans. On that plane `V = ℝ³` (Veronese coordinates
`X = (X₀, X₁, X₂)`), the conic is `q(X) = X₀X₂ - X₁² = 0`, every root coordinate is a linear form
`lf f X = f₀X₀ + f₁X₁ + f₂X₂`, and its restriction to the conic is the binary quadratic
`bq f s t = f₀ s² + f₁ st + f₂ t²`. The inverse form of `q` on `V*` is
`Gver f g = 2 f₀ g₂ + 2 f₂ g₀ - f₁ g₁`.

For one intersection with row forms `a, b` and column forms `c, d`, `OnConic a b c d` says that
every point of the conic satisfies `a³ + b³ = c³ + d³`. This file derives, with complete proofs:

* `plane_ideal` (the plane ideal input): the section cubic `a³ + b³ - c³ - d³` on `V` equals
  `q · ℓ` for the explicit linear form `ℓ = resid a b c d`.
* `exists_cubeF_ne_of_rank3`: at rank three the section cubic is nonzero (the surface contains
  no plane), so `ℓ ≠ 0`.
* `residual_lines`: the residual line `ℓ = 0` is one of the three real lines, by the
  classification `line_classification`.
* `planeSection_of_rank3`: at rank three, `PlaneSection Gver a b c d` holds, with `q`
  proportional to the quadratic factor (`quad_zero`) and `Gver` diagonal in `u, v, s`
  (`dual_diag`); all four triple determinants are nonzero.
* `not_rank2`: rank two is impossible at a point with `a, b > 0`, `a ≠ c`, `a ≠ d`
  (the section cubic vanishes identically by `ell_zero`, and the line classification applies).
* `intersection_cases`: at a positive distinct point, an intersection either satisfies
  `PlaneSection` with all triple determinants nonzero, or has rank one.
-/

namespace OMA.SemiMagicCubes.ConicSection

open OMA.SemiMagicCubes.ConicGridRigidity (PlaneSection AcrossDiag WithinDiag cubic_factor_across
  cubic_factor_within)

abbrev V3 := Fin 3 → ℝ

theorem vec0 (p q r : ℝ) : (![p, q, r] : V3) 0 = p := rfl
theorem vec1 (p q r : ℝ) : (![p, q, r] : V3) 1 = q := rfl
theorem vec2 (p q r : ℝ) : (![p, q, r] : V3) 2 = r := rfl

theorem v3_ext {w v : V3} (h0 : w 0 = v 0) (h1 : w 1 = v 1) (h2 : w 2 = v 2) : w = v := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The linear form with coefficients `f` evaluated at `X`. -/
def lf (f X : V3) : ℝ := f 0 * X 0 + f 1 * X 1 + f 2 * X 2

/-- Its restriction to the conic: a binary quadratic. -/
def bq (f : V3) (s t : ℝ) : ℝ := f 0 * s ^ 2 + f 1 * (s * t) + f 2 * t ^ 2

/-- The Veronese point of `(s : t)`. -/
def ver (s t : ℝ) : V3 := ![s ^ 2, s * t, t ^ 2]

/-- The conic `X₀X₂ - X₁²`. -/
def cq (X : V3) : ℝ := X 0 * X 2 - X 1 ^ 2

def det3 (x y z : V3) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)

def cross (x y : V3) : V3 := ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- The section cubic `a³ + b³ - c³ - d³` on `V`. -/
def cubeF (a b c d X : V3) : ℝ := lf a X ^ 3 + lf b X ^ 3 - lf c X ^ 3 - lf d X ^ 3

/-- The conic lies in `a³ + b³ = c³ + d³`. -/
def OnConic (a b c d : V3) : Prop :=
  ∀ s t : ℝ, bq a s t ^ 3 + bq b s t ^ 3 = bq c s t ^ 3 + bq d s t ^ 3

/-- The residual linear form: `cubeF = q · resid` (`plane_ideal`). -/
def resid (a b c d : V3) : V3 :=
  ![-3 * (a 0 * a 1 ^ 2 + b 0 * b 1 ^ 2 - c 0 * c 1 ^ 2 - d 0 * d 1 ^ 2),
    -(a 1 ^ 3 + b 1 ^ 3 - c 1 ^ 3 - d 1 ^ 3),
    -3 * (a 1 ^ 2 * a 2 + b 1 ^ 2 * b 2 - c 1 ^ 2 * c 2 - d 1 ^ 2 * d 2)]

/-- The inverse of `q` as a bilinear form on `V*`. -/
def Gver : LinearMap.BilinForm ℝ V3 :=
  LinearMap.mk₂ ℝ (fun f g => 2 * f 0 * g 2 + 2 * f 2 * g 0 - f 1 * g 1)
    (fun f f' g => by simp only [Pi.add_apply]; ring)
    (fun r f g => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun f g g' => by simp only [Pi.add_apply]; ring)
    (fun r f g => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem Gver_apply (f g : V3) : Gver f g = 2 * f 0 * g 2 + 2 * f 2 * g 0 - f 1 * g 1 := rfl

theorem Gver_symm (f g : V3) : Gver f g = Gver g f := by simp only [Gver_apply]; ring

/-! ### Elementary identities -/

theorem lf_ver (f : V3) (s t : ℝ) : lf f (ver s t) = bq f s t := by
  simp only [lf, ver, bq, vec0, vec1, vec2]

theorem lf_add (f X Y : V3) : lf f (X + Y) = lf f X + lf f Y := by
  simp only [lf, Pi.add_apply]; ring

theorem lf_sub (f X Y : V3) : lf f (X - Y) = lf f X - lf f Y := by
  simp only [lf, Pi.sub_apply]; ring

theorem lf_smul (f X : V3) (t : ℝ) : lf f (t • X) = t * lf f X := by
  simp only [lf, Pi.smul_apply, smul_eq_mul]; ring

theorem lf_add_left (f g X : V3) : lf (f + g) X = lf f X + lf g X := by
  simp only [lf, Pi.add_apply]; ring

theorem lf_sub_left (f g X : V3) : lf (f - g) X = lf f X - lf g X := by
  simp only [lf, Pi.sub_apply]; ring

theorem lf_cross (f x y : V3) : lf f (cross x y) = det3 f x y := by
  simp only [lf, cross, det3, vec0, vec1, vec2]; ring

theorem lf_zero_left (X : V3) : lf 0 X = 0 := by simp [lf]

theorem det3_cycle (x y z : V3) : det3 x y z = det3 y z x := by simp only [det3]; ring
theorem det3_swap12 (x y z : V3) : det3 x y z = -det3 y x z := by simp only [det3]; ring
theorem det3_swap23 (x y z : V3) : det3 x y z = -det3 x z y := by simp only [det3]; ring
theorem det3_self12 (x y : V3) : det3 x x y = 0 := by simp only [det3]; ring
theorem det3_self13 (x y : V3) : det3 x y x = 0 := by simp only [det3]; ring
theorem det3_self23 (x y : V3) : det3 x y y = 0 := by simp only [det3]; ring

theorem det3_sub_left (x y z w : V3) : det3 (x - y) z w = det3 x z w - det3 y z w := by
  simp only [det3, Pi.sub_apply]; ring

theorem det3_add_left (x y z w : V3) : det3 (x + y) z w = det3 x z w + det3 y z w := by
  simp only [det3, Pi.add_apply]; ring

/-- Binet–Cauchy for the forms restricted to `ker ℓ` with basis `ℓ × m₁, ℓ × m₂`. -/
theorem binet (f g ℓ m₁ m₂ : V3) :
    det3 f ℓ m₁ * det3 g ℓ m₂ - det3 f ℓ m₂ * det3 g ℓ m₁ = det3 ℓ m₁ m₂ * det3 f g ℓ := by
  simp only [det3]; ring

theorem lagrange (x y : V3) : lf x x * lf y y - lf x y * lf y x = lf (cross x y) (cross x y) := by
  simp only [lf, cross, vec0, vec1, vec2]; ring

theorem det3_cross_self (x y : V3) : det3 x y (cross x y) = lf (cross x y) (cross x y) := by
  simp only [det3, lf, cross, vec0, vec1, vec2]; ring

/-- Cramer's rule, paired with a linear form `w`. -/
theorem lf_cramer (w x y z P : V3) :
    det3 x y z * lf w P = det3 P y z * lf w x + det3 x P z * lf w y + det3 x y P * lf w z := by
  simp only [det3, lf]; ring

theorem lf_self_pos {v : V3} (h : v ≠ 0) : 0 < lf v v := by
  by_contra hc
  have hc' := not_lt.mp hc
  apply h
  simp only [lf] at hc'
  have n0 := mul_self_nonneg (v 0)
  have n1 := mul_self_nonneg (v 1)
  have n2 := mul_self_nonneg (v 2)
  have h0 : v 0 * v 0 = 0 := by linarith
  have h1 : v 1 * v 1 = 0 := by linarith
  have h2 : v 2 * v 2 = 0 := by linarith
  exact v3_ext (mul_self_eq_zero.mp h0) (mul_self_eq_zero.mp h1) (mul_self_eq_zero.mp h2)

theorem lagrange_ne {x y : V3} (h : cross x y ≠ 0) : lf x x * lf y y - lf x y * lf y x ≠ 0 := by
  rw [lagrange]; exact (lf_self_pos h).ne'

theorem det3_eq_zero_of_cross {x y : V3} (h : cross x y = 0) (z : V3) : det3 x y z = 0 := by
  rw [← det3_cycle z x y, ← lf_cross, h]
  simp [lf]

/-! ### The plane ideal input -/

/-- **Plane ideal input.** If the conic lies in `a³ + b³ = c³ + d³`, the section cubic on `V` is
`q · ℓ` with `ℓ = resid a b c d` (normal form modulo `X₀X₂ - X₁²`; the seven remaining monomials
restrict to distinct monomials of degree six on the conic). -/
theorem plane_ideal {a b c d : V3} (h : OnConic a b c d) (X : V3) :
    cubeF a b c d X = cq X * lf (resid a b c d) X := by
  have e0 := h 0 1
  have e1 := h 1 1
  have e2 := h (-1) 1
  have e3 := h 2 1
  have e4 := h (-2) 1
  have e5 := h 3 1
  have e6 := h (-3) 1
  simp only [bq] at e0 e1 e2 e3 e4 e5 e6
  simp only [cubeF, lf, cq, resid, vec0, vec1, vec2]
  linear_combination
    ((1) * X 2 ^ 3 + (-49/36) * X 0 * X 2 ^ 2 + (7/18) * X 0 ^ 2 * X 2 + (-1/36) * X 0 ^ 3) * e0 +
    ((3/4) * X 1 * X 2 ^ 2 + (3/4) * X 0 * X 2 ^ 2 + (-13/48) * X 0 * X 1 * X 2 +
      (-13/48) * X 0 ^ 2 * X 2 + (1/48) * X 0 ^ 2 * X 1 + (1/48) * X 0 ^ 3) * e1 +
    ((-3/4) * X 1 * X 2 ^ 2 + (3/4) * X 0 * X 2 ^ 2 + (13/48) * X 0 * X 1 * X 2 +
      (-13/48) * X 0 ^ 2 * X 2 + (-1/48) * X 0 ^ 2 * X 1 + (1/48) * X 0 ^ 3) * e2 +
    ((-3/20) * X 1 * X 2 ^ 2 + (-3/40) * X 0 * X 2 ^ 2 + (1/6) * X 0 * X 1 * X 2 +
      (1/12) * X 0 ^ 2 * X 2 + (-1/60) * X 0 ^ 2 * X 1 + (-1/120) * X 0 ^ 3) * e3 +
    ((3/20) * X 1 * X 2 ^ 2 + (-3/40) * X 0 * X 2 ^ 2 + (-1/6) * X 0 * X 1 * X 2 +
      (1/12) * X 0 ^ 2 * X 2 + (1/60) * X 0 ^ 2 * X 1 + (-1/120) * X 0 ^ 3) * e4 +
    ((1/60) * X 1 * X 2 ^ 2 + (1/180) * X 0 * X 2 ^ 2 + (-1/48) * X 0 * X 1 * X 2 +
      (-1/144) * X 0 ^ 2 * X 2 + (1/240) * X 0 ^ 2 * X 1 + (1/720) * X 0 ^ 3) * e5 +
    ((-1/60) * X 1 * X 2 ^ 2 + (1/180) * X 0 * X 2 ^ 2 + (1/48) * X 0 * X 1 * X 2 +
      (-1/144) * X 0 ^ 2 * X 2 + (-1/240) * X 0 ^ 2 * X 1 + (1/720) * X 0 ^ 3) * e6

/-! ### Rank three: the section cubic is nonzero -/

/-- Rank three: some three of the four forms are independent. -/
def Rank3 (a b c d : V3) : Prop :=
  det3 a b c ≠ 0 ∨ det3 a b d ≠ 0 ∨ det3 a c d ≠ 0 ∨ det3 b c d ≠ 0

/-- All four triple determinants are nonzero. -/
def TripleNZ (a b c d : V3) : Prop :=
  det3 a b c ≠ 0 ∧ det3 a b d ≠ 0 ∧ det3 a c d ≠ 0 ∧ det3 b c d ≠ 0

/-- Rank one: the four forms are pairwise proportional. -/
def Rank1 (a b c d : V3) : Prop :=
  cross a b = 0 ∧ cross a c = 0 ∧ cross a d = 0 ∧ cross b c = 0 ∧ cross b d = 0 ∧ cross c d = 0

/-- With `a, b, c` independent, `a³ + b³ - c³ - d³` is not identically zero: the Fermat cubic
surface contains no plane. -/
theorem exists_cubeF_ne {a b c d : V3} (hd : det3 a b c ≠ 0) : ∃ X, cubeF a b c d X ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have h1 := hcon (cross b c)
  have h2 := hcon (cross c a)
  have h3 := hcon (cross b c + cross c a)
  simp only [cubeF, lf_add, lf_cross, det3_self12, det3_self13] at h1 h2 h3
  rw [← det3_cycle a b c] at h2 h3
  have hp : det3 d b c = det3 a b c := cube_inj (by linear_combination -h1)
  have hq : det3 d c a = det3 a b c := cube_inj (by linear_combination -h2)
  rw [hp, hq] at h3
  apply hd
  have : det3 a b c ^ 3 = 0 := by linear_combination -h3 / 6
  exact pow_eq_zero_iff (by norm_num) |>.mp this

theorem exists_cubeF_ne_of_rank3 {a b c d : V3} (h : Rank3 a b c d) :
    ∃ X, cubeF a b c d X ≠ 0 := by
  rcases h with h | h | h | h
  · exact exists_cubeF_ne h
  · obtain ⟨X, hX⟩ := exists_cubeF_ne (d := c) h
    exact ⟨X, fun e => hX (by unfold cubeF at e ⊢; linarith)⟩
  · obtain ⟨X, hX⟩ := exists_cubeF_ne (a := c) (b := d) (c := a) (d := b)
      (by rw [← det3_cycle]; exact h)
    exact ⟨X, fun e => hX (by unfold cubeF at e ⊢; linarith)⟩
  · obtain ⟨X, hX⟩ := exists_cubeF_ne (a := c) (b := d) (c := b) (d := a)
      (by rw [← det3_cycle]; exact h)
    exact ⟨X, fun e => hX (by unfold cubeF at e ⊢; linarith)⟩

theorem resid_ne_zero {a b c d : V3} (hS : OnConic a b c d) (hr : Rank3 a b c d) :
    resid a b c d ≠ 0 := by
  intro h0
  obtain ⟨X, hX⟩ := exists_cubeF_ne_of_rank3 hr
  apply hX
  rw [plane_ideal hS X, h0, lf_zero_left, mul_zero]

/-! ### The residual line -/

/-- Some pair of forms stays independent on `ker ℓ`. -/
def RankTwoMod (a b c d ℓ : V3) : Prop :=
  det3 a b ℓ ≠ 0 ∨ det3 a c ℓ ≠ 0 ∨ det3 a d ℓ ≠ 0 ∨ det3 b c ℓ ≠ 0 ∨ det3 b d ℓ ≠ 0 ∨
    det3 c d ℓ ≠ 0

theorem eq_zero_of_dets {x y z w : V3} (h : det3 x y z ≠ 0) (h1 : det3 w y z = 0)
    (h2 : det3 x w z = 0) (h3 : det3 x y w = 0) : w = 0 := by
  have k0 : det3 x y z * w 0 = det3 w y z * x 0 + det3 x w z * y 0 + det3 x y w * z 0 := by
    simp only [det3]; ring
  have k1 : det3 x y z * w 1 = det3 w y z * x 1 + det3 x w z * y 1 + det3 x y w * z 1 := by
    simp only [det3]; ring
  have k2 : det3 x y z * w 2 = det3 w y z * x 2 + det3 x w z * y 2 + det3 x y w * z 2 := by
    simp only [det3]; ring
  rw [h1, h2, h3] at k0 k1 k2
  refine v3_ext ?_ ?_ ?_
  · exact (mul_eq_zero.mp (by rw [k0]; ring)).resolve_left h
  · exact (mul_eq_zero.mp (by rw [k1]; ring)).resolve_left h
  · exact (mul_eq_zero.mp (by rw [k2]; ring)).resolve_left h

theorem rankTwoMod_of_rank3 {a b c d ℓ : V3} (h : Rank3 a b c d) (hℓ : ℓ ≠ 0) :
    RankTwoMod a b c d ℓ := by
  by_contra hc
  simp only [RankTwoMod, not_or, not_not] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  apply hℓ
  rcases h with h | h | h | h
  · exact eq_zero_of_dets h (by rw [det3_cycle]; exact h4) (by rw [det3_swap23, h2, neg_zero]) h1
  · exact eq_zero_of_dets h (by rw [det3_cycle]; exact h5) (by rw [det3_swap23, h3, neg_zero]) h1
  · exact eq_zero_of_dets h (by rw [det3_cycle]; exact h6) (by rw [det3_swap23, h3, neg_zero]) h2
  · exact eq_zero_of_dets h (by rw [det3_cycle]; exact h6) (by rw [det3_swap23, h5, neg_zero]) h4

/-- `w` is a multiple of `ℓ`. -/
def Par (w ℓ : V3) : Prop := ∃ μ : ℝ, w = μ • ℓ

theorem par_of_dets {w ℓ m₁ m₂ : V3} (hm : det3 ℓ m₁ m₂ ≠ 0) (h1 : det3 w ℓ m₁ = 0)
    (h2 : det3 w ℓ m₂ = 0) : Par w ℓ := by
  refine ⟨det3 w m₁ m₂ / det3 ℓ m₁ m₂, v3_ext ?_ ?_ ?_⟩ <;>
    simp only [Pi.smul_apply, smul_eq_mul] <;> rw [div_mul_eq_mul_div, eq_div_iff hm] <;>
    simp only [det3] at h1 h2 ⊢
  · linear_combination m₂ 0 * h1 - m₁ 0 * h2
  · linear_combination m₂ 1 * h1 - m₁ 1 * h2
  · linear_combination m₂ 2 * h1 - m₁ 2 * h2

/-- The three real residual lines, as linear relations modulo `ℓ`. -/
def ResidualLines (a b c d ℓ : V3) : Prop :=
  (Par (a - c) ℓ ∧ Par (b - d) ℓ) ∨ (Par (a - d) ℓ ∧ Par (b - c) ℓ) ∨
    (Par (a + b) ℓ ∧ Par (c + d) ℓ)

/-- **Residual line.** If the section cubic vanishes on `ker ℓ` and the forms keep rank two
there, then `ker ℓ` is one of the three real lines of `a³ + b³ = c³ + d³`. -/
theorem residual_lines {a b c d ℓ m₁ m₂ : V3} (hm : det3 ℓ m₁ m₂ ≠ 0)
    (hF : ∀ X, lf ℓ X = 0 → cubeF a b c d X = 0) (hr : RankTwoMod a b c d ℓ) :
    ResidualLines a b c d ℓ := by
  have hline : LineOn (det3 a ℓ m₁) (det3 a ℓ m₂) (det3 b ℓ m₁) (det3 b ℓ m₂)
      (det3 c ℓ m₁) (det3 c ℓ m₂) (det3 d ℓ m₁) (det3 d ℓ m₂) := by
    intro σ τ
    have hX := hF (σ • cross ℓ m₁ + τ • cross ℓ m₂)
      (by simp [lf_add, lf_smul, lf_cross, det3_self12])
    simp only [cubeF, lf_add, lf_smul, lf_cross] at hX
    linear_combination hX
  have hrank : RankTwo (det3 a ℓ m₁) (det3 a ℓ m₂) (det3 b ℓ m₁) (det3 b ℓ m₂)
      (det3 c ℓ m₁) (det3 c ℓ m₂) (det3 d ℓ m₁) (det3 d ℓ m₂) := by
    simp only [RankTwo, binet]
    exact hr.imp (mul_ne_zero hm) fun h => h.imp (mul_ne_zero hm) fun h =>
      h.imp (mul_ne_zero hm) fun h => h.imp (mul_ne_zero hm) fun h =>
        h.imp (mul_ne_zero hm) (mul_ne_zero hm)
  rcases (line_classification hrank).mp hline with
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨par_of_dets hm (by rw [det3_sub_left, h1, sub_self])
      (by rw [det3_sub_left, h2, sub_self]),
      par_of_dets hm (by rw [det3_sub_left, h3, sub_self]) (by rw [det3_sub_left, h4, sub_self])⟩
  · exact Or.inr (Or.inl ⟨par_of_dets hm (by rw [det3_sub_left, h1, sub_self])
      (by rw [det3_sub_left, h2, sub_self]),
      par_of_dets hm (by rw [det3_sub_left, h3, sub_self]) (by rw [det3_sub_left, h4, sub_self])⟩)
  · exact Or.inr (Or.inr ⟨par_of_dets hm (by rw [det3_add_left, h1, neg_add_cancel])
      (by rw [det3_add_left, h2, neg_add_cancel]),
      par_of_dets hm (by rw [det3_add_left, h3, neg_add_cancel])
        (by rw [det3_add_left, h4, neg_add_cancel])⟩)

/-! ### From the residual line to the dual form -/

/-- A quadratic form multiplied by a nonzero linear form `s` vanishes identically only if the
quadratic form does. -/
theorem quad_zero {s u v : V3} {c₁ c₂ c₃ e : ℝ} (hs : s ≠ 0)
    (h : ∀ X, lf s X * (c₁ * lf u X ^ 2 + c₂ * lf v X ^ 2 + c₃ * lf s X ^ 2 + e * cq X) = 0)
    (X : V3) : c₁ * lf u X ^ 2 + c₂ * lf v X ^ 2 + c₃ * lf s X ^ 2 + e * cq X = 0 := by
  have hss := lf_self_pos hs
  by_cases hX : lf s X = 0
  · have off : ∀ t : ℝ, t ≠ 0 → c₁ * lf u (X + t • s) ^ 2 + c₂ * lf v (X + t • s) ^ 2 +
        c₃ * lf s (X + t • s) ^ 2 + e * cq (X + t • s) = 0 := by
      intro t ht
      have hne : lf s (X + t • s) ≠ 0 := by
        rw [lf_add, lf_smul, hX, zero_add]; exact mul_ne_zero ht hss.ne'
      exact (mul_eq_zero.mp (h (X + t • s))).resolve_left hne
    have e1 := off 1 one_ne_zero
    have e2 := off (-1) (by norm_num)
    have e3 := off 2 two_ne_zero
    simp only [lf, cq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 ⊢
    linear_combination e1 + e2 / 3 - e3 / 3
  · exact (mul_eq_zero.mp (h X)).resolve_left hX

/-- **Dual form.** If `q = κ (c₁ u² + c₂ v² + c₃ s²)` for a basis `u, v, s` of `V*`, then its
inverse form `Gver` is diagonal in `u, v, s` with entries `1/(κ cᵢ)`. -/
theorem dual_diag {u v s : V3} {c₁ c₂ c₃ κ : ℝ} (hΔ : det3 u v s ≠ 0)
    (hq : ∀ X, cq X = κ * (c₁ * lf u X ^ 2 + c₂ * lf v X ^ 2 + c₃ * lf s X ^ 2)) :
    κ * c₁ * Gver u u = 1 ∧ κ * c₂ * Gver v v = 1 ∧ κ * c₃ * Gver s s = 1 ∧
      Gver u v = 0 ∧ Gver u s = 0 ∧ Gver v s = 0 := by
  have key : ∀ f X : V3, lf f X =
      κ * (c₁ * Gver u f * lf u X + c₂ * Gver v f * lf v X + c₃ * Gver s f * lf s X) := by
    intro f X
    have h1 := hq (X + ![2 * f 2, -f 1, 2 * f 0])
    have h2 := hq X
    have h3 := hq ![2 * f 2, -f 1, 2 * f 0]
    simp only [cq, lf, Gver_apply, Pi.add_apply, vec0, vec1, vec2] at h1 h2 h3 ⊢
    linear_combination (h1 - h2 - h3) / 2
  have k1 : (κ * c₁ * Gver u u - 1) * det3 u v s = 0 := by
    have k := key u (cross v s)
    simp only [lf_cross] at k
    simp only [det3] at k ⊢
    linear_combination -k
  have k2 : (κ * c₂ * Gver v v - 1) * det3 u v s = 0 := by
    have k := key v (cross s u)
    simp only [lf_cross] at k
    simp only [det3] at k ⊢
    linear_combination -k
  have k3 : (κ * c₃ * Gver s s - 1) * det3 u v s = 0 := by
    have k := key s (cross u v)
    simp only [lf_cross] at k
    simp only [det3] at k ⊢
    linear_combination -k
  have k4 : κ * c₂ * Gver v u * det3 u v s = 0 := by
    have k := key u (cross s u)
    simp only [lf_cross] at k
    simp only [det3] at k ⊢
    linear_combination -k
  have k5 : κ * c₃ * Gver s u * det3 u v s = 0 := by
    have k := key u (cross u v)
    simp only [lf_cross] at k
    simp only [det3] at k ⊢
    linear_combination -k
  have k6 : κ * c₃ * Gver s v * det3 u v s = 0 := by
    have k := key v (cross u v)
    simp only [lf_cross] at k
    simp only [det3] at k ⊢
    linear_combination -k
  have g1 := sub_eq_zero.mp ((mul_eq_zero.mp k1).resolve_right hΔ)
  have g2 := sub_eq_zero.mp ((mul_eq_zero.mp k2).resolve_right hΔ)
  have g3 := sub_eq_zero.mp ((mul_eq_zero.mp k3).resolve_right hΔ)
  have n2 : κ * c₂ ≠ 0 := fun h => by rw [h, zero_mul] at g2; exact zero_ne_one g2
  have n3 : κ * c₃ ≠ 0 := fun h => by rw [h, zero_mul] at g3; exact zero_ne_one g3
  have g4 := (mul_eq_zero.mp ((mul_eq_zero.mp k4).resolve_right hΔ)).resolve_left n2
  have g5 := (mul_eq_zero.mp ((mul_eq_zero.mp k5).resolve_right hΔ)).resolve_left n3
  have g6 := (mul_eq_zero.mp ((mul_eq_zero.mp k6).resolve_right hΔ)).resolve_left n3
  exact ⟨g1, g2, g3, by rw [Gver_symm]; exact g4, by rw [Gver_symm]; exact g5,
    by rw [Gver_symm]; exact g6⟩

/-- Across row and column (`a - c ∥ ℓ`, `b - d ∥ ℓ`): the plane-section premise. -/
theorem across_section {a b c d ℓ : V3} {α β : ℝ}
    (hplane : ∀ X, cubeF a b c d X = cq X * lf ℓ X) (hℓ : ℓ ≠ 0)
    (hα : a - c = α • ℓ) (hβ : b - d = β • ℓ) (hβ0 : β ≠ 0) (hr : Rank3 a b c d) :
    (∃ l k : ℝ, k ≠ 0 ∧ AcrossDiag Gver l k a b c d) ∧ TripleNZ a b c d := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = -α / β := ⟨_, rfl⟩
  have hlβ : l * β = -α := by rw [hl]; exact div_mul_cancel₀ (-α) hβ0
  have comp : ∀ i, a i - c i = l * (d i - b i) := by
    intro i
    have h1 := congrFun hα i
    have h2 := congrFun hβ i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    linear_combination h1 + l * h2 + ℓ i * hlβ
  have hA0 : a 0 = c 0 + l * (d 0 - b 0) := by linear_combination comp 0
  have hA1 : a 1 = c 1 + l * (d 1 - b 1) := by linear_combination comp 1
  have hA2 : a 2 = c 2 + l * (d 2 - b 2) := by linear_combination comp 2
  have hrel : a - c = l • (d - b) := by
    refine v3_ext ?_ ?_ ?_ <;> simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    · exact comp 0
    · exact comp 1
    · exact comp 2
  have hℓs : ∀ X, β * lf ℓ X = -(lf d X - lf b X) := by
    intro X
    have h0 := congrFun hβ 0
    have h1 := congrFun hβ 1
    have h2 := congrFun hβ 2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    simp only [lf]
    linear_combination -(X 0 * h0 + X 1 * h1 + X 2 * h2)
  have hs0 : d - b ≠ 0 := by
    intro h0
    apply hℓ
    have : β • ℓ = 0 := by rw [← hβ, ← neg_sub, h0, neg_zero]
    exact (smul_eq_zero.mp this).resolve_left hβ0
  -- `q` is proportional to the quadratic factor.
  have hquad := quad_zero (u := a + c) (v := b + d) (c₁ := β * (3 * l)) (c₂ := β * (-3))
    (c₃ := β * (l ^ 3 - 1)) (e := 4) hs0 (fun X => by
      have hfac := cubic_factor_across (a := lf a X) (b := lf b X) (c := lf c X) (d := lf d X)
        (l := l) (by simp only [lf]; rw [hA0, hA1, hA2]; ring)
      have hpl := hplane X
      have hls := hℓs X
      simp only [cubeF] at hpl
      rw [lf_add_left, lf_add_left, lf_sub_left]
      linear_combination (-β) * hfac + 4 * β * hpl + 4 * cq X * hls)
  have e1 : det3 a b c = -(l / 4) * det3 (a + c) (b + d) (d - b) := by
    simp only [det3, Pi.add_apply, Pi.sub_apply, hA0, hA1, hA2]; ring
  have e2 : det3 a b d = det3 (a + c) (b + d) (d - b) / 4 := by
    simp only [det3, Pi.add_apply, Pi.sub_apply, hA0, hA1, hA2]; ring
  have e3 : det3 a c d = l / 4 * det3 (a + c) (b + d) (d - b) := by
    simp only [det3, Pi.add_apply, Pi.sub_apply, hA0, hA1, hA2]; ring
  have e4 : det3 b c d = -(det3 (a + c) (b + d) (d - b) / 4) := by
    simp only [det3, Pi.add_apply, Pi.sub_apply, hA0, hA1, hA2]; ring
  have hΔ : det3 (a + c) (b + d) (d - b) ≠ 0 := by
    intro h0
    rw [h0] at e1 e2 e3 e4
    rcases hr with h | h | h | h
    · exact h (by rw [e1]; ring)
    · exact h (by rw [e2]; ring)
    · exact h (by rw [e3]; ring)
    · exact h (by rw [e4]; ring)
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := dual_diag (κ := -β / 4) (c₁ := 3 * l) (c₂ := -3)
    (c₃ := l ^ 3 - 1) hΔ (fun X => by linear_combination hquad X / 4)
  have hl0 : l ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_zero, zero_mul] at g1
    exact zero_ne_one g1
  have k1 : 3 * l * Gver (a + c) (a + c) = -4 / β := by
    rw [eq_div_iff hβ0]; linear_combination (-4) * g1
  have k2 : 3 * Gver (b + d) (b + d) = -(-4 / β) := by
    rw [show -(-4 / β) = 4 / β by ring, eq_div_iff hβ0]; linear_combination 4 * g2
  have k3 : (l ^ 3 - 1) * Gver (d - b) (d - b) = -4 / β := by
    rw [eq_div_iff hβ0]; linear_combination (-4) * g3
  refine ⟨⟨l, -4 / β, div_ne_zero (by norm_num) hβ0, ?_⟩, ?_⟩
  · unfold AcrossDiag
    exact ⟨hrel, k1, k2, k3, g4, g5, g6⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]; exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hl0 (by norm_num))) hΔ
    · rw [e2]; exact div_ne_zero hΔ (by norm_num)
    · rw [e3]; exact mul_ne_zero (div_ne_zero hl0 (by norm_num)) hΔ
    · rw [e4]; exact neg_ne_zero.mpr (div_ne_zero hΔ (by norm_num))

/-- Within row and column (`a + b ∥ ℓ`, `c + d ∥ ℓ`): the plane-section premise. -/
theorem within_section {a b c d ℓ : V3} {α β : ℝ}
    (hplane : ∀ X, cubeF a b c d X = cq X * lf ℓ X) (hℓ : ℓ ≠ 0)
    (hα : a + b = α • ℓ) (hβ : c + d = β • ℓ) (hβ0 : β ≠ 0) (hr : Rank3 a b c d) :
    (∃ l k : ℝ, k ≠ 0 ∧ WithinDiag Gver l k a b c d) ∧ TripleNZ a b c d := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = α / β := ⟨_, rfl⟩
  have hlβ : l * β = α := by rw [hl]; exact div_mul_cancel₀ α hβ0
  have comp : ∀ i, a i + b i = l * (c i + d i) := by
    intro i
    have h1 := congrFun hα i
    have h2 := congrFun hβ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    linear_combination h1 - l * h2 - ℓ i * hlβ
  have hA0 : a 0 = l * (c 0 + d 0) - b 0 := by linear_combination comp 0
  have hA1 : a 1 = l * (c 1 + d 1) - b 1 := by linear_combination comp 1
  have hA2 : a 2 = l * (c 2 + d 2) - b 2 := by linear_combination comp 2
  have hrel : a + b = l • (c + d) := by
    refine v3_ext ?_ ?_ ?_ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · exact comp 0
    · exact comp 1
    · exact comp 2
  have hℓs : ∀ X, β * lf ℓ X = lf c X + lf d X := by
    intro X
    have h0 := congrFun hβ 0
    have h1 := congrFun hβ 1
    have h2 := congrFun hβ 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    simp only [lf]
    linear_combination -(X 0 * h0 + X 1 * h1 + X 2 * h2)
  have hs0 : c + d ≠ 0 := by
    intro h0
    apply hℓ
    have : β • ℓ = 0 := by rw [← hβ, h0]
    exact (smul_eq_zero.mp this).resolve_left hβ0
  have hquad := quad_zero (u := a - b) (v := c - d) (c₁ := β * (3 * l)) (c₂ := β * (-3))
    (c₃ := β * (l ^ 3 - 1)) (e := -4) hs0 (fun X => by
      have hfac := cubic_factor_within (a := lf a X) (b := lf b X) (c := lf c X) (d := lf d X)
        (l := l) (by simp only [lf]; rw [hA0, hA1, hA2]; ring)
      have hpl := hplane X
      have hls := hℓs X
      simp only [cubeF] at hpl
      rw [lf_sub_left, lf_sub_left, lf_add_left]
      linear_combination (-β) * hfac + 4 * β * hpl + 4 * cq X * hls)
  have e1 : det3 a b c = -(l / 4) * det3 (a - b) (c - d) (c + d) := by
    simp only [det3, Pi.add_apply, Pi.sub_apply, hA0, hA1, hA2]; ring
  have e2 : det3 a b d = l / 4 * det3 (a - b) (c - d) (c + d) := by
    simp only [det3, Pi.add_apply, Pi.sub_apply, hA0, hA1, hA2]; ring
  have e3 : det3 a c d = det3 (a - b) (c - d) (c + d) / 4 := by
    simp only [det3, Pi.add_apply, Pi.sub_apply, hA0, hA1, hA2]; ring
  have e4 : det3 b c d = -(det3 (a - b) (c - d) (c + d) / 4) := by
    simp only [det3, Pi.add_apply, Pi.sub_apply, hA0, hA1, hA2]; ring
  have hΔ : det3 (a - b) (c - d) (c + d) ≠ 0 := by
    intro h0
    rw [h0] at e1 e2 e3 e4
    rcases hr with h | h | h | h
    · exact h (by rw [e1]; ring)
    · exact h (by rw [e2]; ring)
    · exact h (by rw [e3]; ring)
    · exact h (by rw [e4]; ring)
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := dual_diag (κ := β / 4) (c₁ := 3 * l) (c₂ := -3)
    (c₃ := l ^ 3 - 1) hΔ (fun X => by linear_combination hquad X / (-4))
  have hl0 : l ≠ 0 := by
    intro h0
    rw [h0, mul_zero, mul_zero, zero_mul] at g1
    exact zero_ne_one g1
  have k1 : 3 * l * Gver (a - b) (a - b) = 4 / β := by
    rw [eq_div_iff hβ0]; linear_combination 4 * g1
  have k2 : 3 * Gver (c - d) (c - d) = -(4 / β) := by
    rw [show -(4 / β) = -4 / β by ring, eq_div_iff hβ0]; linear_combination (-4) * g2
  have k3 : (l ^ 3 - 1) * Gver (c + d) (c + d) = 4 / β := by
    rw [eq_div_iff hβ0]; linear_combination 4 * g3
  refine ⟨⟨l, 4 / β, div_ne_zero (by norm_num) hβ0, ?_⟩, ?_⟩
  · unfold WithinDiag
    exact ⟨hrel, k1, k2, k3, g4, g5, g6⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]; exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hl0 (by norm_num))) hΔ
    · rw [e2]; exact mul_ne_zero (div_ne_zero hl0 (by norm_num)) hΔ
    · rw [e3]; exact div_ne_zero hΔ (by norm_num)
    · rw [e4]; exact neg_ne_zero.mpr (div_ne_zero hΔ (by norm_num))

theorem rank3_swap_cd {a b c d : V3} (h : Rank3 a b c d) : Rank3 a b d c := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl (by rw [det3_swap23]; exact neg_ne_zero.mpr h)))
  · exact Or.inr (Or.inr (Or.inr (by rw [det3_swap23]; exact neg_ne_zero.mpr h)))

theorem tripleNZ_swap_cd {a b c d : V3} (h : TripleNZ a b d c) : TripleNZ a b c d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h2, h1, by rw [det3_swap23]; exact neg_ne_zero.mpr h3,
    by rw [det3_swap23]; exact neg_ne_zero.mpr h4⟩

/-- **Rank three.** At a point of the conic where `c, d > 0`, `b ≠ c` and `b ≠ d`, a rank-three
intersection satisfies the plane-section premise for the dual form `Gver`, and all of its triple
determinants are nonzero. -/
theorem planeSection_of_rank3 {a b c d : V3} (hS : OnConic a b c d) {s₀ t₀ : ℝ}
    (hc : 0 < bq c s₀ t₀) (hd : 0 < bq d s₀ t₀) (hbc : bq b s₀ t₀ ≠ bq c s₀ t₀)
    (hbd : bq b s₀ t₀ ≠ bq d s₀ t₀) (hr : Rank3 a b c d) :
    PlaneSection Gver a b c d ∧ TripleNZ a b c d := by
  have hplane := plane_ideal hS
  have hℓ := resid_ne_zero hS hr
  have hmod := rankTwoMod_of_rank3 hr hℓ
  obtain ⟨m₁, m₂, hm⟩ : ∃ m₁ m₂, det3 (resid a b c d) m₁ m₂ ≠ 0 := by
    rcases hmod with h | h | h | h | h | h
    · exact ⟨a, b, by rw [det3_cycle]; exact h⟩
    · exact ⟨a, c, by rw [det3_cycle]; exact h⟩
    · exact ⟨a, d, by rw [det3_cycle]; exact h⟩
    · exact ⟨b, c, by rw [det3_cycle]; exact h⟩
    · exact ⟨b, d, by rw [det3_cycle]; exact h⟩
    · exact ⟨c, d, by rw [det3_cycle]; exact h⟩
  have hF : ∀ X, lf (resid a b c d) X = 0 → cubeF a b c d X = 0 := fun X h0 => by
    rw [hplane X, h0, mul_zero]
  rcases residual_lines hm hF hmod with
    ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ | ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ | ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩
  · have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hβ
      exact hbd (by rw [sub_eq_zero.mp hβ])
    obtain ⟨⟨l, k, hk, hD⟩, hT⟩ := across_section hplane hℓ hα hβ hβ0 hr
    exact ⟨Or.inl ⟨l, k, hk, hD⟩, hT⟩
  · have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hβ
      exact hbc (by rw [sub_eq_zero.mp hβ])
    have hplane' : ∀ X, cubeF a b d c X = cq X * lf (resid a b c d) X := fun X => by
      rw [← hplane X]; unfold cubeF; ring
    obtain ⟨⟨l, k, hk, hD⟩, hT⟩ := across_section hplane' hℓ hα hβ hβ0 (rank3_swap_cd hr)
    exact ⟨Or.inr (Or.inl ⟨l, k, hk, hD⟩), tripleNZ_swap_cd hT⟩
  · have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hβ
      have h0 : lf (c + d) (ver s₀ t₀) = lf 0 (ver s₀ t₀) := by rw [hβ]
      rw [lf_add_left, lf_zero_left, lf_ver, lf_ver] at h0
      linarith
    obtain ⟨⟨l, k, hk, hD⟩, hT⟩ := within_section hplane hℓ hα hβ hβ0 hr
    exact ⟨Or.inr (Or.inr ⟨l, k, hk, hD⟩), hT⟩

/-! ### Rank two -/

/-- `polar n X` is the derivative of `q` at `X` in the direction `n`. -/
def polar (n X : V3) : ℝ := X 0 * n 2 + X 2 * n 0 - 2 * X 1 * n 1

theorem polar_add (n X Y : V3) : polar n (X + Y) = polar n X + polar n Y := by
  simp only [polar, Pi.add_apply]; ring

theorem polar_sub (n X Y : V3) : polar n (X - Y) = polar n X - polar n Y := by
  simp only [polar, Pi.sub_apply]; ring

/-- If `q · ℓ` is invariant under translation by `n ≠ 0`, then `ℓ = 0` (`q` is nondegenerate). -/
theorem ell_zero {n ℓ : V3} (hn : n ≠ 0)
    (h : ∀ (X : V3) (t : ℝ), cq (X + t • n) * lf ℓ (X + t • n) = cq X * lf ℓ X) : ℓ = 0 := by
  have C1 : ∀ X : V3, polar n X * lf ℓ X + cq X * lf ℓ n = 0 := by
    intro X
    have h1 := h X 1
    have h2 := h X (-1)
    have h3 := h X 2
    simp only [polar, cq, lf, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
    linear_combination (6 * h1 - 2 * h2 - h3) / 6
  have C2 : ∀ X : V3, cq n * lf ℓ X + polar n X * lf ℓ n = 0 := by
    intro X
    have h1 := h X 1
    have h2 := h X (-1)
    simp only [polar, cq, lf, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (h1 + h2) / 2
  have C3 : cq n * lf ℓ n = 0 := by
    have h1 := h 0 1
    simp only [cq, lf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 ⊢
    linear_combination h1
  have hXs : polar n ![n 2, -(n 1) / 2, n 0] = lf n n := by
    simp only [polar, lf, vec0, vec1, vec2]; ring
  have hN := lf_self_pos hn
  have hLn : lf ℓ n = 0 := by
    by_contra hL
    have hq : cq n = 0 := (mul_eq_zero.mp C3).resolve_right hL
    have := C2 ![n 2, -(n 1) / 2, n 0]
    rw [hq, zero_mul, zero_add, hXs] at this
    exact (mul_ne_zero hN.ne' hL) this
  by_contra hℓ
  have hM := lf_self_pos hℓ
  have e1 := C1 ![n 2, -(n 1) / 2, n 0]
  have e2 := C1 (![n 2, -(n 1) / 2, n 0] + ℓ)
  have e3 := C1 (![n 2, -(n 1) / 2, n 0] - ℓ)
  rw [hLn, mul_zero, add_zero, hXs] at e1
  rw [hLn, mul_zero, add_zero, polar_add, lf_add, hXs] at e2
  rw [hLn, mul_zero, add_zero, polar_sub, lf_sub, hXs] at e3
  have hL0 := (mul_eq_zero.mp e1).resolve_left hN.ne'
  rw [hL0, zero_add] at e2
  rw [hL0, zero_sub] at e3
  have f2 := (mul_eq_zero.mp e2).resolve_right hM.ne'
  have f3 := (mul_eq_zero.mp e3).resolve_right (neg_ne_zero.mpr hM.ne')
  linarith

/-- Core of the rank-two exclusion for forms orthogonal to `n = m₁ × m₂`. -/
theorem rank2_core {a b c d m₁ m₂ ℓ P : V3} (hn : cross m₁ m₂ ≠ 0)
    (za : det3 a m₁ m₂ = 0) (zb : det3 b m₁ m₂ = 0) (zc : det3 c m₁ m₂ = 0)
    (zd : det3 d m₁ m₂ = 0) (hplane : ∀ X, cubeF a b c d X = cq X * lf ℓ X)
    (hbin : RankTwo (lf a m₁) (lf a m₂) (lf b m₁) (lf b m₂) (lf c m₁) (lf c m₂) (lf d m₁)
      (lf d m₂))
    (ha : 0 < lf a P) (hb : 0 < lf b P) (hac : lf a P ≠ lf c P) (had : lf a P ≠ lf d P) :
    False := by
  have hzn : ∀ f, det3 f m₁ m₂ = 0 → lf f (cross m₁ m₂) = 0 := fun f hf => by
    rw [lf_cross, hf]
  have hfn : ∀ f : V3, det3 f m₁ m₂ = 0 → ∀ (X : V3) (t : ℝ),
      lf f (X + t • cross m₁ m₂) = lf f X := by
    intro f hf X t
    rw [lf_add, lf_smul, hzn f hf, mul_zero, add_zero]
  have hinv : ∀ (X : V3) (t : ℝ), cubeF a b c d (X + t • cross m₁ m₂) = cubeF a b c d X := by
    intro X t
    simp only [cubeF, hfn a za, hfn b zb, hfn c zc, hfn d zd]
  have hℓ : ℓ = 0 := ell_zero hn (fun X t => by rw [← hplane, ← hplane, hinv])
  have hF0 : ∀ X, cubeF a b c d X = 0 := fun X => by rw [hplane, hℓ, lf_zero_left, mul_zero]
  have hline : LineOn (lf a m₁) (lf a m₂) (lf b m₁) (lf b m₂) (lf c m₁) (lf c m₂) (lf d m₁)
      (lf d m₂) := by
    intro σ τ
    have := hF0 (σ • m₁ + τ • m₂)
    simp only [cubeF, lf_add, lf_smul] at this
    linear_combination this
  have hD : 0 < det3 m₁ m₂ (cross m₁ m₂) := by
    rw [det3_cross_self]; exact lf_self_pos hn
  have van : ∀ w : V3, lf w m₁ = 0 → lf w m₂ = 0 → lf w (cross m₁ m₂) = 0 → lf w P = 0 := by
    intro w h1 h2 h3
    have := lf_cramer w m₁ m₂ (cross m₁ m₂) P
    rw [h1, h2, h3] at this
    simp only [mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hD.ne'
  rcases (line_classification hbin).mp hline with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩
  · have := van (a - c) (by rw [lf_sub_left, h1, sub_self]) (by rw [lf_sub_left, h2, sub_self])
      (by rw [lf_sub_left, hzn a za, hzn c zc, sub_self])
    rw [lf_sub_left] at this
    exact hac (by linarith)
  · have := van (a - d) (by rw [lf_sub_left, h1, sub_self]) (by rw [lf_sub_left, h2, sub_self])
      (by rw [lf_sub_left, hzn a za, hzn d zd, sub_self])
    rw [lf_sub_left] at this
    exact had (by linarith)
  · have := van (a + b) (by rw [lf_add_left, h1, neg_add_cancel])
      (by rw [lf_add_left, h2, neg_add_cancel]) (by rw [lf_add_left, hzn a za, hzn b zb, add_zero])
    rw [lf_add_left] at this
    linarith

/-- **Rank two is impossible** at a point of the conic with `a, b > 0`, `a ≠ c`, `a ≠ d`. -/
theorem not_rank2 {a b c d : V3} (hS : OnConic a b c d) {P : V3} (ha : 0 < lf a P)
    (hb : 0 < lf b P) (hac : lf a P ≠ lf c P) (had : lf a P ≠ lf d P) (h3 : ¬Rank3 a b c d)
    (h1 : ¬Rank1 a b c d) : False := by
  have hplane := plane_ideal hS
  simp only [Rank3, not_or, not_not] at h3
  obtain ⟨z1, z2, z3, z4⟩ := h3
  simp only [Rank1, not_and_or] at h1
  rcases h1 with h | h | h | h | h | h
  · exact rank2_core h (det3_self12 a b) (det3_self13 b a) (by rw [det3_cycle]; exact z1)
      (by rw [det3_cycle]; exact z2) hplane (Or.inl (lagrange_ne h)) ha hb hac had
  · exact rank2_core h (det3_self12 a c) (by rw [det3_swap12, z1, neg_zero]) (det3_self13 c a)
      (by rw [det3_cycle]; exact z3) hplane (Or.inr (Or.inl (lagrange_ne h))) ha hb hac had
  · exact rank2_core h (det3_self12 a d) (by rw [det3_swap12, z2, neg_zero])
      (by rw [det3_swap12, z3, neg_zero]) (det3_self13 d a) hplane
      (Or.inr (Or.inr (Or.inl (lagrange_ne h)))) ha hb hac had
  · exact rank2_core h z1 (det3_self12 b c) (det3_self13 c b) (by rw [det3_cycle]; exact z4)
      hplane (Or.inr (Or.inr (Or.inr (Or.inl (lagrange_ne h))))) ha hb hac had
  · exact rank2_core h z2 (det3_self12 b d) (by rw [det3_swap12, z4, neg_zero]) (det3_self13 d b)
      hplane (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (lagrange_ne h)))))) ha hb hac had
  · exact rank2_core h z3 z4 (det3_self12 c d) (det3_self13 d c) hplane
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (lagrange_ne h)))))) ha hb hac had

/-- **One intersection at a positive distinct point.** Either the plane-section premise holds
with all triple determinants nonzero, or the four forms are pairwise proportional. -/
theorem intersection_cases {a b c d : V3} (hS : OnConic a b c d) {s₀ t₀ : ℝ}
    (ha : 0 < bq a s₀ t₀) (hb : 0 < bq b s₀ t₀) (hc : 0 < bq c s₀ t₀) (hd : 0 < bq d s₀ t₀)
    (hac : bq a s₀ t₀ ≠ bq c s₀ t₀) (had : bq a s₀ t₀ ≠ bq d s₀ t₀)
    (hbc : bq b s₀ t₀ ≠ bq c s₀ t₀) (hbd : bq b s₀ t₀ ≠ bq d s₀ t₀) :
    (PlaneSection Gver a b c d ∧ TripleNZ a b c d) ∨ Rank1 a b c d := by
  by_cases h3 : Rank3 a b c d
  · exact Or.inl (planeSection_of_rank3 hS hc hd hbc hbd h3)
  · by_cases h1 : Rank1 a b c d
    · exact Or.inr h1
    · exact (not_rank2 hS (P := ver s₀ t₀) (by rwa [lf_ver]) (by rwa [lf_ver])
        (by rwa [lf_ver, lf_ver]) (by rwa [lf_ver, lf_ver]) h3 h1).elim

end OMA.SemiMagicCubes.ConicSection

#print axioms OMA.SemiMagicCubes.ConicSection.plane_ideal
#print axioms OMA.SemiMagicCubes.ConicSection.exists_cubeF_ne_of_rank3
#print axioms OMA.SemiMagicCubes.ConicSection.residual_lines
#print axioms OMA.SemiMagicCubes.ConicSection.dual_diag
#print axioms OMA.SemiMagicCubes.ConicSection.planeSection_of_rank3
#print axioms OMA.SemiMagicCubes.ConicSection.not_rank2
#print axioms OMA.SemiMagicCubes.ConicSection.intersection_cases
