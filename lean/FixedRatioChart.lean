import ResearchClaims

/-!
# The four-coordinate chart for `FixedTwoRatiosFinite`

Fix the row ratio `l` and the column ratio `m` of `ResearchClaims.FixedTwoRatiosFinite`.
Every row `(g i 0 : g i 1 : g i 2)` of an eligible grid lies on the plane cubic
`D_l : (l - 1) X³ - l Y³ + Z³ = 0`, and the first column `(g 0 0 : g 1 0 : g 2 0)` lies on `D_m`.
In the affine charts `X = 1` the rows are `(1 : a i : b i)` and the normalized first column is
`(1 : r 1 : r 2)`. The common horizontal gap becomes `r i ^ 3 * (a i ^ 3 - 1) = a 0 ^ 3 - 1`.

This file proves that the chart is a bijection from the normalized grids onto the eligible chart
points, with inverse `g i j = r i * (1, a i, b i) j`, so `FixedTwoRatiosFinite` is equivalent to
finiteness of the eligible chart points for every pair of ratios (`fixedTwoRatiosFinite_iff`).

It then gives an explicit birational map between `D_c` and the Mathlib elliptic curve
`E_c : y² = x³ - 432 (c (c - 1))²`. Through it the chart lands in the group
`A(ℚ) = E_l(ℚ)³ × E_m(ℚ)`, inside the rational points `W l m` of the subvariety cut out by the
common gap. `fixedTwoRatiosFinite_of_inputs` derives `FixedTwoRatiosFinite` from two named
geometric inputs that Mathlib cannot supply. `MordellLangInput` is Faltings' theorem for this
subvariety. `GridCosetObstruction` is the genus-one obstruction of
`three_point_twist_review.md`. Neither mentions grids beyond membership of one lifted point.
-/

namespace OMA.SemiMagicCubes.FixedRatioChart

open ResearchClaims

/-- The projective plane cubic `D_c : (c - 1) X³ - c Y³ + Z³ = 0`. -/
def OnCubic (c : ℚ) (v : Fin 3 → ℚ) : Prop :=
  (c - 1) * v 0 ^ 3 - c * v 1 ^ 3 + v 2 ^ 3 = 0

/-- The affine chart `X = 1` of `D_c`, written as a ratio of cube gaps. -/
def OnD (c y z : ℚ) : Prop :=
  z ^ 3 - 1 = c * (y ^ 3 - 1)

lemma onCubic_one (c y z : ℚ) : OnCubic c ![1, y, z] ↔ OnD c y z := by
  simp only [OnCubic, OnD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  constructor <;> intro h <;> linear_combination h

/-- The set whose finiteness `FixedTwoRatiosFinite` asserts for ratios `l` and `m`. -/
def grids (l m : ℚ) : Set (Grid ℚ) :=
  {g | SortedRootGrid g ∧ g 0 0 = 1 ∧
    g 0 2 ^ 3 - g 0 0 ^ 3 = l * (g 0 1 ^ 3 - g 0 0 ^ 3) ∧
    g 2 0 ^ 3 - g 0 0 ^ 3 = m * (g 1 0 ^ 3 - g 0 0 ^ 3)}

lemma fixedTwoRatiosFinite_iff_grids :
    FixedTwoRatiosFinite ↔ ∀ l m : ℚ, 1 < l → 1 < m → (grids l m).Finite :=
  Iff.rfl

/-- Rows lie on `D_l` and the first column on `D_m`, without normalization. -/
theorem rows_and_column_onCubic {l m : ℚ} {g : Grid ℚ}
    (hadd : ∀ i j, g i j ^ 3 + g 0 0 ^ 3 = g i 0 ^ 3 + g 0 j ^ 3)
    (hl : g 0 2 ^ 3 - g 0 0 ^ 3 = l * (g 0 1 ^ 3 - g 0 0 ^ 3))
    (hm : g 2 0 ^ 3 - g 0 0 ^ 3 = m * (g 1 0 ^ 3 - g 0 0 ^ 3)) :
    (∀ i, OnCubic l (g i)) ∧ OnCubic m (fun i => g i 0) := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [OnCubic]
    linear_combination hadd i 2 - l * hadd i 1 + hl
  · simp only [OnCubic]
    linear_combination hm

/-- Chart coordinates: rows `(1 : a i : b i)` on `D_l` and the first column `(1 : r₁ : r₂)`
on `D_m`. -/
@[ext] structure Pt where
  a : Fin 3 → ℚ
  b : Fin 3 → ℚ
  r₁ : ℚ
  r₂ : ℚ

/-- The scale of row `i`, which is its first root after normalizing `g 0 0 = 1`. -/
def Pt.r (p : Pt) : Fin 3 → ℚ := ![1, p.r₁, p.r₂]

/-- The chart of a grid. -/
def chart (g : Grid ℚ) : Pt where
  a i := g i 1 / g i 0
  b i := g i 2 / g i 0
  r₁ := g 1 0
  r₂ := g 2 0

/-- Inverse reconstruction `g i j = r i * (1, a i, b i) j`. -/
def grid (p : Pt) : Grid ℚ := fun i j => p.r i * ![1, p.a i, p.b i] j

/-- Equations of the grid variety in the chart: three rows on `D_l`, the first column on `D_m`,
and a common horizontal gap. -/
def Eqns (l m : ℚ) (p : Pt) : Prop :=
  (∀ i, OnD l (p.a i) (p.b i)) ∧ OnD m p.r₁ p.r₂ ∧
    ∀ i, p.r i ^ 3 * (p.a i ^ 3 - 1) = p.a 0 ^ 3 - 1

/-- The eligible chart points: solutions of `Eqns` whose reconstruction is a positive sorted
grid of distinct roots. -/
def eligible (l m : ℚ) : Set Pt :=
  {p | Eqns l m p ∧ SortedRootGrid (grid p)}

lemma chart_r {g : Grid ℚ} (h00 : g 0 0 = 1) (i : Fin 3) : (chart g).r i = g i 0 := by
  fin_cases i <;> simp [Pt.r, chart, h00]

/-- The chart of an eligible grid satisfies the equations of the grid variety. -/
theorem chart_eqns {l m : ℚ} {g : Grid ℚ} (hg : g ∈ grids l m) : Eqns l m (chart g) := by
  obtain ⟨⟨-, hpos, -, -, hadd⟩, h00, hl, hm⟩ := hg
  have h0 (i : Fin 3) : g i 0 ≠ 0 := (hpos i 0).ne'
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · have hrow := (rows_and_column_onCubic hadd hl hm).1 i
    have hi := h0 i
    simp only [OnCubic] at hrow
    simp only [OnD, chart, div_pow]
    field_simp
    linear_combination hrow
  · simp only [OnD, chart]
    rw [h00] at hm
    linear_combination hm
  · have hi := h0 i
    rw [chart_r h00]
    simp only [chart, div_pow, h00]
    field_simp
    have := hadd i 1
    rw [h00] at this
    linear_combination this

/-- Reconstruction inverts the chart on eligible grids. -/
theorem grid_chart {l m : ℚ} {g : Grid ℚ} (hg : g ∈ grids l m) : grid (chart g) = g := by
  obtain ⟨⟨-, hpos, -, -, -⟩, h00, -⟩ := hg
  funext i j
  have h0 : g i 0 ≠ 0 := (hpos i 0).ne'
  simp only [grid, chart_r h00]
  fin_cases j <;> simp [chart] <;> field_simp

/-- The chart inverts reconstruction when every row scale is nonzero. -/
theorem chart_grid {p : Pt} (hr : ∀ i, p.r i ≠ 0) : chart (grid p) = p := by
  have h1 : p.r₁ ≠ 0 := hr 1
  have h2 : p.r₂ ≠ 0 := hr 2
  ext i
  · fin_cases i <;> simp [chart, grid, Pt.r, h1, h2]
  · fin_cases i <;> simp [chart, grid, Pt.r, h1, h2]
  · simp [chart, grid, Pt.r]
  · simp [chart, grid, Pt.r]

/-- The chart is injective on the grids of `FixedTwoRatiosFinite`. -/
theorem chart_injOn (l m : ℚ) : Set.InjOn chart (grids l m) := by
  intro g hg g' hg' h
  rw [← grid_chart hg, ← grid_chart hg', h]

/-- Eligible grids map to eligible chart points. -/
theorem chart_mem {l m : ℚ} {g : Grid ℚ} (hg : g ∈ grids l m) : chart g ∈ eligible l m :=
  ⟨chart_eqns hg, (grid_chart hg).symm ▸ hg.1⟩

/-- Reconstruction from an eligible chart point is a normalized grid with both ratios. -/
theorem grid_mem {l m : ℚ} {p : Pt} (hp : p ∈ eligible l m) : grid p ∈ grids l m := by
  obtain ⟨⟨hrow, hcol, hgap⟩, hs⟩ := hp
  refine ⟨hs, ?_, ?_, ?_⟩
  · simp [grid, Pt.r]
  · have := hrow 0
    simp only [OnD] at this
    simp only [grid, Pt.r]
    simp
    linear_combination this
  · simp only [OnD] at hcol
    simp only [grid, Pt.r]
    simp
    linear_combination hcol

/-- Every eligible chart point has nonzero row scales, since its reconstruction is positive. -/
lemma r_ne_zero {l m : ℚ} {p : Pt} (hp : p ∈ eligible l m) (i : Fin 3) : p.r i ≠ 0 := by
  have := hp.2.2.1 i 0
  simp only [grid] at this
  simp at this
  exact this.ne'

/-- The chart is a bijection from the grids of `FixedTwoRatiosFinite` onto the eligible chart
points, with inverse `grid`. -/
theorem bijOn_chart (l m : ℚ) : Set.BijOn chart (grids l m) (eligible l m) :=
  ⟨fun _ hg => chart_mem hg, chart_injOn l m, fun p hp =>
    ⟨grid p, grid_mem hp, chart_grid (r_ne_zero hp)⟩⟩

theorem invOn (l m : ℚ) : Set.InvOn grid chart (grids l m) (eligible l m) :=
  ⟨fun _ hg => grid_chart hg, fun _ hp => chart_grid (r_ne_zero hp)⟩

/-- Finiteness transfers in both directions through the chart. -/
theorem grids_finite_iff (l m : ℚ) : (grids l m).Finite ↔ (eligible l m).Finite :=
  ⟨fun h => (bijOn_chart l m).image_eq ▸ h.image chart,
    fun h => (h.image grid).subset fun g hg => ⟨chart g, chart_mem hg, grid_chart hg⟩⟩

/-- `FixedTwoRatiosFinite` is exactly the finiteness of the eligible chart points for every pair
of ratios greater than one. -/
theorem fixedTwoRatiosFinite_iff :
    FixedTwoRatiosFinite ↔ ∀ l m : ℚ, 1 < l → 1 < m → (eligible l m).Finite := by
  simp only [fixedTwoRatiosFinite_iff_grids, grids_finite_iff]

/-! ## Eligible chart points -/

/-- Coordinates of an eligible chart point satisfy the bounds needed by the Weierstrass charts. -/
lemma eligible_props {l m : ℚ} {p : Pt} (hp : p ∈ eligible l m) :
    (∀ i, 1 < p.a i ∧ OnD l (p.a i) (p.b i)) ∧ 1 < p.r₁ ∧ OnD m p.r₁ p.r₂ ∧
      ∀ i, p.r i ^ 3 * (p.a i ^ 3 - 1) = p.a 0 ^ 3 - 1 := by
  obtain ⟨⟨hrow, hcol, hgap⟩, -, hpos, hmono, hcolmono, -⟩ := hp
  refine ⟨fun i => ⟨?_, hrow i⟩, ?_, hcol, hgap⟩
  · have hr : 0 < p.r i := by simpa [grid] using hpos i 0
    have h01 : grid p i 0 < grid p i 1 := hmono i (by decide)
    simp only [grid] at h01
    simp at h01
    nlinarith
  · have h := hcolmono 0 (show (0 : Fin 3) < 1 by decide)
    simpa [grid, Pt.r] using h

/-! ## The Weierstrass model of `D_c`

`D_c` has the rational point `O = (1 : 1 : 1)`. The maps `φ = (phiX, phiY)` and `ψ = psiV` below
are birational maps between `D_c` and `E_c : y² = x³ - 432 k²` with `k = c (c - 1)`, and `φ` has a
pole at `O`. Lean checks these facts for `c > 1`:

* `ψ` maps `E_c` into `D_c` (`toD_onCubic`) and `φ` maps the chart points with `a > 1` into `E_c`
  (`phi_on_E`);
* `φ ∘ ψ = id` on `E_c` (`phi_psiV_x`, `phi_psiV_y`), and `ψ ∘ φ` fixes every such chart point
  projectively (`toD_rowPt`);
* `psiV` has no zero at any rational affine point of `E_c` (`psiV_ne_zero`).

A rational map between smooth projective curves extends to a morphism, so `ψ` is the inverse
isomorphism. By the last item it is given by `psiV` at every rational affine point, and `toD`
assigns it the limit `O` at the origin. Hence `toD` is `ψ` on all of `E_c(ℚ)`. This
identification is the standard fact relied on when reading `W` below as the rational points of a
closed subvariety. Lean does not check it. -/

/-- `k = c (c - 1)`. -/
def kk (c : ℚ) : ℚ := c * (c - 1)

/-- The elliptic curve `E_c : y² = x³ - 432 k²`, the Jacobian of `D_c`, as a Mathlib Weierstrass
curve. Its rational points form Mathlib's group `(E c).Point`. -/
def E (c : ℚ) : WeierstrassCurve.Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := -432 * kk c ^ 2 }

lemma E_equation_iff (c x y : ℚ) :
    (E c).Equation x y ↔ y ^ 2 = x ^ 3 - 432 * kk c ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [E]
  constructor <;> intro h <;> linear_combination h

lemma E_nonsingular {c x y : ℚ} (hk : kk c ≠ 0) (h : y ^ 2 = x ^ 3 - 432 * kk c ^ 2) :
    (E c).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', E_equation_iff]
  refine ⟨h, ?_⟩
  simp only [E, zero_mul, mul_zero, add_zero, zero_sub, ne_eq, neg_eq_zero]
  by_contra hcon
  simp only [not_or, not_not] at hcon
  have hx : x = 0 := by
    have : x ^ 2 = 0 := by linear_combination hcon.1 / 3
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hy : y = 0 := by linear_combination hcon.2 / 2
  subst hx hy
  have : kk c ^ 2 = 0 := by linear_combination h / 432
  exact hk (pow_eq_zero_iff (by norm_num) |>.mp this)

/-- The tangent line to `D_c` at `O`. -/
def lin (c : ℚ) (v : Fin 3 → ℚ) : ℚ := (c - 1) * v 0 - c * v 1 + v 2

/-- A conic through `O`, tangent to `D_c` at the third point of the tangent line at `O`. -/
def quad (c : ℚ) (v : Fin 3 → ℚ) : ℚ :=
  (c ^ 2 - 1) * v 0 ^ 2 - c * (c - 2) * v 1 ^ 2 - (2 * c - 1) * v 2 ^ 2

/-- `φ : D_c → E_c` on the chart `X = 1`: `x = -12 k (1 + a + b) / lin`, `y = 36 k quad / lin²`. -/
def phiX (c a b : ℚ) : ℚ := -12 * kk c * (1 + a + b) / lin c ![1, a, b]

def phiY (c a b : ℚ) : ℚ := 36 * kk c * quad c ![1, a, b] / lin c ![1, a, b] ^ 2

/-- The rational point `P*` of `E_c`; `-P*` is the base point of the quadratic forms below. -/
def xs (c : ℚ) : ℚ := 4 * (c ^ 2 - c + 1)

def ys (c : ℚ) : ℚ := -4 * (c - 2) * (c + 1) * (2 * c - 1)

lemma ys_on_E (c : ℚ) : ys c ^ 2 = xs c ^ 3 - 432 * kk c ^ 2 := by
  simp only [xs, ys, kk]; ring

/-- `ψ : E_c → D_c` at an affine point, as a projective representative. -/
def psiV (c x y : ℚ) : Fin 3 → ℚ :=
  ![(y + ys c) * (x + xs c - 12 * c) + 2 * (c + 1) * (x ^ 2 + x * xs c + xs c ^ 2),
    (y + ys c) * (x + xs c + 12 * (c - 1)) + 2 * (c - 2) * (x ^ 2 + x * xs c + xs c ^ 2),
    (y + ys c) * (x + xs c - 12 * kk c) - 2 * (2 * c - 1) * (x ^ 2 + x * xs c + xs c ^ 2)]

/-- `ψ` on all rational points of `E_c`, with the origin sent to `O = (1 : 1 : 1)`. -/
def toD (c : ℚ) : (E c).Point → Fin 3 → ℚ
  | .zero => ![1, 1, 1]
  | .some x y _ => psiV c x y

/-- `ψ` lands on `D_c`. -/
theorem psiV_onCubic {c x y : ℚ} (h : y ^ 2 = x ^ 3 - 432 * kk c ^ 2) :
    OnCubic c (psiV c x y) := by
  simp only [OnCubic, psiV, xs, ys, kk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h ⊢
  linear_combination (108 * c * (c - 1) * (-y + 8 * c ^ 3 - 12 * c ^ 2 - 12 * c + 8) *
    (16 * c ^ 4 - 32 * c ^ 3 + 4 * c ^ 2 * x + 48 * c ^ 2 - 4 * c * x - 32 * c + x ^ 2 + 4 * x +
      16)) * h

theorem toD_onCubic (c : ℚ) (P : (E c).Point) : OnCubic c (toD c P) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [toD, OnCubic]
  · exact psiV_onCubic ((E_equation_iff c x y).mp h.1)

/-- `φ ∘ ψ = id`, first coordinate: `x * lin(ψ) = -12 k * (sum of ψ)`. -/
theorem phi_psiV_x (c x y : ℚ) :
    x * lin c (psiV c x y) = -12 * kk c * (psiV c x y 0 + psiV c x y 1 + psiV c x y 2) := by
  simp only [lin, psiV, xs, ys, kk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- `φ ∘ ψ = id`, second coordinate: `y * lin(ψ)² = 36 k * quad(ψ)`. -/
theorem phi_psiV_y {c x y : ℚ} (h : y ^ 2 = x ^ 3 - 432 * kk c ^ 2) :
    y * lin c (psiV c x y) ^ 2 = 36 * kk c * quad c (psiV c x y) := by
  simp only [lin, quad, psiV, xs, ys, kk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h ⊢
  linear_combination (-1296 * c ^ 2 * (c - 1) ^ 2 * (-y + 8 * c ^ 3 - 12 * c ^ 2 - 12 * c + 8)) * h

/-- `ψ` has no rational affine base point. -/
theorem psiV_ne_zero {c x y : ℚ} (hc : 1 < c) (h : y ^ 2 = x ^ 3 - 432 * kk c ^ 2) :
    psiV c x y ≠ 0 := by
  intro h0
  have e0 : psiV c x y 0 = 0 := by rw [h0]; rfl
  have e1 : psiV c x y 1 = 0 := by rw [h0]; rfl
  have e2 : psiV c x y 2 = 0 := by rw [h0]; rfl
  simp only [psiV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
  have hxs : 0 < xs c := by simp only [xs]; nlinarith
  have hys := ys_on_E c
  have hc0 : c ≠ 0 := by positivity
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hc)
  -- `(x - x*) ψ = (y + y*) ψ₁` on `E_c`, where `ψ₁` is the quadratic representative.
  have f0 : (y + ys c) * (x ^ 2 - 12 * c * x + 2 * (c + 1) * y + 72 * c * (c - 1) ^ 2) = 0 := by
    simp only [xs, ys, kk] at e0 h ⊢
    linear_combination (x - 4 * (c ^ 2 - c + 1)) * e0 + 2 * (c + 1) * h
  have f1 : (y + ys c) * (x ^ 2 + 12 * (c - 1) * x + 2 * (c - 2) * y - 72 * c ^ 2 * (c - 1)) = 0 := by
    simp only [xs, ys, kk] at e1 h ⊢
    linear_combination (x - 4 * (c ^ 2 - c + 1)) * e1 + 2 * (c - 2) * h
  have f2 : (y + ys c) * (x ^ 2 - 12 * kk c * x - 2 * (2 * c - 1) * y + 72 * kk c) = 0 := by
    simp only [xs, ys, kk] at e2 h ⊢
    linear_combination (x - 4 * (c ^ 2 - c + 1)) * e2 - 2 * (2 * c - 1) * h
  by_cases hy : y + ys c = 0
  · -- `y = -y*` forces `x³ = x*³`, hence `x = x*`, and `ψ(-P*) ≠ 0`.
    have hcube : (x - xs c) * (x ^ 2 + x * xs c + xs c ^ 2) = 0 := by
      have : y = -ys c := by linear_combination hy
      subst this
      linear_combination hys - h
    have hx : x = xs c := by
      rcases mul_eq_zero.mp hcube with h1 | h1
      · linear_combination h1
      · nlinarith [sq_nonneg (x + xs c / 2)]
    subst hx
    have : y = -ys c := by linear_combination hy
    subst this
    simp only [xs, ys] at e0
    nlinarith [sq_nonneg (c ^ 2 - c + 1), mul_pos (by linarith : (0 : ℚ) < c + 1)
      (pow_pos (show (0 : ℚ) < c ^ 2 - c + 1 by nlinarith) 2)]
  · have g0 := (mul_eq_zero.mp f0).resolve_left hy
    have g1 := (mul_eq_zero.mp f1).resolve_left hy
    have g2 := (mul_eq_zero.mp f2).resolve_left hy
    simp only [kk] at g2
    have hx' : c * (c - 1) * (x - xs c) = 0 := by
      simp only [xs]
      linear_combination (-(c - 1) * g0 + c * g1 - g2) / 36
    have hx : x = xs c := by
      rcases mul_eq_zero.mp hx' with h1 | h1
      · exact absurd h1 (mul_ne_zero hc0 hc1)
      · linear_combination h1
    subst hx
    have hy' : y = ys c := by
      simp only [xs, ys] at g0 g1 ⊢
      linear_combination (g0 - g1) / 6
    subst hy'
    have key : psiV c (xs c) (ys c) 0 - psiV c (xs c) (ys c) 1 =
        96 * (7 * (c * (c - 1) - 1 / 14) ^ 2 + 27 / 28) := by
      simp only [psiV, xs, ys, kk, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp only [psiV, Matrix.cons_val_zero, Matrix.cons_val_one] at key
    rw [e0, e1] at key
    have : 0 < 96 * (7 * (c * (c - 1) - 1 / 14) ^ 2 + 27 / 28) := by positivity
    linarith

/-- The tangent line at `O` meets `D_c` again only at `T`, which has `a = (c - 2) / (c + 1) < 1`. -/
lemma lin_ne_zero {c a b : ℚ} (hc : 1 < c) (ha : 1 < a) (hD : OnD c a b) :
    lin c ![1, a, b] ≠ 0 := by
  intro h0
  simp only [lin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_one] at h0
  have hb : b = c * a - c + 1 := by linear_combination h0
  subst hb
  simp only [OnD] at hD
  have : c * (a - 1) ^ 2 * (c - 1) * (a * c + a - c + 2) = 0 := by linear_combination hD
  have h1 : 0 < c * (a - 1) ^ 2 * (c - 1) * (a * c + a - c + 2) := by
    have : 0 < a * c + a - c + 2 := by nlinarith
    have : 0 < a - 1 := by linarith
    have : 0 < c - 1 := by linarith
    positivity
  linarith

/-- `φ` lands on `E_c`. -/
theorem phi_on_E {c a b : ℚ} (hc : 1 < c) (ha : 1 < a) (hD : OnD c a b) :
    phiY c a b ^ 2 = phiX c a b ^ 3 - 432 * kk c ^ 2 := by
  have hL := lin_ne_zero hc ha hD
  have key : 3 * quad c ![1, a, b] ^ 2 + 4 * kk c * (1 + a + b) ^ 3 * lin c ![1, a, b] +
      lin c ![1, a, b] ^ 4 = 0 := by
    simp only [OnD] at hD
    simp only [quad, lin, kk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (-4 * (a * c ^ 3 - 4 * a * c ^ 2 + 4 * a * c - 4 * b * c ^ 2 + 4 * b * c -
      b - c ^ 3 - c ^ 2 + c + 1)) * hD
  simp only [phiX, phiY, div_pow]
  field_simp
  linear_combination (432 * kk c ^ 2) * key

/-- The scaled components of `ψ ∘ φ`. -/
def psiPhiNum (c a b : ℚ) (i : Fin 3) : ℚ :=
  (36 * kk c * quad c ![1, a, b] + ys c * lin c ![1, a, b] ^ 2) *
      (-12 * kk c * (1 + a + b) + (xs c + ![-12 * c, 12 * (c - 1), -12 * kk c] i) * lin c ![1, a, b]) +
    ![2 * (c + 1), 2 * (c - 2), -2 * (2 * c - 1)] i * lin c ![1, a, b] *
      (144 * kk c ^ 2 * (1 + a + b) ^ 2 - 12 * kk c * (1 + a + b) * xs c * lin c ![1, a, b] +
        xs c ^ 2 * lin c ![1, a, b] ^ 2)

lemma psiV_phi {c a b : ℚ} (hL : lin c ![1, a, b] ≠ 0) (i : Fin 3) :
    psiV c (phiX c a b) (phiY c a b) i = psiPhiNum c a b i / lin c ![1, a, b] ^ 3 := by
  rw [eq_div_iff (pow_ne_zero 3 hL)]
  fin_cases i <;>
  · simp only [psiV, psiPhiNum, phiX, phiY, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp
    ring

/-- `ψ ∘ φ = id` on the chart: the image of `(1 : a : b)` is proportional to it. -/
theorem psiPhiNum_one {c a b : ℚ} (hD : OnD c a b) :
    psiPhiNum c a b 1 = a * psiPhiNum c a b 0 := by
  simp only [OnD] at hD
  simp only [psiPhiNum, quad, lin, xs, ys, kk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-864 * c ^ 2 * (c - 1) ^ 2 * (a * c + a - c + 2)) * hD

theorem psiPhiNum_two {c a b : ℚ} (hD : OnD c a b) :
    psiPhiNum c a b 2 = b * psiPhiNum c a b 0 := by
  simp only [OnD] at hD
  simp only [psiPhiNum, quad, lin, xs, ys, kk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-864 * c ^ 2 * (c - 1) ^ 2 * (b * c + b + 2 * c - 1)) * hD

open Classical in
/-- `φ` as a total map to the group of rational points. -/
noncomputable def rowPt (c a b : ℚ) : (E c).Point :=
  if h : (E c).Nonsingular (phiX c a b) (phiY c a b) then .some _ _ h else .zero

lemma rowPt_eq {c a b : ℚ} (hc : 1 < c) (ha : 1 < a) (hD : OnD c a b) :
    ∃ h, rowPt c a b = .some (phiX c a b) (phiY c a b) h := by
  have hk : kk c ≠ 0 := by
    simp only [kk]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (ne_of_gt hc))
  have hns := E_nonsingular hk (phi_on_E hc ha hD)
  exact ⟨hns, by simp [rowPt, hns]⟩

/-- `ψ(φ(1 : a : b)) = μ (1 : a : b)` with `μ ≠ 0`. -/
theorem toD_rowPt {c a b : ℚ} (hc : 1 < c) (ha : 1 < a) (hD : OnD c a b) :
    ∃ μ : ℚ, μ ≠ 0 ∧ toD c (rowPt c a b) = μ • ![1, a, b] := by
  obtain ⟨hns, heq⟩ := rowPt_eq hc ha hD
  have hL := lin_ne_zero hc ha hD
  rw [heq]
  simp only [toD]
  set v := psiV c (phiX c a b) (phiY c a b) with hv
  have h1 : v 1 = a * v 0 := by
    rw [hv, psiV_phi hL, psiV_phi hL, psiPhiNum_one hD, mul_div_assoc]
  have h2 : v 2 = b * v 0 := by
    rw [hv, psiV_phi hL, psiV_phi hL, psiPhiNum_two hD, mul_div_assoc]
  have hvec : v = v 0 • ![1, a, b] := by
    funext i
    fin_cases i
    · simp
    · simp [h1, mul_comm]
    · simp [h2, mul_comm]
  refine ⟨v 0, fun h0 => ?_, hvec⟩
  have hne := psiV_ne_zero hc (phi_on_E hc ha hD)
  rw [← hv, hvec, h0, zero_smul] at hne
  exact hne rfl

lemma rowPt_inj {c a b a' b' : ℚ} (hc : 1 < c) (ha : 1 < a) (hD : OnD c a b) (ha' : 1 < a')
    (hD' : OnD c a' b') (h : rowPt c a b = rowPt c a' b') : a = a' ∧ b = b' := by
  obtain ⟨μ, hμ, e⟩ := toD_rowPt hc ha hD
  obtain ⟨μ', -, e'⟩ := toD_rowPt hc ha' hD'
  rw [h, e'] at e
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  have h2 := congrFun e 2
  simp at h0 h1 h2
  subst h0
  exact ⟨(mul_left_cancel₀ hμ h1).symm, (mul_left_cancel₀ hμ h2).symm⟩

/-! ## The ambient abelian fourfold and the remaining geometric inputs -/

/-- Rational points of `A = E_l³ × E_m`, isomorphic to `D_l³ × D_m` through `ψ`. -/
abbrev Amb (l m : ℚ) := (E l).Point × (E l).Point × (E l).Point × (E m).Point

/-- Common horizontal gap of rows `0` and `i` in homogeneous coordinates, with first column `R`:
`R_i³ (Y_i³ - X_i³) X_0³ = R_0³ (Y_0³ - X_0³) X_i³`. -/
def Coupling (P₀ P R : Fin 3 → ℚ) (i : Fin 3) : Prop :=
  R i ^ 3 * (P 1 ^ 3 - P 0 ^ 3) * P₀ 0 ^ 3 = R 0 ^ 3 * (P₀ 1 ^ 3 - P₀ 0 ^ 3) * P 0 ^ 3

/-- The rational points of the closed subvariety `V ⊆ A` on which rows `1, 2` share the horizontal
gap of row `0`, measured with the first column. On the open set `X₀ X₁ X₂ R₀ ≠ 0` its equations are
exactly the chart equations, so `V` agrees with the grid closure `Z` of the review near every
positive grid. -/
def W (l m : ℚ) : Set (Amb l m) :=
  {e | Coupling (toD l e.1) (toD l e.2.1) (toD m e.2.2.2) 1 ∧
    Coupling (toD l e.1) (toD l e.2.2.1) (toD m e.2.2.2) 2}

/-- The four-coordinate image of a chart point in `A(ℚ)`. -/
noncomputable def lift (l m : ℚ) (p : Pt) : Amb l m :=
  (rowPt l (p.a 0) (p.b 0), rowPt l (p.a 1) (p.b 1), rowPt l (p.a 2) (p.b 2), rowPt m p.r₁ p.r₂)

lemma coupling_smul {μ₀ μ ν a₀ b₀ a b r₁ r₂ r : ℚ} {i : Fin 3}
    (h : r ^ 3 * (a ^ 3 - 1) = a₀ ^ 3 - 1) (hi : (![1, r₁, r₂] : Fin 3 → ℚ) i = r) :
    Coupling (μ₀ • ![1, a₀, b₀]) (μ • ![1, a, b]) (ν • ![1, r₁, r₂]) i := by
  simp only [Coupling, Pi.smul_apply, smul_eq_mul, hi]
  simp
  linear_combination (ν ^ 3 * μ₀ ^ 3 * μ ^ 3) * h

theorem lift_mem_W {l m : ℚ} (hl : 1 < l) (hm : 1 < m) {p : Pt} (hp : p ∈ eligible l m) :
    lift l m p ∈ W l m := by
  obtain ⟨hrow, hr1, hcol, hgap⟩ := eligible_props hp
  obtain ⟨μ₀, -, e₀⟩ := toD_rowPt hl (hrow 0).1 (hrow 0).2
  obtain ⟨μ₁, -, e₁⟩ := toD_rowPt hl (hrow 1).1 (hrow 1).2
  obtain ⟨μ₂, -, e₂⟩ := toD_rowPt hl (hrow 2).1 (hrow 2).2
  obtain ⟨ν, -, eν⟩ := toD_rowPt hm hr1 hcol
  show Coupling (toD l (rowPt l (p.a 0) (p.b 0))) (toD l (rowPt l (p.a 1) (p.b 1)))
      (toD m (rowPt m p.r₁ p.r₂)) 1 ∧ Coupling (toD l (rowPt l (p.a 0) (p.b 0)))
      (toD l (rowPt l (p.a 2) (p.b 2))) (toD m (rowPt m p.r₁ p.r₂)) 2
  rw [e₀, e₁, e₂, eν]
  exact ⟨coupling_smul (hgap 1) rfl, coupling_smul (hgap 2) rfl⟩

theorem lift_injOn {l m : ℚ} (hl : 1 < l) (hm : 1 < m) : Set.InjOn (lift l m) (eligible l m) := by
  intro p hp q hq h
  obtain ⟨hrow, hr1, hcol, -⟩ := eligible_props hp
  obtain ⟨hrow', hr1', hcol', -⟩ := eligible_props hq
  simp only [lift, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have k0 := rowPt_inj hl (hrow 0).1 (hrow 0).2 (hrow' 0).1 (hrow' 0).2 h0
  have k1 := rowPt_inj hl (hrow 1).1 (hrow 1).2 (hrow' 1).1 (hrow' 1).2 h1
  have k2 := rowPt_inj hl (hrow 2).1 (hrow 2).2 (hrow' 2).1 (hrow' 2).2 h2
  have k3 := rowPt_inj hm hr1 hcol hr1' hcol' h3
  ext i
  · fin_cases i
    exacts [k0.1, k1.1, k2.1]
  · fin_cases i
    exacts [k0.2, k1.2, k2.2]
  · exact k3.1
  · exact k3.2

/-- **Open input 1: Mordell–Lang for `V ⊆ A`.** For `l, m > 1` the curves `E_l` and `E_m`
are smooth, so `A = E_l³ × E_m` is an abelian fourfold over `ℚ`. Faltings (1991, 1994) proves
that the rational points of a closed subvariety `X` of an abelian variety form a finite union of
translates `γ + B(ℚ)` of abelian subvarieties `B` with `γ + B ⊆ X`. Applied to `X = V` this gives
the statement below, with `H = B(ℚ)`. This is a known theorem whose proof needs abelian varieties,
which Mathlib does not have. Mathlib also lacks Mordell–Weil, Faltings and Mordell–Lang. -/
def MordellLangInput (l m : ℚ) : Prop :=
  ∃ (n : ℕ) (γ : Fin n → Amb l m) (H : Fin n → AddSubgroup (Amb l m)),
    (∀ k, ∀ h ∈ H k, γ k + h ∈ W l m) ∧ ∀ w ∈ W l m, ∃ k, w - γ k ∈ H k

/-- **Open input 2: no infinite coset in `V(ℚ)` meets a positive grid.** The written derivation
from `three_point_twist_review.md` is not checked in Lean. Suppose the coset is infinite.

* The Zariski closure `G` of `H` is a positive-dimensional algebraic subgroup of `A`.
* `V` is closed, so `γ + G ⊆ V`. The lifted grid `q` lies in `γ + G`, so `q + G° ⊆ V`.
* An abelian subvariety of a product of elliptic curves contains an elliptic curve, so `V`
  contains an elliptic curve through `q`.
* Near `q`, `V` is the grid variety. The curve therefore carries a nonconstant family of grids with
  both ratios fixed.
* The genus-one obstruction of the review (section 'Check of the genus-one obstruction') rules
  out such a family. -/
def GridCosetObstruction (l m : ℚ) : Prop :=
  ∀ (γ : Amb l m) (H : AddSubgroup (Amb l m)), (∀ h ∈ H, γ + h ∈ W l m) →
    (∃ p ∈ eligible l m, lift l m p - γ ∈ H) → (H : Set (Amb l m)).Finite

/-- The two geometric inputs give finitely many eligible chart points for one pair of ratios. -/
theorem eligible_finite_of_inputs {l m : ℚ} (hl : 1 < l) (hm : 1 < m)
    (hML : MordellLangInput l m) (hObs : GridCosetObstruction l m) :
    (eligible l m).Finite := by
  obtain ⟨n, γ, H, hsub, hcover⟩ := hML
  let piece (k : Fin n) : Set (Amb l m) :=
    {w | w - γ k ∈ H k ∧ ∃ p ∈ eligible l m, lift l m p - γ k ∈ H k}
  have hpiece (k : Fin n) : (piece k).Finite := by
    by_cases hk : ∃ p ∈ eligible l m, lift l m p - γ k ∈ H k
    · have hH := hObs (γ k) (H k) (hsub k) hk
      refine (hH.image (γ k + ·)).subset fun w hw => ⟨w - γ k, hw.1, by simp⟩
    · exact Set.finite_empty.subset fun w hw => hk hw.2
  have himage : lift l m '' eligible l m ⊆ ⋃ k, piece k := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨k, hk⟩ := hcover _ (lift_mem_W hl hm hp)
    exact Set.mem_iUnion.mpr ⟨k, hk, p, hp, hk⟩
  exact Set.Finite.of_finite_image ((Set.finite_iUnion hpiece).subset himage)
    (lift_injOn hl hm)

/-- `FixedTwoRatiosFinite` follows from the two geometric inputs for every pair of ratios. -/
theorem fixedTwoRatiosFinite_of_inputs
    (h : ∀ l m : ℚ, 1 < l → 1 < m → MordellLangInput l m ∧ GridCosetObstruction l m) :
    FixedTwoRatiosFinite :=
  fixedTwoRatiosFinite_iff.mpr fun l m hl hm =>
    eligible_finite_of_inputs hl hm (h l m hl hm).1 (h l m hl hm).2

#print axioms rows_and_column_onCubic
#print axioms chart_eqns
#print axioms bijOn_chart
#print axioms invOn
#print axioms fixedTwoRatiosFinite_iff
#print axioms toD_onCubic
#print axioms phi_psiV_x
#print axioms phi_psiV_y
#print axioms psiV_ne_zero
#print axioms toD_rowPt
#print axioms lift_mem_W
#print axioms lift_injOn
#print axioms eligible_finite_of_inputs
#print axioms fixedTwoRatiosFinite_of_inputs

end OMA.SemiMagicCubes.FixedRatioChart
