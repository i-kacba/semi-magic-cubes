import Mathlib

/-! Four residual cube constraints on the five-anchor additive chart. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityTubes

open Set MeasureTheory
open scoped BigOperators ENNReal

abbrev Chart := Fin 5 → ℝ

/-- Anchor order is the base, the two nonbase row anchors, then the column anchors. -/
def pack (v : Chart) : Chart :=
  ![v 0, v 1, v 1 + v 3 - v 0, v 1 + v 4 - v 0, v 2 + v 3 - v 0]

/-- Fibre coordinates are the two free anchors and the first three residual values. -/
def unpack (v : Chart) : Chart :=
  ![v 0, v 1, v 1 + v 4 - v 2, v 0 - v 1 + v 2, v 0 - v 1 + v 3]

theorem unpack_pack (v : Chart) : unpack (pack v) = v := by
  funext i
  fin_cases i <;> simp [pack, unpack]
  all_goals ring

theorem pack_unpack (v : Chart) : pack (unpack v) = v := by
  funext i
  fin_cases i <;> simp [pack, unpack] <;> ring

def chartMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     -1, 1, 0, 1, 0;
     -1, 1, 0, 0, 1;
     -1, 0, 1, 1, 0]

theorem pack_matrix (v : Chart) : chartMatrix.mulVec v = pack v := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, chartMatrix, pack, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 1600000 in
theorem chart_det : chartMatrix.det = 1 := by
  have expand {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
      (first : M 0 0 = 1) (tail : ∀ j : Fin n, M 0 j.succ = 0) :
      M.det = (M.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [first, tail]
  rw [expand chartMatrix rfl (by intro j; fin_cases j <;> rfl)]
  let M : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1; 0, 1, 1, 0]
  change M.det = 1
  rw [expand M rfl (by intro j; fin_cases j <;> rfl)]
  change (!![0, 1, 0; 0, 0, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ).det = 1
  norm_num [Matrix.det_fin_three]
  change (1 : ℝ) * 1 = 1
  simp

/-- The nine additive values in row-major order. -/
def cells (v : Chart) : Fin 9 → ℝ :=
  ![v 0, v 0 - v 1 + v 2, v 0 - v 1 + v 3,
    v 1, v 2, v 3,
    v 1 + v 4 - v 2, v 4, v 3 + v 4 - v 2]

theorem fourth_residual (v : Chart) :
    cells v 8 = cells v 5 + cells v 7 - cells v 4 := by
  simp [cells]

theorem exact_integer_labels {h x y z : ℝ} (hh : h ≤ 1/4) {X Y Z W : ℤ}
    (hx : |x - X| < h) (hy : |y - Y| < h) (hz : |z - Z| < h)
    (hw : |y + z - x - W| < h) : X + W = Y + Z := by
  rw [abs_lt] at hx hy hz hw
  have hlo : (-1 : ℝ) < ((X + W - Y - Z : ℤ) : ℝ) := by
    push_cast
    linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2, hw.1, hw.2]
  have hhi : ((X + W - Y - Z : ℤ) : ℝ) < 1 := by
    push_cast
    linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2, hw.1, hw.2]
  have lo : (-1 : ℤ) < X + W - Y - Z := by exact_mod_cast hlo
  have hi : X + W - Y - Z < (1 : ℤ) := by exact_mod_cast hhi
  omega

theorem unique_integer_label {h x : ℝ} (hh : h ≤ 1/4) {X Y : ℤ}
    (hx : |x - X| < h) (hy : |x - Y| < h) : X = Y := by
  rw [abs_lt] at hx hy
  have hlo : (-1 : ℝ) < ((X - Y : ℤ) : ℝ) := by
    push_cast
    linarith [hx.1, hx.2, hy.1, hy.2]
  have hhi : ((X - Y : ℤ) : ℝ) < 1 := by
    push_cast
    linarith [hx.1, hx.2, hy.1, hy.2]
  have lo : (-1 : ℤ) < X - Y := by exact_mod_cast hlo
  have hi : X - Y < (1 : ℤ) := by exact_mod_cast hhi
  omega

theorem normal_box {h x y z : ℝ}
    (hx : x ∈ Ico 0 (h/4)) (hy : y ∈ Ico (h/4) (h/2))
    (hz : z ∈ Ico (h/4) (h/2)) :
    |x| < h ∧ |y| < h ∧ |z| < h ∧ 0 < y + z - x ∧ y + z - x < h := by
  obtain ⟨lx, ux⟩ := hx
  obtain ⟨ly, uy⟩ := hy
  obtain ⟨lz, uz⟩ := hz
  simp only [abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem box_volume (l u : Chart) (h : ∀ i, l i ≤ u i) :
    volume (Set.pi univ fun i => Ico (l i) (u i)) =
      ENNReal.ofReal (∏ i, (u i - l i)) := by
  rw [Real.volume_pi_Ico, ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.mpr (h i)]

def actualBox (L h : ℝ) : Set Chart :=
  Set.pi univ fun i => Ico ((![0, 0, 0, h/4, h/4] : Chart) i)
    ((![L, L, h/4, h/2, h/2] : Chart) i)

theorem actual_box_volume {L h : ℝ} (l0 : 0 ≤ L) (h0 : 0 ≤ h) :
    volume (actualBox L h) = ENNReal.ofReal (L^2 * h^3 / 64) := by
  rw [actualBox, box_volume]
  · congr 1
    simp [Fin.prod_univ_succ]
    ring
  · intro i
    fin_cases i <;> simp <;> linarith

theorem actual_box_error {L h : ℝ} {e : Chart} (he : e ∈ actualBox L h)
    (i : Fin 9) : -(L+h) < cells e i ∧ cells e i < L+h := by
  have A : e 0 ∈ Ico 0 L := he 0 (mem_univ _)
  have B : e 1 ∈ Ico 0 L := he 1 (mem_univ _)
  have X : e 2 ∈ Ico 0 (h/4) := he 2 (mem_univ _)
  have Y : e 3 ∈ Ico (h/4) (h/2) := he 3 (mem_univ _)
  have Z : e 4 ∈ Ico (h/4) (h/2) := he 4 (mem_univ _)
  obtain ⟨a0, a1⟩ := A
  obtain ⟨b0, b1⟩ := B
  obtain ⟨x0, x1⟩ := X
  obtain ⟨y0, y1⟩ := Y
  obtain ⟨z0, z1⟩ := Z
  fin_cases i <;> simp [cells] <;> constructor <;> linarith

theorem cells_add (v e : Chart) (i : Fin 9) :
    cells (v + e) i = cells v i + cells e i := by
  fin_cases i <;> simp [cells] <;> ring

theorem cube_spacing {A m n : ℝ} (a : 0 ≤ A) (am : A ≤ m) (mn : m+1 ≤ n) :
    3*A^2 ≤ n^3 - m^3 := by
  have m0 : 0 ≤ m := a.trans am
  have H := pow_le_pow_left₀ (by linarith : 0 ≤ m+1) mn 3
  nlinarith [mul_nonneg (sub_nonneg.mpr am) (show 0 ≤ m+A by linarith)]

theorem one_sided_free_disjoint {a b L M D : ℝ} (gap : a + D ≤ b) (hL : L ≤ D) :
    Disjoint (Ico a (a+L)) (Ico b (b+M)) := by
  rw [Set.disjoint_left]
  intro t ht ht'
  linarith [ht.2, ht'.1]

/-- Exact residual cube rectangle, without any requirement on the free anchors. -/
theorem residual_cube_identity (n : ℝ) :
    (1*n)^3 + (12*n)^3 = (9*n)^3 + (10*n)^3 := by ring

def interiorBox (u h : ℝ) : Set Chart :=
  Set.pi univ fun i => Ico ((![u/4, u/2, u-h/4, 729*u-h/4, 1000*u-h/4] : Chart) i)
    ((![5*u/16, 9*u/16, u+h/4, 729*u+h/4, 1000*u+h/4] : Chart) i)

theorem interior_box_volume {u h : ℝ} (u0 : 0 ≤ u) (h0 : 0 ≤ h) :
    volume (interiorBox u h) = ENNReal.ofReal (u^2 * h^3 / 2048) := by
  rw [interiorBox, box_volume]
  · congr 1
    simp [Fin.prod_univ_succ]
    ring
  · intro i
    fin_cases i <;> simp <;> linarith

theorem interior_box_geometry {u h : ℝ} {v : Chart} (u1 : 1 ≤ u) (hh : h ≤ 1/4)
    (hv : v ∈ interiorBox u h) :
    u/4 ≤ cells v 0 ∧
      cells v 0 < cells v 3 ∧ cells v 3 < cells v 1 ∧
      cells v 1 < cells v 4 ∧ cells v 4 < cells v 2 ∧
      cells v 2 < cells v 5 ∧ cells v 5 < cells v 6 ∧
      cells v 6 < cells v 7 ∧ cells v 7 < cells v 8 ∧
      |cells v 4 - u| ≤ h/4 ∧ |cells v 5 - 729*u| ≤ h/4 ∧
      |cells v 7 - 1000*u| ≤ h/4 ∧ |cells v 8 - 1728*u| ≤ 3*h/4 := by
  have A : v 0 ∈ Ico (u/4) (5*u/16) := hv 0 (mem_univ _)
  have B : v 1 ∈ Ico (u/2) (9*u/16) := hv 1 (mem_univ _)
  have X : v 2 ∈ Ico (u-h/4) (u+h/4) := hv 2 (mem_univ _)
  have Y : v 3 ∈ Ico (729*u-h/4) (729*u+h/4) := hv 3 (mem_univ _)
  have Z : v 4 ∈ Ico (1000*u-h/4) (1000*u+h/4) := hv 4 (mem_univ _)
  obtain ⟨a0, a1⟩ := A
  obtain ⟨b0, b1⟩ := B
  obtain ⟨x0, x1⟩ := X
  obtain ⟨y0, y1⟩ := Y
  obtain ⟨z0, z1⟩ := Z
  simp [cells, abs_le]
  exact ⟨a0, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

theorem interior_shell {H n w h : ℝ} (H1 : 144 ≤ H) (lo : H/9 ≤ n) (hi : n ≤ H/8)
    (hh : h ≤ 1/4) (hw : |w - 1728*n^3| ≤ 3*h/4) :
    H^3 ≤ w ∧ w < 8*H^3 ∧ H^3/2916 ≤ n^3/4 := by
  have nl := pow_le_pow_left₀ (by linarith : 0 ≤ H/9) lo 3
  have nh := pow_le_pow_left₀ (by linarith : 0 ≤ n) hi 3
  have Hb := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
    (by linarith : 1 ≤ H) 3
  rw [abs_le] at hw
  constructor
  · nlinarith [hw.1, hw.2]
  · constructor <;> nlinarith [hw.1, hw.2]

/-- The three conditional tests for exact integer free anchors. -/
theorem remaining_anchors (v : Chart) :
    cells v 6 = v 1 + v 4 - v 2 ∧
      cells v 1 = v 0 - v 1 + v 2 ∧
      cells v 2 = v 0 - v 1 + v 3 := by
  simp [cells]

/-- Once anchor rounding moves each value by at most t, strictly subunit total
error certifies the exact residual label after rounding. -/
theorem snap_residual_label {a b d X₀ h t : ℝ} {A B D X : ℤ}
    (ha : |a - A| ≤ t) (hb : |b - B| ≤ t) (hd : |d - D| ≤ t)
    (hx : |b + d - a - X₀| < h) (center : X₀ = X) (small : h + 3*t ≤ 1) :
    B + D - A = X := by
  rw [center, abs_lt] at hx
  rw [abs_le] at ha hb hd
  have hlo : (-1 : ℝ) < ((B + D - A - X : ℤ) : ℝ) := by
    push_cast
    linarith [ha.1, ha.2, hb.1, hb.2, hd.1, hd.2, hx.1]
  have hhi : ((B + D - A - X : ℤ) : ℝ) < 1 := by
    push_cast
    linarith [ha.1, ha.2, hb.1, hb.2, hd.1, hd.2, hx.2]
  have lo : (-1 : ℤ) < B + D - A - X := by exact_mod_cast hlo
  have hi : B + D - A - X < (1 : ℤ) := by exact_mod_cast hhi
  omega

theorem bad_free_anchor_centers (A B n : ℤ) (ha : (A : ZMod 7) = 1)
    (hb : (B : ZMod 7) = -1) (hn : (n : ZMod 7) = 0) :
    ¬ ∃ D : ℤ, D^3 = A^3 - B^3 + n^3 := by
  have obstruction : ¬ ∃ r : ZMod 7, r^3 = 2 := by decide +kernel
  rintro ⟨D, hD⟩
  apply obstruction
  refine ⟨D, ?_⟩
  have e := congrArg (Int.castRingHom (ZMod 7)) hD
  simp only [map_add, map_sub, map_pow] at e
  change (D : ZMod 7)^3 = (A : ZMod 7)^3 - (B : ZMod 7)^3 + (n : ZMod 7)^3 at e
  rw [ha, hb, hn] at e
  exact e.trans (by ring)

#print axioms unpack_pack
#print axioms pack_unpack
#print axioms pack_matrix
#print axioms chart_det
#print axioms fourth_residual
#print axioms exact_integer_labels
#print axioms unique_integer_label
#print axioms normal_box
#print axioms actual_box_volume
#print axioms actual_box_error
#print axioms cells_add
#print axioms cube_spacing
#print axioms one_sided_free_disjoint
#print axioms residual_cube_identity
#print axioms interior_box_volume
#print axioms interior_box_geometry
#print axioms interior_shell
#print axioms remaining_anchors
#print axioms snap_residual_label
#print axioms bad_free_anchor_centers

end OMA.SemiMagicCubes.WholeSquareRarityTubes
