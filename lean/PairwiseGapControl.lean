import CubeProgressions

/-!
# Controls for pairwise cube-difference tests

Two additive `3 × 3` arrays of nine distinct positive integers, in which **every** nonzero
difference of two cells, taken alone, is a difference of two positive rational cubes. Each
`CubeDiff` witness is explicit; the endpoints differ from pair to pair while the array shares
its two axes.

* `cell`: `13 (1 + a i + b j)` with `a = (0, 1, 2)`, `b = (0, 7, 14)` (`pairwise_control`).
* `cell2`: `133 (1 + a i + b j)` with `a = (0, 1, 15)`, `b = (0, 5, 11)`
  (`pairwise_control2`). No row or column is an arithmetic progression.

So no test that checks the 24 gap classes separately for being differences of positive rational
cubes, together with linear positivity and order, can exclude these arrays. Both fall to a
three-cell test instead: each contains three cells in arithmetic progression (`cell2_ap`), and
three distinct positive rational cubes are never in arithmetic progression. That is Euler's
theorem, `noCubesInAP`, taken from `CubeProgressions.rational_cube_progression`
(`no_cube_column`, `no_cube_grid2`).
-/

namespace OMA.SemiMagicCubes.PairwiseGapControl

/-- `D` is a difference of two positive rational cubes. -/
def CubeDiff (D : ℚ) : Prop := ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ y ^ 3 - x ^ 3 = D

/-- The control array `13 (1 + a i + b j)`, `a = (0, 1, 2)`, `b = (0, 7, 14)`. -/
def cell (i j : Fin 3) : ℕ := 13 * (1 + ![0, 1, 2] i + ![0, 7, 14] j)

theorem cell_additive : ∀ i j, cell i j + cell 0 0 = cell i 0 + cell 0 j := by decide

theorem cell_pos : ∀ i j, 0 < cell i j := by decide

theorem cell_injective : ∀ i j k l, cell i j = cell k l → i = k ∧ j = l := by decide

/-- The twelve values `13 m` taken by the positive cell differences. -/
def diffs : List ℕ := [13, 26, 65, 78, 91, 104, 117, 156, 169, 182, 195, 208]

theorem cell_diff_mem : ∀ i j k l, cell k l < cell i j → cell i j - cell k l ∈ diffs := by
  decide

/-- Explicit witnesses `y³ − x³ = D` for the twelve differences. -/
theorem diffs_cubeDiff : ∀ D ∈ diffs, CubeDiff (D : ℚ) := by
  intro D hD
  simp only [diffs, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1388 / 1005, 2513 / 1005, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43 / 21, 88 / 21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18248754676463 / 224149507250340, 957716546692463 / 224149507250340,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 6, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2776 / 1005, 5026 / 1005, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1223 / 471, 2627 / 471, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101 / 7, 103 / 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨54521 / 9366, 68561 / 9366, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, by norm_num, by norm_num, by norm_num⟩

/-- **Pairwise control.** Every positive difference of two cells of the additive array is a
difference of two positive rational cubes. -/
theorem pairwise_control :
    ∀ i j k l, (cell k l : ℚ) < cell i j → CubeDiff ((cell i j : ℚ) - cell k l) := by
  intro i j k l h
  have h' : cell k l < cell i j := by exact_mod_cast h
  have := diffs_cubeDiff _ (cell_diff_mem i j k l h')
  rwa [Nat.cast_sub h'.le] at this

/-- Rational cubes in arithmetic progression are trivial. -/
def NoCubesInAP : Prop := ∀ x y z : ℚ, x ^ 3 + z ^ 3 = 2 * y ^ 3 → x ^ 3 = y ^ 3 ∨ x = -z

/-- Euler's theorem, from `CubeProgressions.rational_cube_progression`. -/
theorem noCubesInAP : NoCubesInAP := by
  intro x y z h
  rcases CubeProgressions.rational_cube_progression.mp h with ⟨e, _⟩ | ⟨_, e⟩
  · exact Or.inl (congrArg (fun r : ℚ => r ^ 3) e)
  · exact Or.inr e

/-- No positive affine image `t + s · cell` of the control (`s ≠ 0`) has a column of three
rational cubes. In particular none is a rational cube grid. -/
theorem no_cube_column (s t : ℚ) (hs : s ≠ 0)
    (hpos : ∀ i, 0 < t + s * cell i 0) (r : Fin 3 → ℚ) (hr : ∀ i, r i ^ 3 = t + s * cell i 0) :
    False := by
  have c0 : cell 0 0 = 13 := by decide
  have c1 : cell 1 0 = 26 := by decide
  have c2 : cell 2 0 = 39 := by decide
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  have p1 := hpos 1
  rw [c0] at h0
  rw [c1] at h1 p1
  rw [c2] at h2
  push_cast at h0 h1 h2 p1
  rcases noCubesInAP (r 0) (r 1) (r 2) (by rw [h0, h1, h2]; ring) with h | h
  · apply hs
    have : s * 13 = 0 := by linarith
    simpa using this
  · have : r 0 ^ 3 = -r 2 ^ 3 := by rw [h]; ring
    rw [h0, h2] at this
    linarith

/-! ## A control with non-arithmetic axes -/

/-- The second control `133 (1 + a i + b j)`, `a = (0, 1, 15)`, `b = (0, 5, 11)`. No row or
column is an arithmetic progression. -/
def cell2 (i j : Fin 3) : ℕ := 133 * (1 + ![0, 1, 15] i + ![0, 5, 11] j)

theorem cell2_additive : ∀ i j, cell2 i j + cell2 0 0 = cell2 i 0 + cell2 0 j := by decide

theorem cell2_pos : ∀ i j, 0 < cell2 i j := by decide

theorem cell2_injective : ∀ i j k l, cell2 i j = cell2 k l → i = k ∧ j = l := by decide

/-- The eighteen positive cell differences of `cell2`. -/
def diffs2 : List ℕ := [133, 399, 532, 665, 798, 931, 1064, 1197, 1330, 1463, 1596, 1862, 1995, 2527, 2660, 2793, 3325, 3458]

theorem cell2_diff_mem : ∀ i j k l, cell2 k l < cell2 i j → cell2 i j - cell2 k l ∈ diffs2 := by
  decide

theorem diffs2_cubeDiff : ∀ D ∈ diffs2, CubeDiff (D : ℚ) := by
  intro D hD
  simp only [diffs2, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨172 / 39, 235 / 39, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨527 / 39, 554 / 39, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨344903 / 29910, 380903 / 29910, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4229 / 1209, 11411 / 1209, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521 / 93, 962 / 93, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨344 / 39, 470 / 39, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨44284404545 / 1171499433, 44680652936 / 1171499433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8751869607902903 / 531822130101210, 9692005286930903 / 531822130101210, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9 / 2, 25 / 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨80192290500092655359 / 803306961756388788, 80245859177436402239 / 803306961756388788, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3090932 / 99231, 3174785 / 99231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨318403 / 396162, 5489443 / 396162, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16 / 3, 43 / 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1643 / 222, 3443 / 222, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 25, by norm_num, by norm_num, by norm_num⟩

/-- **Second pairwise control.** -/
theorem pairwise_control2 :
    ∀ i j k l, (cell2 k l : ℚ) < cell2 i j → CubeDiff ((cell2 i j : ℚ) - cell2 k l) := by
  intro i j k l h
  have h' : cell2 k l < cell2 i j := by exact_mod_cast h
  have := diffs2_cubeDiff _ (cell2_diff_mem i j k l h')
  rwa [Nat.cast_sub h'.le] at this

/-! ## Where the controls fail: three cells in arithmetic progression -/

/-- Three positive values in arithmetic progression, not all equal, are not all rational cubes,
by Euler's theorem. -/
theorem no_cubes_ap {u v w : ℚ} (hap : u + w = 2 * v) (hne : u ≠ v)
    (hv : 0 < v) {x y z : ℚ} (hx : x ^ 3 = u) (hy : y ^ 3 = v) (hz : z ^ 3 = w) : False := by
  rcases noCubesInAP x y z (by rw [hx, hy, hz, hap]) with h | h
  · exact hne (by rw [← hx, ← hy, h])
  · have : x ^ 3 = -z ^ 3 := by rw [h]; ring
    rw [hx, hz] at this
    linarith

/-- The cells `(0,0), (1,1), (1,2)` of `cell2` are `133, 931, 1729`, an arithmetic progression. -/
theorem cell2_ap : cell2 0 0 + cell2 1 2 = 2 * cell2 1 1 ∧ cell2 0 0 ≠ cell2 1 1 := by decide

/-- No positive affine image `t + s · cell2` (`s ≠ 0`) is a rational cube grid. -/
theorem no_cube_grid2 (s t : ℚ) (hs : s ≠ 0)
    (hpos : ∀ i j, 0 < t + s * cell2 i j) (r : Fin 3 → Fin 3 → ℚ)
    (hr : ∀ i j, r i j ^ 3 = t + s * cell2 i j) : False := by
  obtain ⟨hap, hne⟩ := cell2_ap
  have hap' : (cell2 0 0 : ℚ) + cell2 1 2 = 2 * cell2 1 1 := by exact_mod_cast hap
  have hne' : (cell2 0 0 : ℚ) ≠ cell2 1 1 := by exact_mod_cast hne
  refine no_cubes_ap (u := t + s * cell2 0 0) (v := t + s * cell2 1 1)
    (w := t + s * cell2 1 2) (by linear_combination s * hap') ?_ (hpos 1 1) (hr 0 0) (hr 1 1)
    (hr 1 2)
  intro h
  apply hne'
  have : s * cell2 0 0 = s * cell2 1 1 := by linarith
  exact mul_left_cancel₀ hs this

/-- Kacper's second example has the axial gap `1`, which is not a difference of positive
rational cubes (Fermat for exponent 3, from Mathlib). -/
theorem not_cubeDiff_one : ¬ CubeDiff 1 := by
  rintro ⟨x, y, hx, hy, h⟩
  have flt := fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree
  exact flt x 1 y hx.ne' one_ne_zero hy.ne' (by linear_combination -h)

end OMA.SemiMagicCubes.PairwiseGapControl

#print axioms OMA.SemiMagicCubes.PairwiseGapControl.cell_additive
#print axioms OMA.SemiMagicCubes.PairwiseGapControl.cell_injective
#print axioms OMA.SemiMagicCubes.PairwiseGapControl.cell_diff_mem
#print axioms OMA.SemiMagicCubes.PairwiseGapControl.pairwise_control
#print axioms OMA.SemiMagicCubes.PairwiseGapControl.pairwise_control2
#print axioms OMA.SemiMagicCubes.PairwiseGapControl.noCubesInAP
#print axioms OMA.SemiMagicCubes.PairwiseGapControl.no_cube_column
#print axioms OMA.SemiMagicCubes.PairwiseGapControl.no_cube_grid2
#print axioms OMA.SemiMagicCubes.PairwiseGapControl.not_cubeDiff_one
