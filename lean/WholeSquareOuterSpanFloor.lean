import WholeSquareMixedResidualHeight
import WholeSquareMixedDivisors

/-! A six-gap lower bound and a conditional height cutoff from the outer spans. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSpanFloor

open ResearchClaims WholeSquareMixedResidualHeight

def verticalSpan (g : Grid ℤ) : ℤ := g 2 0 ^ 3 - g 0 0 ^ 3

def horizontalSpan (g : Grid ℤ) : ℤ := g 0 2 ^ 3 - g 0 0 ^ 3

def maxSpan (g : Grid ℤ) : ℤ := max (verticalSpan g) (horizontalSpan g)

def minSpan (g : Grid ℤ) : ℤ := min (verticalSpan g) (horizontalSpan g)

theorem minSpan_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < minSpan g :=
  lt_min (ResidualGapProduct.gap_pos hg 1).1 (ResidualGapProduct.gap_pos hg 1).2

theorem minSpan_le_maxSpan (g : Grid ℤ) : minSpan g ≤ maxSpan g :=
  (min_le_left _ _).trans (le_max_left _ _)

theorem span_sum {g : Grid ℤ} (hg : SortedRootGrid g) :
    g 2 2 ^ 3 - g 0 0 ^ 3 = verticalSpan g + horizontalSpan g := by
  unfold verticalSpan horizontalSpan
  linarith only [hg.2.2.2.2 2 2]

private theorem axis_floor (f : Grid ℤ) {H : ℤ} (hp : 0 < H)
    (h₀ : H ≤ SixGaps.gap f 0) (h₂ : H ≤ SixGaps.gap f 2) :
    H * (SixGaps.gap f 1)^2 ≤ 2 * ∏ s, SixGaps.gap f s := by
  let x := SixGaps.gap f 0
  let y := SixGaps.gap f 2
  have sum : SixGaps.gap f 1 = x + y := by
    change f 2 0 ^ 3 - f 0 0 ^ 3 = (f 1 0 ^ 3 - f 0 0 ^ 3) + (f 2 0 ^ 3 - f 1 0 ^ 3)
    ring
  have xp : 0 ≤ x := hp.le.trans h₀
  have yp : 0 ≤ y := hp.le.trans h₂
  have product : H * (x+y) ≤ 2*x*y := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₀) yp, mul_nonneg (sub_nonneg.mpr h₂) xp]
  rw [Fin.prod_univ_three, sum]
  change H*(x+y)^2 ≤ 2*(x*(x+y)*y)
  calc
    _ = (H*(x+y))*(x+y) := by ring
    _ ≤ (2*x*y)*(x+y) := mul_le_mul_of_nonneg_right product (add_nonneg xp yp)
    _ = _ := by ring

/-- The two outer spans improve the lower bound from the common adjacent-gap floor. -/
theorem gap_product_floor {g : Grid ℤ} (hg : SortedRootGrid g) :
    (minGap g)^2 * (verticalSpan g)^2 * (horizontalSpan g)^2 ≤ 4 * SixGaps.gapProduct g := by
  have hp := minGap_pos hg
  have v : minGap g ≤ min (SixGaps.gap g 0) (SixGaps.gap g 2) := min_le_left _ _
  have h : minGap g ≤ min (SixGaps.gap (SixGaps.transpose g) 0)
      (SixGaps.gap (SixGaps.transpose g) 2) := min_le_right _ _
  have vFloor := axis_floor g hp (v.trans (min_le_left _ _)) (v.trans (min_le_right _ _))
  have hFloor := axis_floor (SixGaps.transpose g) hp
    (h.trans (min_le_left _ _)) (h.trans (min_le_right _ _))
  change minGap g * (verticalSpan g)^2 ≤ _ at vFloor
  change minGap g * (horizontalSpan g)^2 ≤ _ at hFloor
  calc
    _ = (minGap g * (verticalSpan g)^2) * (minGap g * (horizontalSpan g)^2) := by ring
    _ ≤ (2 * ∏ s, SixGaps.gap g s) * (2 * ∏ s, SixGaps.gap (SixGaps.transpose g) s) :=
      mul_le_mul vFloor hFloor (by positivity)
        ((by positivity : 0 ≤ minGap g * (verticalSpan g)^2).trans vFloor)
    _ = _ := by rw [SixGaps.gapProduct]; ring

private theorem ordered_floor {g : Grid ℤ} (hg : SortedRootGrid g) :
    (minGap g)^2 * (maxSpan g)^2 * (minSpan g)^2 ≤ 4 * SixGaps.gapProduct g := by
  unfold maxSpan minSpan
  rcases le_total (verticalSpan g) (horizontalSpan g) with h | h
  · rw [max_eq_right h, min_eq_left h, mul_right_comm]
    exact gap_product_floor hg
  · rw [max_eq_left h, min_eq_right h]
    exact gap_product_floor hg

private theorem aspect_floor {g : Grid ℤ} (hg : SortedRootGrid g) {Y : ℤ}
    (aspect : 2^12 * (SixGaps.gapProduct g)^4 * (maxSpan g)^18 ≤ Y^18 * (minSpan g)^18) :
    16 * (minGap g)^8 * (maxSpan g)^16 ≤ Y^18 := by
  let H := minGap g
  let M := maxSpan g
  let m := minSpan g
  let Δ := SixGaps.gapProduct g
  have hm : 0 < m := minSpan_pos hg
  have hH : 0 < H := minGap_pos hg
  have fourth := pow_le_pow_left₀ (by positivity : 0 ≤ H^2*M^2*m^2) (ordered_floor hg) 4
  have shape : m^18 ≤ M^10*m^8 := by
    rw [show (18 : ℕ) = 10 + 8 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le (minSpan_le_maxSpan g) 10) (by positivity)
  apply (mul_le_mul_iff_left₀ (pow_pos hm 18)).mp
  calc
    (16*H^8*M^16)*m^18 ≤ (16*H^8*M^16)*(M^10*m^8) :=
      mul_le_mul_of_nonneg_left shape (by positivity)
    _ = (16*(H^2*M^2*m^2)^4)*M^18 := by ring
    _ ≤ (16*(4*Δ)^4)*M^18 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fourth (by decide)) (by positivity)
    _ = 2^12*Δ^4*M^18 := by ring
    _ ≤ Y^18*m^18 := aspect

/-- The aspect-sensitive inequality already implies the baseline lower bound. -/
theorem baseline {g : Grid ℤ} (hg : SortedRootGrid g) {Y : ℤ}
    (aspect : 2^12 * (SixGaps.gapProduct g)^4 * (maxSpan g)^18 ≤ Y^18 * (minSpan g)^18) :
    2^12 * (SixGaps.gapProduct g)^4 ≤ Y^18 := by
  have hm := minSpan_pos hg
  have hM := hm.trans_le (minSpan_le_maxSpan g)
  apply (mul_le_mul_iff_left₀ (pow_pos hM 18)).mp
  exact aspect.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hm.le (minSpan_le_maxSpan g) 18) (by positivity))

private theorem deep_height {g : Grid ℤ} (hg : SortedRootGrid g) {Y : ℤ}
    (deep : 2 * g 0 0 ≤ g 2 2)
    (floor : 16 * (minGap g)^8 * (maxSpan g)^16 ≤ Y^18) :
    (g 2 2)^176 < Y^54 := by
  let a := g 0 0
  let Z := g 2 2
  let M := maxSpan g
  let H := minGap g
  have hp : 0 < Z := hg.2.1 2 2
  have hH : 0 < H := minGap_pos hg
  have hM : 0 < M := (minSpan_pos hg).trans_le (minSpan_le_maxSpan g)
  have acube : 8*a^3 ≤ Z^3 := by
    simpa only [mul_pow, show (2 : ℤ)^3 = 8 by decide] using
      pow_le_pow_left₀ (by have := hg.2.1 0 0; positivity : 0 ≤ 2*a) deep 3
  have span : 7*Z^3 ≤ 16*M := by
    have v : verticalSpan g ≤ M := le_max_left _ _
    have h : horizontalSpan g ≤ M := le_max_right _ _
    have sum : Z^3-a^3 = verticalSpan g + horizontalSpan g := span_sum hg
    linarith only [acube, v, h, sum]
  obtain ⟨axis, height⟩ := WholeSquareSharpAxialGap.axial_bound hg (minGap_axial g)
  have gap8 : (600:ℤ)^8 * Z^32 < H^24 := by
    simpa only [mul_pow, ← pow_mul] using
      pow_lt_pow_left₀ (height.trans axis) (by positivity : 0 ≤ 600*Z^4) (by decide : 8 ≠ 0)
  have span48 : (7:ℤ)^48 * Z^144 ≤ 16^48 * M^48 := by
    simpa only [mul_pow, ← pow_mul] using
      pow_le_pow_left₀ (by positivity : 0 ≤ 7*Z^3) span 48
  have cube : (16*H^8*M^16)^3 ≤ Y^54 := by
    simpa only [← pow_mul] using
      pow_le_pow_left₀ (by positivity : 0 ≤ 16*H^8*M^16) floor 3
  apply (mul_lt_mul_iff_right₀ (by decide : (0:ℤ) < 16^48)).mp
  calc
    _ ≤ (2^12 * 600^8 * 7^48) * Z^176 :=
      mul_le_mul_of_nonneg_right (by norm_num : (16:ℤ)^48 ≤ 2^12 * 600^8 * 7^48) (by positivity)
    _ = (2^12 * (600^8 * Z^32)) * (7^48 * Z^144) := by ring
    _ ≤ (2^12 * (600^8 * Z^32)) * (16^48 * M^48) :=
      mul_le_mul_of_nonneg_left span48 (by positivity)
    _ < (2^12 * H^24) * (16^48 * M^48) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left gap8 (by decide)) (by positivity)
    _ = 16^48 * (16*H^8*M^16)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cube (by decide)

private theorem shallow_height {g : Grid ℤ} (hg : SortedRootGrid g) {Y : ℤ}
    (shallow : g 2 2 ≤ 2*g 0 0) (base : 2^12 * (SixGaps.gapProduct g)^4 ≤ Y^18) :
    (g 2 2)^176 < Y^54 := by
  let a := g 0 0
  let Z := g 2 2
  let Δ := SixGaps.gapProduct g
  have ha : 0 < a := hg.2.1 0 0
  have hz : 0 < Z := hg.2.1 2 2
  have minorFloor := (WholeSquareMixedDivisors.normalized_minor hg).2
  have deltaFloor : 2^10 * a^16 < Δ := by
    apply (mul_lt_mul_iff_right₀ (by decide : (0:ℤ) < 5)).mp
    calc
      _ = (5*2^10)*a^16 := by ring
      _ ≤ (243*36)*a^16 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (243*a^16)*36 := by ring
      _ ≤ (243*a^16)*WholeSquareMixedMinor.minor g :=
        mul_le_mul_of_nonneg_left minorFloor (by positivity)
      _ < _ := (WholeSquareMixedMinor.magnitude_int hg).1
  have fourth := pow_lt_pow_left₀ deltaFloor (by positivity : 0 ≤ 2^10*a^16) (by decide : 4 ≠ 0)
  have y18 : (2:ℤ)^52*a^64 < Y^18 := by
    calc
      _ = 2^12*(2^10*a^16)^4 := by ring
      _ < 2^12*Δ^4 := mul_lt_mul_of_pos_left fourth (by decide)
      _ ≤ _ := base
  have y54 : ((2:ℤ)^52*a^64)^3 < Y^54 := by
    simpa only [← pow_mul] using
      pow_lt_pow_left₀ y18 (by positivity : 0 ≤ 2^52*a^64) (by decide : 3 ≠ 0)
  have power : Z^192 ≤ (2* a)^192 := pow_le_pow_left₀ hz.le shallow 192
  have eight : (8:ℤ) ≤ Z := (by decide : (8:ℤ) ≤ 9).trans (WholeSquareSharpAxialGap.nine_le_largest hg)
  have scale : 2^36 ≤ Z^16 :=
    (by norm_num : (2:ℤ)^36 ≤ 8^16).trans (pow_le_pow_left₀ (by decide) eight 16)
  apply (mul_lt_mul_iff_right₀ (by decide : (0:ℤ) < 2^36)).mp
  calc
    _ ≤ Z^16*Z^176 := mul_le_mul_of_nonneg_right scale (by positivity)
    _ = Z^192 := by ring
    _ ≤ (2*a)^192 := power
    _ = 2^36*(2^52*a^64)^3 := by ring
    _ < _ := mul_lt_mul_of_pos_left y54 (by decide)

/-- A relaxed aspect inequality for an auxiliary integer gives a strict
lower bound in the largest root. -/
theorem height_lower {g : Grid ℤ} (hg : SortedRootGrid g) {Y : ℤ} (_hY : 0 < Y)
    (aspect : 2^12 * (SixGaps.gapProduct g)^4 * (maxSpan g)^18 ≤ Y^18 * (minSpan g)^18) :
    (g 2 2)^176 < Y^54 := by
  rcases le_total (2*g 0 0) (g 2 2) with deep | shallow
  · exact deep_height hg deep (aspect_floor hg aspect)
  · exact shallow_height hg shallow (baseline hg aspect)

/-- A cubic upper bound for the same auxiliary integer forces a height cutoff. -/
theorem height_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {Y C : ℤ} (hY : 0 < Y)
    (aspect : 2^12 * (SixGaps.gapProduct g)^4 * (maxSpan g)^18 ≤ Y^18 * (minSpan g)^18)
    (cap : Y ≤ C * (g 2 2)^3) : (g 2 2)^14 < C^54 := by
  let Z := g 2 2
  have hp : 0 < Z := hg.2.1 2 2
  apply (mul_lt_mul_iff_left₀ (pow_pos hp 162)).mp
  calc
    _ = Z^176 := by ring
    _ < Y^54 := height_lower hg hY aspect
    _ ≤ (C*Z^3)^54 := pow_le_pow_left₀ hY.le cap 54
    _ = _ := by ring

#print axioms minSpan_pos
#print axioms minSpan_le_maxSpan
#print axioms span_sum
#print axioms gap_product_floor
#print axioms baseline
#print axioms height_lower
#print axioms height_cutoff

end OMA.SemiMagicCubes.WholeSquareOuterSpanFloor
