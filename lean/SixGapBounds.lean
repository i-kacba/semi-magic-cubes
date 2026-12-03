import SixGapProduct
import SixGapSharpness
import SortedRootGrid
import RootDeterminantPositive
import RootDeterminantDivisibility
import RootDeterminantUpper

/-! The six axial cube gaps of a sorted solution to the upstream square problem. -/
namespace OMA.SemiMagicCubes.SixGapBounds

/-- The local controls and the universal bound use the same signed product. -/
theorem same_gap_product (g : SixGaps.Grid ℤ) :
    SixGapSharpness.gapProduct (fun i j => g i j^3) = SixGaps.gapProduct g := rfl

/-- Every solution to the exact event statement gives a sorted integer grid
with a strictly positive multiple of the six-gap divisor. -/
theorem required_by_square (h : type_of% @MagicSquares.exists_semi_magic_square_cubes) :
    ∃ g : ResearchClaims.Grid ℤ, ResearchClaims.SortedRootGrid g ∧
      ∃ n : ℤ, 0<n ∧ SixGapSharpness.gapProduct (fun i j => g i j^3) =
        (2^6*3^6*7^4*13^2)*n := by
  obtain ⟨g,hg⟩ := semiMagic_iff_sortedRootGrid.mp h
  obtain ⟨n,hn⟩ := SixGaps.six_gap_divisor (g := g) hg.2.2.2.2
  have ordered (s : Fin 3) : (indexPair s).1 < (indexPair s).2 := by
    fin_cases s <;> decide
  have axis (f : SixGaps.Grid ℤ) (inc : StrictMono fun i => f i 0) :
      0 < ∏ s, SixGaps.gap f s := by
    apply Finset.prod_pos
    intro s _
    exact sub_pos.mpr ((Odd.strictMono_pow (by decide : Odd 3)) (inc (ordered s)))
  have pos : 0 < SixGaps.gapProduct g :=
    mul_pos (axis g (hg.2.2.2.1 0)) (axis (SixGaps.transpose g) (hg.2.2.1 0))
  rw [hn] at pos
  exact ⟨g,hg,n,pos_of_mul_pos_right pos (by decide),(same_gap_product g).trans hn⟩

/-- The four adjacent gaps determine the product and the loss from the
span bound. Distinctness of the opposite axis endpoints makes that loss positive. -/
theorem gap_product_span {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g) :
    let T := g 2 2^3-g 0 0^3
    let offset := g 2 0^3-g 0 2^3
    1024 * SixGaps.gapProduct g ≤ (T^2-offset^2)^3 ∧ (T^2-offset^2)^3 < T^6 := by
  let x := g 1 0^3-g 0 0^3
  let y := g 2 0^3-g 1 0^3
  let u := g 0 1^3-g 0 0^3
  let v := g 0 2^3-g 0 1^3
  have cube := (Odd.strictMono_pow (by decide : Odd 3) :
    StrictMono (fun z : ℤ => z^3))
  have h01 : (0:Fin 3)<1 := by decide
  have h12 : (1:Fin 3)<2 := by decide
  have hx : 0<x := sub_pos.mpr (cube (hg.2.2.2.1 0 h01))
  have hy : 0<y := sub_pos.mpr (cube (hg.2.2.2.1 0 h12))
  have hu : 0<u := sub_pos.mpr (cube (hg.2.2.1 0 h01))
  have hv : 0<v := sub_pos.mpr (cube (hg.2.2.1 0 h12))
  have prod : SixGaps.gapProduct g = (x*y*(x+y))*(u*v*(u+v)) := by
    unfold SixGaps.gapProduct
    rw [Fin.prod_univ_three,Fin.prod_univ_three]
    change (g 1 0^3-g 0 0^3)*(g 2 0^3-g 0 0^3)*(g 2 0^3-g 1 0^3)*
      ((g 0 1^3-g 0 0^3)*(g 0 2^3-g 0 0^3)*(g 0 2^3-g 0 1^3))=_
    dsimp [x,y,u,v]; ring
  have axis (a b : ℤ) (ha : 0<a) (hb : 0<b) : 4*(a*b*(a+b)) ≤ (a+b)^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (a-b)) (add_pos ha hb).le]
  have pair := mul_le_mul (axis x y hx hy) (axis u v hu hv)
    (show 0 ≤ 4*(u*v*(u+v)) by positivity) (show 0 ≤ (x+y)^3 by positivity)
  have span : g 2 2^3-g 0 0^3 = (x+y)+(u+v) := by
    dsimp [x,y,u,v]; linarith only [hg.2.2.2.2 2 2]
  have diff : g 2 0^3-g 0 2^3 = (x+y)-(u+v) := by dsimp [x,y,u,v]; ring
  have distinct : g 2 0^3-g 0 2^3 ≠ 0 := by
    intro eq
    have h := (hg.1 (cube.injective (sub_eq_zero.mp eq))).1
    exact (by decide : (2:Fin 3) ≠ 0) h
  dsimp only
  constructor
  · rw [span,diff,prod]
    calc
      _ = 64*((4*(x*y*(x+y)))*(4*(u*v*(u+v)))) := by ring
      _ ≤ 64*((x+y)^3*(u+v)^3) := mul_le_mul_of_nonneg_left pair (by decide)
      _ = _ := by ring
  · have h := cube (sub_lt_self ((g 2 2^3-g 0 0^3)^2) (sq_pos_of_ne_zero distinct))
    exact lt_of_lt_of_eq h (by ring)

/-- The positive integer determinant is at least 36, and at least 324 if every root is a unit at 3. -/
theorem root_det_lower {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g) :
    36 ≤ (Matrix.of g).det ∧ ((∀ i j, ¬ 3 ∣ g i j) → 324 ≤ (Matrix.of g).det) := by
  have pos := RootDeterminant.det_pos_int hg
  exact ⟨Int.le_of_dvd pos (RootDeterminant.sortedRootGrid_det hg),
    fun hu => Int.le_of_dvd pos (RootDeterminant.sortedRootGrid_det_units hg hu)⟩

/-- The total cube span grows with the least root. The larger coefficient applies
whenever none of the roots is divisible by three. -/
theorem cube_span_lower {g : ResearchClaims.Grid ℤ} (hg : ResearchClaims.SortedRootGrid g) :
    13436928*(g 0 0)^15 < 31*(g 2 2^3-g 0 0^3)^6 ∧
    ((∀ i j, ¬ 3 ∣ g i j) → 120932352*(g 0 0)^15 < 31*(g 2 2^3-g 0 0^3)^6) := by
  have h := gap_product_span hg
  have upper := RootDeterminantUpper.det_upper_int hg
  have span := h.1.trans_lt h.2
  have factor : 0 ≤ 729*(g 0 0)^15 := by have := hg.2.1 0 0; positivity
  have lower := root_det_lower hg
  constructor
  · linarith only [upper,span,mul_le_mul_of_nonneg_left lower.1 factor]
  · intro hu
    linarith only [upper,span,mul_le_mul_of_nonneg_left (lower.2 hu) factor]

#print axioms root_det_lower
#print axioms cube_span_lower
#print axioms gap_product_span
#print axioms same_gap_product
#print axioms required_by_square

end OMA.SemiMagicCubes.SixGapBounds
