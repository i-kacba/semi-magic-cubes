import WholeSquareSplitPhase

/-! Height bounds for the integral split phase certificates. -/
namespace OMA.SemiMagicCubes.WholeSquareSplitPhase

open ResearchClaims WholeSquareMixedResidualHeight
open WholeSquareLineContentHeight (allRootSteps)
open MixedGapObstruction (quad)
open scoped BigOperators

private theorem largest {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) : g i j ≤ g 2 2 :=
  ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))

private theorem norm_product_pos {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) :
    0 < normProduct g j := by
  unfold normProduct
  apply Finset.prod_pos
  intro r _
  have x := hg.2.1 (indexPair r).1 j
  have y := hg.2.1 (indexPair r).2 j
  unfold rowNorm quad
  positivity

private theorem norm_product_lt {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) :
    normProduct g j < 27 * (g 2 2)^6 := by
  calc
    normProduct g j < ∏ _r : Fin 3, 3 * (g 2 2)^2 := by
      unfold normProduct
      apply Finset.prod_lt_prod_of_nonempty _ _ Finset.univ_nonempty
      · intro r _
        have x := hg.2.1 (indexPair r).1 j
        have y := hg.2.1 (indexPair r).2 j
        unfold rowNorm quad
        positivity
      · intro r _
        let x := g (indexPair r).1 j
        let y := g (indexPair r).2 j
        let Z := g 2 2
        have xy : x < y := hg.2.2.2.1 j (by
          show (indexPair r).1 < (indexPair r).2
          fin_cases r <;> decide)
        have xp : 0 < x := hg.2.1 _ _
        have yp : 0 < y := hg.2.1 _ _
        have yz : y ≤ Z := largest hg _ _
        have xz := xy.trans_le yz
        change x^2+x*y+y^2 < 3*Z^2
        nlinarith only [pow_lt_pow_left₀ xz xp.le (by decide : 2 ≠ 0),
          pow_le_pow_left₀ yp.le yz 2,
          mul_le_mul xz.le yz yp.le ((hg.2.1 2 2).le)]
    _ = _ := by rw [Fin.prod_univ_three]; ring

theorem no_trivial_height {g : Grid ℤ} (hg : SortedRootGrid g)
    {N : ℤ} (hN : N ∣ SixGaps.gapProduct g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hc : ∀ p ∈ S, NoTrivial p g) :
    selectedPart N S < 27*(g 2 2)^6 ∧
      (600 : ℤ)^6 * (selectedPart N S)^4 < 27^4 * (minGap g)^18 := by
  have small := (Int.le_of_dvd (norm_product_pos hg 0)
    (no_trivial_aggregate hg hN S hp hc 0 1).1).trans_lt (norm_product_lt hg 0)
  have zp := (hg.2.1 2 2).le
  have bp : 0 ≤ selectedPart N S := Finset.prod_nonneg fun p _ => by positivity
  obtain ⟨h₁, h₂⟩ := WholeSquareSharpAxialGap.axial_bound hg (minGap_axial g)
  have fourth := pow_lt_pow_left₀ small bp (by decide : 4 ≠ 0)
  have sixth := pow_lt_pow_left₀ (h₂.trans h₁) (by positivity) (by decide : 6 ≠ 0)
  refine ⟨small, ?_⟩
  calc
    _ < (600 : ℤ)^6 * (27*(g 2 2)^6)^4 := mul_lt_mul_of_pos_left fourth (by decide)
    _ = 27^4 * (600*(g 2 2)^4)^6 := by ring
    _ < 27^4 * ((minGap g)^3)^6 := mul_lt_mul_of_pos_left sixth (by decide)
    _ = _ := by ring

private theorem norm_difference_cube_lt {g : Grid ℤ} (hg : SortedRootGrid g)
    (r : Fin 3) {j l : Fin 3} (jl : j < l) :
    (rowNorm g r l - rowNorm g r j)^3 <
      (6*g 2 2)^3 * (g 0 l^3-g 0 j^3) := by
  let i := (indexPair r).1
  let k := (indexPair r).2
  let x := g i j
  let y := g k j
  let X := g i l
  let Y := g k l
  let Z := g 2 2
  let H := g 0 l^3 - g 0 j^3
  let d := max (X-x) (Y-y)
  have xp : 0 < x := hg.2.1 _ _
  have yp : 0 < y := hg.2.1 _ _
  have Xp : 0 < X := hg.2.1 _ _
  have Yp : 0 < Y := hg.2.1 _ _
  have hp : 0 < Z := hg.2.1 _ _
  have xx : x < X := hg.2.2.1 i jl
  have yy : y < Y := hg.2.2.1 k jl
  have dx : 0 < X-x := by omega
  have dy : 0 < Y-y := by omega
  have dp : 0 < d := dx.trans_le (le_max_left _ _)
  have xa : X+x+Y ≤ 3*Z := by linarith only [largest hg i l, largest hg i j, largest hg k l]
  have ya : Y+y+x ≤ 3*Z := by linarith only [largest hg k l, largest hg k j, largest hg i j]
  have bound : quad X Y - quad x y ≤ 6*Z*d := by
    have a := mul_le_mul xa (le_max_left (X-x) (Y-y)) dx.le (by positivity : 0 ≤ 3*Z)
    have b := mul_le_mul ya (le_max_right (X-x) (Y-y)) dy.le (by positivity : 0 ≤ 3*Z)
    unfold quad
    change (X+x+Y)*(X-x) ≤ 3*Z*d at a
    change (Y+y+x)*(Y-y) ≤ 3*Z*d at b
    nlinarith only [a,b]
  have dh : d^3 < H := by
    have cx : (X-x)^3 < H := by
      nlinarith only [mul_pos (mul_pos xp Xp) dx, AxialSearch.rectangle hg 0 i j l]
    have cy : (Y-y)^3 < H := by
      nlinarith only [mul_pos (mul_pos yp Yp) dy, AxialSearch.rectangle hg 0 k j l]
    rcases le_total (X-x) (Y-y) with h | h
    · simpa only [d, max_eq_right h] using cy
    · simpa only [d, max_eq_left h] using cx
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  change (quad X Y - quad x y)^3 < (6*Z)^3*H
  calc
    _ ≤ (6*Z*d)^3 := cube.monotone bound
    _ = (6*Z)^3*d^3 := mul_pow _ _ _
    _ < _ := mul_lt_mul_of_pos_left dh (by positivity)

/-- Every transverse cube gap bounds the norm-difference certificate. -/
theorem no_trivial_transverse {g : Grid ℤ} (hg : SortedRootGrid g)
    {N : ℤ} (hN : N ∣ SixGaps.gapProduct g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hc : ∀ p ∈ S, NoTrivial p g)
    {j l : Fin 3} (jl : j < l) :
    selectedPart N S < 216 * (g 2 2)^3 * (g 0 l^3-g 0 j^3) := by
  let Z := g 2 2
  let H := g 0 l^3 - g 0 j^3
  have pos (r : Fin 3) := sub_pos.mpr (norm_strictMono hg r jl)
  have p : 0 < normDifferenceProduct g j l := Finset.prod_pos fun r _ => pos r
  have d := Int.le_of_dvd p (no_trivial_aggregate hg hN S hp hc j l).2
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  apply cube.lt_iff_lt.mp
  calc
    (selectedPart N S)^3 ≤ (normDifferenceProduct g j l)^3 := cube.monotone d
    _ = ∏ r, (rowNorm g r l - rowNorm g r j)^3 := by
      rw [normDifferenceProduct, Finset.prod_pow]
    _ < ∏ _r : Fin 3, (6*Z)^3*H := by
      exact Finset.prod_lt_prod_of_nonempty (fun r _ => pow_pos (pos r) 3)
        (fun r _ => norm_difference_cube_lt hg r jl) Finset.univ_nonempty
    _ = (216*Z^3*H)^3 := by rw [Fin.prod_univ_three]; ring

theorem no_trivial_min_transverse {g : Grid ℤ} (hg : SortedRootGrid g)
    {N : ℤ} (hN : N ∣ SixGaps.gapProduct g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hc : ∀ p ∈ S, NoTrivial p g)
    {j l : Fin 3} (jl : j < l) (hmin : g 0 l^3-g 0 j^3 = minGap g) :
    (600 : ℤ)^3 * (selectedPart N S)^4 < 216^4 * (minGap g)^13 := by
  let Z := g 2 2
  let H := minGap g
  have hpH : 0 < H := minGap_pos hg
  have b := no_trivial_transverse hg hN S hp hc jl
  rw [hmin] at b
  have bp : 0 ≤ selectedPart N S := Finset.prod_nonneg fun p _ => by positivity
  obtain ⟨h₁, h₂⟩ := WholeSquareSharpAxialGap.axial_bound hg (minGap_axial g)
  have fourth := pow_lt_pow_left₀ b bp (by decide : 4 ≠ 0)
  have third := pow_lt_pow_left₀ (h₂.trans h₁) (by positivity) (by decide : 3 ≠ 0)
  calc
    _ < (600 : ℤ)^3 * (216*Z^3*H)^4 := mul_lt_mul_of_pos_left fourth (by decide)
    _ = (216^4 * H^4) * (600*Z^4)^3 := by ring
    _ < (216^4 * H^4) * (H^3)^3 := mul_lt_mul_of_pos_left third (by positivity)
    _ = _ := by ring

private theorem step_product_lt {g : Grid ℤ} (hg : SortedRootGrid g) :
    64 * allRootSteps g < (g 2 2)^9 := by
  let Z := g 2 2
  have col (j : Fin 3) : 0 < 4*((g 1 j-g 0 j)*(g 2 j-g 0 j)*(g 2 j-g 1 j)) ∧
      4*((g 1 j-g 0 j)*(g 2 j-g 0 j)*(g 2 j-g 1 j)) < Z^3 := by
    let a := g 1 j-g 0 j
    let b := g 2 j-g 1 j
    have ap : 0 < a := sub_pos.mpr (hg.2.2.2.1 j (by decide : (0 : Fin 3) < 1))
    have bp : 0 < b := sub_pos.mpr (hg.2.2.2.1 j (by decide : (1 : Fin 3) < 2))
    have h : g 2 j-g 0 j = a+b := by dsimp [a,b]; ring
    rw [h]
    change 0 < 4*(a*(a+b)*b) ∧ 4*(a*(a+b)*b) < Z^3
    constructor
    · positivity
    · have hZ : a+b < Z := by
        rw [← h]
        exact (sub_lt_self _ (hg.2.1 0 j)).trans_le (largest hg _ _)
      have aux : 4*a*b ≤ (a+b)^2 := by nlinarith only [sq_nonneg (a-b)]
      calc
        _ = (4*a*b)*(a+b) := by ring
        _ ≤ (a+b)^2*(a+b) := mul_le_mul_of_nonneg_right aux (by positivity)
        _ = (a+b)^3 := by ring
        _ < Z^3 := pow_lt_pow_left₀ hZ (by positivity) (by decide)
  calc
    64 * allRootSteps g = ∏ j : Fin 3, 4*((g 1 j-g 0 j)*(g 2 j-g 0 j)*(g 2 j-g 1 j)) := by
      simp only [allRootSteps, WholeSquareLineContentHeight.rootStepProduct, Fin.prod_univ_three]
      ring
    _ < ∏ _j : Fin 3, Z^3 := by
      exact Finset.prod_lt_prod_of_nonempty (fun j _ => (col j).1) (fun j _ => (col j).2) Finset.univ_nonempty
    _ = _ := by rw [Fin.prod_univ_three]; ring

theorem three_distinct_height {g : Grid ℤ} (hg : SortedRootGrid g)
    {N : ℤ} (hN : N ∣ SixGaps.gapProduct g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hs : ∀ p ∈ S, p % 3 = 1)
    (hc : ∀ (p : ℕ) (h : p ∈ S), @ThreeDistinct p ⟨hp p h⟩ g) :
    64 * selectedPart N S < (g 2 2)^9 ∧
      (600 : ℤ)^9 * (64 * selectedPart N S)^4 < (minGap g)^27 := by
  have sp : 0 < allRootSteps g := by
    unfold allRootSteps WholeSquareLineContentHeight.rootStepProduct
    have h (i k : Fin 3) (ik : i < k) : 0 < ∏ j, (g k j-g i j) :=
      Finset.prod_pos fun j _ => sub_pos.mpr (hg.2.2.2.1 j ik)
    exact mul_pos (mul_pos (h 0 1 (by decide)) (h 0 2 (by decide))) (h 1 2 (by decide))
  have le := Int.le_of_dvd sp (three_distinct_aggregate hg hN S hp hs hc)
  have small := (mul_le_mul_of_nonneg_left le (by decide : (0 : ℤ) ≤ 64)).trans_lt (step_product_lt hg)
  have bp : 0 ≤ selectedPart N S := Finset.prod_nonneg fun p _ => by positivity
  obtain ⟨h₁, h₂⟩ := WholeSquareSharpAxialGap.axial_bound hg (minGap_axial g)
  have fourth := pow_lt_pow_left₀ small (mul_nonneg (by decide : (0 : ℤ) ≤ 64) bp) (by decide : 4 ≠ 0)
  have ninth := pow_lt_pow_left₀ (h₂.trans h₁) (by positivity) (by decide : 9 ≠ 0)
  refine ⟨small, ?_⟩
  calc
    _ < (600 : ℤ)^9 * ((g 2 2)^9)^4 := mul_lt_mul_of_pos_left fourth (by decide)
    _ = (600*(g 2 2)^4)^9 := by ring
    _ < ((minGap g)^3)^9 := ninth
    _ = _ := by ring

#print axioms no_trivial_height
#print axioms no_trivial_transverse
#print axioms no_trivial_min_transverse
#print axioms three_distinct_height

end OMA.SemiMagicCubes.WholeSquareSplitPhase
