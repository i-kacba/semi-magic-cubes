import AllGapDeterminant
import SparseGapCompletion

/-! A lower bound on the part of the six-gap product left after determinant credit,
in terms of the largest root. -/

namespace OMA.SemiMagicCubes.RootHeightCredit

open ResearchClaims

theorem eighth_power_lt_gap_product {g : Grid ℤ} (hg : SortedRootGrid g) :
    g 2 2 ^ 8 < SixGaps.gapProduct g := by
  have axis (f : Grid ℤ) (hf : SortedRootGrid f) :
      f 2 2 ^ 4 < ∏ s, SixGaps.gap f s := by
    have base : 0 < f 2 2 ^ 4 := pow_pos (hf.2.1 _ _) _
    have each (s : Fin 3) : f 2 2 ^ 4 < SixGaps.gap f s ^ 3 := by
      have hpair : (indexPair s).1 < (indexPair s).2 := by fin_cases s <;> decide
      exact AxialSearch.max_root_fourth_lt_gap_cube (AxialSearch.transpose_grid hf) 0 _ _ hpair
    have pair := (mul_lt_mul_of_pos_right (each 0) base).trans
      (mul_lt_mul_of_pos_left (each 1) (base.trans (each 0)))
    have triple := (mul_lt_mul_of_pos_right pair base).trans
      (mul_lt_mul_of_pos_left (each 2) (mul_pos (base.trans (each 0)) (base.trans (each 1))))
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).lt_iff_lt.mp
    rw [Fin.prod_univ_three, mul_pow, mul_pow]
    convert triple using 1
    ring
  have h := axis g hg
  have v := axis (SixGaps.transpose g) (AxialSearch.transpose_grid hg)
  have z4 : 0 < g 2 2 ^ 4 := pow_pos (hg.2.1 _ _) _
  calc g 2 2 ^ 8 = g 2 2 ^ 4 * g 2 2 ^ 4 := by ring
       _ < SixGaps.gapProduct g :=
         (mul_lt_mul_of_pos_right h z4).trans (mul_lt_mul_of_pos_left v (z4.trans h))

theorem det_le_three_cubes {g : Grid ℤ} (hg : SortedRootGrid g) :
    (Matrix.of g).det ≤ 3 * g 2 2 ^ 3 := by
  have top (i : Fin 3) : i ≤ 2 := by omega
  have bound (i j : Fin 3) : g i j ≤ g 2 2 :=
    ((hg.2.2.1 i).monotone (top j)).trans ((hg.2.2.2.1 2).monotone (top i))
  have triple (i j k l m n : Fin 3) : g i j * g k l * g m n ≤ g 2 2 ^ 3 := by
    rw [pow_succ, sq]
    exact mul_le_mul (mul_le_mul (bound i j) (bound k l) (hg.2.1 k l).le (hg.2.1 _ _).le)
      (bound m n) (hg.2.1 m n).le (mul_nonneg (hg.2.1 _ _).le (hg.2.1 _ _).le)
  have pos (i j k l m n : Fin 3) : 0 ≤ g i j * g k l * g m n :=
    (mul_pos (mul_pos (hg.2.1 _ _) (hg.2.1 _ _)) (hg.2.1 _ _)).le
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  linarith only [triple 0 0 1 1 2 2, triple 0 1 1 2 2 0, triple 0 2 1 0 2 1,
    pos 0 0 1 2 2 1, pos 0 1 1 0 2 2, pos 0 2 1 1 2 0]

/-- Applies to every determinant divisor, including the product over all compatible primes. -/
theorem height_of_det_divisor {g : Grid ℤ} (hg : SortedRootGrid g) {m : ℤ}
    (hm : m ∣ (Matrix.of g).det) : g 2 2 ^ 5 * m < 3 * SixGaps.gapProduct g := by
  have h := (Int.le_of_dvd (RootDeterminant.det_pos_int hg) hm).trans (det_le_three_cubes hg)
  have z5 := pow_pos (hg.2.1 2 2) 5
  calc g 2 2 ^ 5 * m ≤ g 2 2 ^ 5 * (3 * g 2 2 ^ 3) := mul_le_mul_of_nonneg_left h z5.le
       _ = 3 * g 2 2 ^ 8 := by ring
       _ < 3 * SixGaps.gapProduct g := mul_lt_mul_of_pos_left (eighth_power_lt_gap_product hg) (by decide)

theorem height_credit {g : Grid ℤ} (hg : SortedRootGrid g) :
    g 2 2 ^ 5 * AllGapDeterminant.creditProduct g < 3 * SixGaps.gapProduct g :=
  height_of_det_divisor hg (AllGapDeterminant.creditProduct_dvd hg)

/-- The unconditional ten-million lower bound for each of the six gaps. -/
theorem gap_product_floor {g : Grid ℤ} (hg : SortedRootGrid g) :
    10 ^ 42 ≤ SixGaps.gapProduct g := by
  have axis (f : Grid ℤ) (hf : SortedRootGrid f) : 10 ^ 21 ≤ ∏ s, SixGaps.gap f s := by
    have h (s : Fin 3) : 10000000 ≤ SixGaps.gap f s := by
      have hpair : (indexPair s).1 < (indexPair s).2 := by fin_cases s <;> decide
      exact (SparseGapCompletion.axial_gap_ge hf 0 _ _ hpair).2
    have pair := mul_le_mul (h 0) (h 1) (by decide) ((by decide : (0 : ℤ) ≤ 10000000).trans (h 0))
    have triple := mul_le_mul pair (h 2) (by decide) ((by decide : (0 : ℤ) ≤ 10000000*10000000).trans pair)
    rw [Fin.prod_univ_three]
    exact triple
  have a := axis g hg
  have b := axis (SixGaps.transpose g) (AxialSearch.transpose_grid hg)
  exact mul_le_mul a b (by decide) ((by decide : (0 : ℤ) ≤ 10^21).trans a)

/-- Regardless of height, the six-gap product is more than `5 × 10²⁵`
times any divisor of the determinant. -/
theorem uniform_residual_bound {g : Grid ℤ} (hg : SortedRootGrid g) {m : ℤ}
    (hm : m ∣ (Matrix.of g).det) :
    (5 * 10 ^ 25) * m < SixGaps.gapProduct g := by
  by_cases hn : m < 0
  · have hneg : (5 * 10 ^ 25) * m < 0 := mul_neg_of_pos_of_neg (by decide) hn
    exact hneg.trans (lt_of_lt_of_le (by decide) (gap_product_floor hg))
  have hm0 := le_of_not_gt hn
  by_cases hz : 175000 ≤ g 2 2
  · have hpow := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 175000) hz 5
    have hmul := mul_le_mul_of_nonneg_right hpow hm0
    have hcoef : 3 * (5 * 10 ^ 25) ≤ (175000 : ℤ) ^ 5 := by decide
    linarith only [height_of_det_divisor hg hm, hmul, mul_le_mul_of_nonneg_right hcoef hm0]
  · have hz' : g 2 2 ≤ 175000 := by omega
    have hpow := pow_le_pow_left₀ (hg.2.1 2 2).le hz' 3
    have h := (Int.le_of_dvd (RootDeterminant.det_pos_int hg) hm).trans (det_le_three_cubes hg)
    have h' : m ≤ 3 * 175000 ^ 3 := by linarith only [h, hpow]
    calc (5 * 10 ^ 25) * m ≤ (5 * 10 ^ 25) * (3 * 175000 ^ 3) :=
           mul_le_mul_of_nonneg_left h' (by decide)
         _ < 10 ^ 42 := by decide
         _ ≤ SixGaps.gapProduct g := gap_product_floor hg

theorem residual_exceeds_729 {g : Grid ℤ} (hg : SortedRootGrid g) :
    729 * AllGapDeterminant.creditProduct g < SixGaps.gapProduct g := by
  have hM : 0 ≤ AllGapDeterminant.creditProduct g := by
    unfold AllGapDeterminant.creditProduct AllGapDeterminant.creditAway
    positivity
  exact (mul_le_mul_of_nonneg_right (by decide : (729 : ℤ) ≤ 5 * 10 ^ 25) hM).trans_lt
    (uniform_residual_bound hg (AllGapDeterminant.creditProduct_dvd hg))

#print axioms gap_product_floor
#print axioms uniform_residual_bound
#print axioms eighth_power_lt_gap_product
#print axioms det_le_three_cubes
#print axioms height_of_det_divisor
#print axioms height_credit
#print axioms residual_exceeds_729

end OMA.SemiMagicCubes.RootHeightCredit
