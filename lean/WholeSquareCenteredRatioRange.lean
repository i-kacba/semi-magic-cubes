import WholeSquareDetRatio

namespace OMA.SemiMagicCubes.WholeSquareCenteredRatio

open ResearchClaims WholeSquareMixedMinor WholeSquareDetRatio RootDeterminantUpper Finset

def sumRoots {R : Type} [CommRing R] (g : Grid R) : R := ∑ i, ∑ j, g i j

def centered {R : Type} [CommRing R] (g : Grid R) : R :=
  5*(Matrix.of g).det - sumRoots g*minor g

theorem centered_cast (g : Grid ℤ) :
    ((centered g : ℤ) : ℝ) = centered (fun i j => (g i j : ℝ)) := by
  simp only [centered,sumRoots,Fin.sum_univ_three,Matrix.det_fin_three,Matrix.of_apply,
    minor,m,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]

/-- Every root is between the smallest and largest roots. -/
theorem cell_bounds {g : Grid ℝ} (hg : SortedRootGrid g) (i j : Fin 3) :
    g 0 0 ≤ g i j ∧ g i j ≤ g 2 2 := by
  exact ⟨((hg.2.2.2.1 0).monotone (Fin.zero_le i)).trans
      ((hg.2.2.1 i).monotone (Fin.zero_le j)),
    ((hg.2.2.1 i).monotone (show j≤2 by omega)).trans
      ((hg.2.2.2.1 2).monotone (show i≤2 by omega))⟩

theorem sum_bounds {g : Grid ℝ} (hg : SortedRootGrid g) :
    9*g 0 0 ≤ sumRoots g ∧ sumRoots g ≤ 9*g 2 2 := by
  have lower : (∑ _i : Fin 3, ∑ _j : Fin 3, g 0 0) ≤ ∑ i, ∑ j, g i j :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => (cell_bounds hg i j).1
  have upper : (∑ i : Fin 3, ∑ j : Fin 3, g i j) ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, g 2 2 :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => (cell_bounds hg i j).2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at lower upper
  constructor <;> unfold sumRoots <;> linarith only [lower,upper]

/-- An unconditional signed interval for the centered integer expression
after passing to real roots. -/
theorem centered_interval {g : Grid ℝ} (hg : SortedRootGrid g) :
    (9*g 0 0-sumRoots g)*minor g < centered g ∧
      centered g < (9*g 2 2-sumRoots g)*minor g := by
  obtain ⟨lo,hi⟩ := grid_ratio_bounds hg
  unfold centered
  constructor
  · have := sub_lt_sub_right lo (sumRoots g*minor g)
    simpa only [sub_mul] using this
  · have := sub_lt_sub_right hi (sumRoots g*minor g)
    simpa only [sub_mul] using this

theorem centered_linear_bound {g : Grid ℝ} (hg : SortedRootGrid g) :
    |centered g| < 9*(g 2 2-g 0 0)*minor g := by
  obtain ⟨lo,hi⟩ := centered_interval hg
  obtain ⟨sumlo,sumhi⟩ := sum_bounds hg
  have kp := minor_pos_real hg
  have a : -(9*(g 2 2-g 0 0)) ≤ 9*g 0 0-sumRoots g := by linarith only [sumhi]
  have z : 9*g 2 2-sumRoots g ≤ 9*(g 2 2-g 0 0) := by linarith only [sumlo]
  have lower := (mul_le_mul_of_nonneg_right a kp.le).trans_lt lo
  have upper := hi.trans_le (mul_le_mul_of_nonneg_right z kp.le)
  exact abs_lt.mpr ⟨by simpa only [neg_mul] using lower,upper⟩

#print axioms centered_cast
#print axioms centered_interval
#print axioms centered_linear_bound

end OMA.SemiMagicCubes.WholeSquareCenteredRatio
