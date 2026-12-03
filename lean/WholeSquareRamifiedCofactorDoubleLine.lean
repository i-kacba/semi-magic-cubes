import WholeSquareRamifiedCofactorSteps

/-! The double line is the only ramified layout with an entire nonunit pair. -/
namespace OMA.SemiMagicCubes.WholeSquareRamifiedCofactor

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight WholeSquareLineContentHeight
open WholeSquareMixedDivisors WholeSquareDoubleLineCofactorAspect
open WholeSquareRamifiedNonunits (complementPair)
open WholeSquareInertDoubleLine (DoubleColumn rowDepth commonDepth maximalDepth)

local notation "v" => padicValInt 3

private theorem omit_ne (c : Fin 3) :
    (indexPair (complementPair c)).1 ≠ c ∧ (indexPair (complementPair c)).2 ≠ c := by decide +revert

private theorem other_pairs : ∀ c s : Fin 3, s ≠ complementPair c →
    (indexPair s).1 = c ∨ (indexPair s).2 = c := by decide +kernel

private theorem nonunit_columns : ∀ c j : Fin 3, j ≠ c →
    j = (indexPair (complementPair c)).1 ∨ j = (indexPair (complementPair c)).2 := by decide +kernel

private theorem gap_mixed_unit {a b : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (hb : (3 : ℤ) ∣ b) :
    v (b^3-a^3)=0 ∧ v (a^3-b^3)=0 := by
  have pn := Int.prime_three
  have bz : (3 : ℤ) ∣ b^3 := dvd_pow hb (by decide)
  have no : ¬ (3 : ℤ) ∣ b^3-a^3 := by
    intro hd
    exact ha (pn.dvd_of_dvd_pow (show (3 : ℤ) ∣ a^3 by simpa using dvd_sub bz hd))
  refine ⟨padicValInt.eq_zero_of_not_dvd no,padicValInt.eq_zero_of_not_dvd ?_⟩
  intro hd
  exact no (by rw [show b^3-a^3= -(a^3-b^3) by ring,dvd_neg]; exact hd)

private theorem valuation_lower (g : Grid ℤ) (c : Fin 3) {i j : Fin 3} (hj : j ≠ c) :
    commonDepth 3 g c ≤ v (g i j) := by
  have il : commonDepth 3 g c ≤ rowDepth 3 g c i := by
    obtain rfl | rfl | rfl : i=0 ∨ i=1 ∨ i=2 := by omega
    all_goals unfold commonDepth; omega
  rcases nonunit_columns c j hj with h | h
  · rw [h]; exact il.trans (min_le_left _ _)
  · rw [h]; exact il.trans (min_le_right _ _)

private theorem det_credit {g : Grid ℤ} {c : Fin 3} :
    (3 : ℤ)^(2*commonDepth 3 g c) ∣ (Matrix.of g).det := by
  let t := commonDepth 3 g c
  let f (j : Fin 3) : ℤ := if j=c then 1 else 3^t
  have d (i j : Fin 3) : f j ∣ g i j := by
    by_cases h : j=c
    · simp [f,h]
    · rw [show f j=3^t from if_neg h]
      exact depth_dvd (valuation_lower g c h)
  let A : Matrix (Fin 3) (Fin 3) ℤ := fun i j => g i j / f j
  have repr : Matrix.of g = Matrix.of (fun i j => f j*A i j) := by
    ext i j
    exact (Int.mul_ediv_cancel' (d i j)).symm
  have prod : (∏ j, f j)=3^(2*t) := by
    fin_cases c <;> simp +decide [f,Fin.prod_univ_three,pow_mul,pow_two] <;>
    rw [← mul_pow] <;> norm_num
  rw [repr,Matrix.det_mul_row,prod]
  exact dvd_mul_right _ _

/-- Ramification costs at most fourteen powers of three in the two-axis
budget for a double column after stripping both determinants. -/
theorem double_column_budget {g : Grid ℤ} (hg : SortedRootGrid g) {c : Fin 3}
    (h : DoubleColumn 3 g c) :
    2*(v (SixGaps.gapProduct g) - (v (minor g)+v (Matrix.of g).det)) ≤ v (rootSteps g)+14 := by
  let T := SixGaps.transpose g
  let s := complementPair c
  let a := (indexPair s).1
  let b := (indexPair s).2
  let d := rowDepth 3 g c
  let t := commonDepth 3 g c
  let M := maximalDepth 3 g c
  let e (r : Fin 3) := v (SixGaps.gap g r)
  let V := ∑ r, e r
  let C := v (SixGaps.gap T s)
  let μ (r : Fin 3) := min (d (indexPair r).1) (d (indexPair r).2)
  have unit (i : Fin 3) : ¬ (3 : ℤ) ∣ g i c := fun hd => (h i c).mp hd rfl
  have ca : c ≠ a := (omit_ne c).1.symm
  have cb : c ≠ b := (omit_ne c).2.symm
  have ab : a ≠ b := (ordered s).ne
  have labels (f : Fin 3 → ℕ) : (∑ j, f j)=f c+f a+f b := sum_reorder f ca cb ab
  have vert (r : Fin 3) : 2*e r ≤ (∑ j, v (step g r j)) + μ r + 3 := by
    let i := (indexPair r).1
    let k := (indexPair r).2
    let α := edgeDepth g r a
    let β := edgeDepth g r b
    have qa := edge_floor hg r a
    have qb := edge_floor hg r b
    have qc := (edge_floor hg r c).2.2
    have z : edgeDepth g r c=0 := by simp [edgeDepth,padicValInt.eq_zero_of_not_dvd (unit _)]
    rw [z] at qc
    have hm : μ r = min α β := by
      change min (min (v (g i a)) (v (g i b))) (min (v (g k a)) (v (g k b))) = min α β
      dsimp only [α,β,edgeDepth,i,k]
      omega
    rw [labels,hm]
    dsimp [e]
    omega
  have muBound : (∑ r, μ r) ≤ 2*t+M := by
    rw [Fin.sum_univ_three]
    change min (d 0) (d 1) + min (d 0) (d 2) + min (d 1) (d 2) ≤
      2*min (d 0) (min (d 1) (d 2))+max (d 0) (max (d 1) (d 2))
    omega
  have vfloor : 2*V ≤ v (allRootSteps g)+2*t+M+9 := by
    have H := Finset.sum_le_sum (s := Finset.univ) (fun r _ => vert r)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,← (val_axis hg).2,
      show (∑ _ : Fin 3, (3:ℕ))=9 by decide +kernel] at H
    change 2*V ≤ _ at H
    omega
  have ht : SortedRootGrid T := AxialSearch.transpose_grid hg
  have H (i : Fin 3) : d i ≤ v (step T s i) ∧ v (step T s i)+2*d i ≤ C ∧
      C ≤ v (step T s i)+2*d i+1 := edge_floor ht s i
  have CD : 3*M ≤ C := by
    have := H 0; have := H 1; have := H 2
    change 3*max (d 0) (max (d 1) (d 2)) ≤ C
    omega
  have high (i : Fin 3) : d i ≤ M := by
    obtain rfl | rfl | rfl : i=0 ∨ i=1 ∨ i=2 := by omega
    all_goals unfold M maximalDepth d; omega
  have dsum : (∑ i, d i) ≤ t+2*M := by
    rw [Fin.sum_univ_three]
    change d 0+d 1+d 2 ≤ min (d 0) (min (d 1) (d 2))+2*max (d 0) (max (d 1) (d 2))
    omega
  have hfloor : 5*M ≤ v (allRootSteps T)+2*t+3 := by
    have hsum : 3*C ≤ (∑ i, v (step T s i))+2*(∑ i, d i)+3 := by
      rw [Fin.sum_univ_three,Fin.sum_univ_three]
      have := H 0; have := H 1; have := H 2
      omega
    have one : (∑ i, v (step T s i)) ≤ v (allRootSteps T) := by
      rw [(val_axis ht).2]
      exact Finset.single_le_sum (f := fun r => ∑ j : Fin 3, v (step T r j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    omega
  have strong (i : Fin 3) : (3 : ℤ)^(C-(2*M+1)) ∣ step T s i :=
    depth_dvd (by have := H i; have := high i; omega)
  have steps (r j : Fin 3) : (3 : ℤ)^t ∣ step g r j := by
    apply depth_dvd
    have ef := edge_floor hg r j
    by_cases jc : j=c
    · subst j
      have ha := edge_floor hg r a
      have lo : t ≤ edgeDepth g r a :=
        le_min (valuation_lower g c ca.symm) (valuation_lower g c ca.symm)
      have z : edgeDepth g r c=0 := by simp [edgeDepth,padicValInt.eq_zero_of_not_dvd (unit _)]
      rw [z] at ef
      omega
    · have lo : t ≤ edgeDepth g r j :=
        le_min (valuation_lower g c jc) (valuation_lower g c jc)
      omega
  have common (i j : Fin 3) : (3 : ℤ)^t ∣ (rect T i j).mixed := by
    rw [show (rect T i j).mixed=(rect g j i).mixed from mixed_transpose g i j,mixed_eq_steps]
    exact dvd_sub (steps _ _) (steps _ _)
  have cap := minor_credit (g := T) s strong common
  rw [← pow_add] at cap
  have kv : C-(2*M+1)+t ≤ v (minor g) := by
    rw [← minor_transpose g]
    exact depth_le (minor_pos_int ht).ne' cap
  have dv := depth_le (RootDeterminant.det_pos_int hg).ne' (det_credit (g := g) (c := c))
  change 2*t ≤ v (Matrix.of g).det at dv
  have rest (r : Fin 3) (hr : r ≠ s) : v (SixGaps.gap T r)=0 := by
    rw [gap_at ht r 0]
    change v (g 0 (indexPair r).2^3-g 0 (indexPair r).1^3)=0
    rcases other_pairs c r hr with x | x
    · rw [x]
      exact (gap_mixed_unit (unit _) ((h 0 _).mpr (by have := (ordered r).ne; omega))).1
    · rw [x]
      exact (gap_mixed_unit (unit _) ((h 0 _).mpr (by have := (ordered r).ne; omega))).2
  have sumC : (∑ r, v (SixGaps.gap T r))=C := by
    apply Finset.sum_eq_single s
    · intro r _ ne
      exact rest r ne
    · simp
  have val := ResidualGapProduct.val_gapProduct hg 3
  change v (SixGaps.gapProduct g)=V+(∑r, v (SixGaps.gap T r)) at val
  rw [sumC] at val
  have wr := val_steps hg
  change v (rootSteps g)=v (allRootSteps g)+v (allRootSteps T) at wr
  omega

#print axioms double_column_budget

end OMA.SemiMagicCubes.WholeSquareRamifiedCofactor
