import WholeSquareOmittedGapNumerator

/-! The common part and the three coprime overlaps on a whole axis. -/
namespace OMA.SemiMagicCubes.WholeSquareOmittedGapAxis

open ResearchClaims WholeSquareQuarticNumerator WholeSquareOmittedGapNumerator
open WholeSquareGapRemainder (remainder)
open SixGaps (gap)
open scoped BigOperators

theorem remainder_twice {n a b : ℤ} (np : 0<n) :
    remainder (remainder n a) b=remainder n (a*b) := by
  have rp := remainder_pos (b:=a) np
  have test (k : ℤ) : remainder (remainder n a) b∣k ↔ remainder n (a*b)∣k := by
    rw [remainder_dvd rp,remainder_dvd np,remainder_dvd np,mul_assoc]
  exact le_antisymm (Int.le_of_dvd (remainder_pos np) ((test _).mpr dvd_rfl))
    (Int.le_of_dvd (remainder_pos rp) ((test _).mp dvd_rfl))

def axisContent (g : Grid ℤ) : ℤ := Int.gcd (gap g 0) (gap g 2)

def axisPart (g : Grid ℤ) (i : Fin 3) : ℤ := gap g i/axisContent g

def axisRemainder (g : Grid ℤ) : ℤ := remainder (numerator g 1) ((axisContent g)^2)

def overlap (g : Grid ℤ) (i : Fin 3) : ℤ := Int.gcd (axisRemainder g) ((axisPart g i)^2)

def common (g : Grid ℤ) : ℤ := axisRemainder g / (∏ i, overlap g i)

private theorem content_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<axisContent g :=
  Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ (ResidualGapProduct.gap_pos hg 0).1.ne')

theorem axis_factor (g : Grid ℤ) (i : Fin 3) : axisContent g*axisPart g i=gap g i := by
  apply Int.mul_ediv_cancel'
  have h : gap g 1=gap g 0+gap g 2 := by simp [SixGaps.gap,indexPair]
  fin_cases i
  · exact Int.gcd_dvd_left _ _
  · change axisContent g∣gap g 1
    rw [h]
    exact dvd_add (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
  · exact Int.gcd_dvd_right _ _

theorem parts_coprime {g : Grid ℤ} (hg : SortedRootGrid g) :
    Pairwise (fun i j => IsCoprime (axisPart g i) (axisPart g j)) := by
  let a := axisPart g 0
  let b := axisPart g 2
  have pos : 0<Int.gcd (gap g 0) (gap g 2) := Int.natCast_pos.mp (content_pos hg)
  have cp : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr
    (Int.gcd_div_gcd_div_gcd pos)
  have rel : axisPart g 1=a+b := by
    apply mul_left_cancel₀ (content_pos hg).ne'
    rw [mul_add]
    change axisContent g*axisPart g 1=axisContent g*axisPart g 0+axisContent g*axisPart g 2
    rw [axis_factor,axis_factor,axis_factor]
    simp [SixGaps.gap,indexPair]
  have ca : IsCoprime (axisPart g 0) (axisPart g 1) := by
    rw [rel]
    obtain ⟨x,y,h⟩ := cp
    exact ⟨x-y,y,by linear_combination h⟩
  have cb : IsCoprime (axisPart g 1) (axisPart g 2) := by
    rw [rel]
    obtain ⟨x,y,h⟩ := cp
    exact ⟨x,y-x,by linear_combination h⟩
  have cc : IsCoprime (axisPart g 0) (axisPart g 2) := cp
  intro i j ij
  fin_cases i <;> fin_cases j <;>
    first
    | exact (ij rfl).elim
    | exact ca
    | exact ca.symm
    | exact cb
    | exact cb.symm
    | exact cc
    | exact cc.symm

private theorem unramified_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<numerator g 1 :=
  (sq_nonneg _).trans_lt (by simpa only [one_mul] using numerator_floor hg (by decide : (0:ℤ)<1))

private theorem axis_remainder_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<axisRemainder g :=
  remainder_pos (unramified_pos hg)

theorem overlaps_coprime {g : Grid ℤ} (hg : SortedRootGrid g) :
    Pairwise (fun i j => IsCoprime (overlap g i) (overlap g j)) := by
  intro i j ij
  exact ((parts_coprime hg ij).pow_left.pow_right.of_isCoprime_of_dvd_left
    (Int.gcd_dvd_right (axisRemainder g) ((axisPart g i)^2))).of_isCoprime_of_dvd_right
      (Int.gcd_dvd_right (axisRemainder g) ((axisPart g j)^2))

theorem overlap_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) : 0<overlap g i :=
  Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ (axis_remainder_pos hg).ne')

theorem common_factor {g : Grid ℤ} (hg : SortedRootGrid g) :
    common g*(∏ i, overlap g i)=axisRemainder g := by
  unfold common
  apply Int.ediv_mul_cancel
  let d (i : Fin 3) : overlap g i∣axisRemainder g := Int.gcd_dvd_left _ _
  have a := overlaps_coprime hg (by decide : (0:Fin 3)≠1)
  have b := overlaps_coprime hg (by decide : (0:Fin 3)≠2)
  have c := overlaps_coprime hg (by decide : (1:Fin 3)≠2)
  rw [Fin.prod_univ_three]
  exact (b.symm.mul_right c.symm).symm.mul_dvd (a.mul_dvd (d 0) (d 1)) (d 2)

theorem common_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<common g := by
  have p : 0<∏ i, overlap g i := Finset.prod_pos fun i _ => overlap_pos hg i
  exact pos_of_mul_pos_left ((common_factor hg).symm ▸ axis_remainder_pos hg) p.le

theorem omission_overlap {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    omitted g (gap g i)*overlap g i=axisRemainder g := by
  rw [←exact_omitted hg (axial_gap i),←axis_factor g i,mul_pow,
    ←remainder_twice (unramified_pos hg)]
  exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

/-- Every omission leaves the same common factor and the other two coprime overlaps. -/
theorem axis_factors {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    omitted g (gap g i)=common g*∏ j ∈ Finset.univ.erase i, overlap g j := by
  classical
  apply mul_right_cancel₀ (overlap_pos hg i).ne'
  rw [omission_overlap hg,mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ _),common_factor hg]

/-- The best omission on an axis is obtained by the largest overlap as an
integer, even when the maximizing gap changes from prime to prime. -/
theorem best_iff {g : Grid ℤ} (hg : SortedRootGrid g) {i j : Fin 3} :
    omitted g (gap g i)≤omitted g (gap g j) ↔ overlap g j≤overlap g i := by
  have a := omission_overlap hg i
  have b := omission_overlap hg j
  have op : 0<omitted g (gap g i) := pos_of_mul_pos_left
    (a.symm ▸ axis_remainder_pos hg) (overlap_pos hg i).le
  have jp : 0<overlap g j := overlap_pos hg j
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ op
    calc
      _ ≤ omitted g (gap g j)*overlap g j := mul_le_mul_of_nonneg_right h jp.le
      _ = _ := b.trans a.symm
  · intro h
    apply le_of_mul_le_mul_right _ jp
    calc
      _ ≤ omitted g (gap g i)*overlap g i := mul_le_mul_of_nonneg_left h op.le
      _ = _ := a.trans b.symm

#print axioms remainder_twice
#print axioms parts_coprime
#print axioms overlaps_coprime
#print axioms axis_factors
#print axioms best_iff

end OMA.SemiMagicCubes.WholeSquareOmittedGapAxis
