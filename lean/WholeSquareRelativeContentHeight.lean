import WholeSquareProfileContentInverse

/-! Height from a single reduced ratio of two line contents. -/
namespace OMA.SemiMagicCubes.WholeSquareRelativeContentHeight

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquarePhysicalScale
open WholeSquareMixedCubicBand (transpose)

abbrev I := Fin 3

/-- Numerator of the reduced ratio of two positive integers. -/
def numerator (a b : ℕ) := a / a.gcd b

private theorem scale_pos {g : Grid ℤ} (hg : g ∈ candidates) (i j : I) :
    0 < rowScale g i ∧ 0 < colScale g j ∧ 0 < crossGcd g i j := by
  have h := Int.natAbs_pos.mpr (hg.1.2.1 i j).ne'
  rw [cell_factors hg.1 hg.2] at h
  simp only [Nat.pos_iff_ne_zero, mul_ne_zero_iff] at h ⊢
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The reduced numerator for any ordered pair of column contents is
strictly bounded by the chosen row numerator times one residual cell. -/
theorem perpendicular_numerator {g : Grid ℤ} (hg : g ∈ candidates)
    {i k : I} (ik : i < k) (j l : I) :
    numerator (colScale g j) (colScale g l) <
      numerator (rowScale g k) (rowScale g i) * crossGcd g k l := by
  let t := (rowScale g k).gcd (rowScale g i)
  let u := numerator (rowScale g k) (rowScale g i)
  let v := rowScale g i / t
  have tp : 0 < t := Nat.gcd_pos_of_pos_left _ (scale_pos hg k 0).1
  have ku : u*t = rowScale g k := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have iv : v*t = rowScale g i := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  let top (h : I) := u * crossGcd g k h
  let bot (h : I) := v * crossGcd g i h
  have rescale (r h : I) (w : ℕ) (hw : w*t = rowScale g r) :
      g r h = (t:ℤ)*(colScale g h:ℤ)*((w * crossGcd g r h:ℕ):ℤ) := by
    have e : (g r h).natAbs = t * colScale g h * (w * crossGcd g r h) := by
      rw [cell_factors hg.1 hg.2, ←hw]; ring
    exact (Int.natAbs_of_nonneg (hg.1.2.1 r h).le).symm.trans (by exact_mod_cast e)
  have large (h : I) := rescale k h u ku
  have small (h : I) := rescale i h v iv
  let gap (h : I) := ((top h:ℤ)^3 - (bot h:ℤ)^3)
  have fact (h : I) : g k h ^ 3 - g i h ^ 3 =
      (t:ℤ)^3 * ((colScale g h:ℤ)^3 * gap h) := by
    rw [large, small]; dsimp [gap, top, bot]; ring
  have positive (h : I) : 0 < gap h := by
    have ord := hg.1.2.2.2.1 h ik
    have p := sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) ord)
    rw [fact] at p
    have a := pos_of_mul_pos_right p (by positivity)
    exact pos_of_mul_pos_right a (by positivity)
  have common : (colScale g j:ℤ)^3 * gap j = (colScale g l:ℤ)^3 * gap l := by
    apply mul_left_cancel₀ (a:=(t:ℤ)^3) (by positivity)
    rw [←fact, ←fact]
    linarith only [AxialSearch.rectangle hg.1 k i j l]
  have en := congrArg Int.natAbs common
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at en
  have width := WholeSquareNormGapLcm.width_gap_factor (scale_pos hg 0 j).2.1 en rfl
  change numerator (colScale g j) (colScale g l)^3 * _ = _ at width
  have divides : numerator (colScale g j) (colScale g l)^3 ∣ (gap l).natAbs := ⟨_,width.symm⟩
  have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr (positive l).ne') divides
  have vp : 0 < v := by
    have n : 0 < v*t := iv ▸ (scale_pos hg i 0).1
    exact Nat.pos_of_mul_pos_right n
  have bp : 0 < bot l := Nat.mul_pos vp (scale_pos hg i l).2.2
  have cap : (gap l).natAbs < (top l)^3 := by
    have z : ((gap l).natAbs:ℤ) < (top l:ℤ)^3 := by
      rw [Int.natAbs_of_nonneg (positive l).le]
      exact sub_lt_self _ (pow_pos (by exact_mod_cast bp) 3)
    exact_mod_cast z
  exact (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (3:ℕ) ≠ 0)).mp
    (bound.trans_lt cap)

private theorem transpose_core (g : Grid ℤ) (i j : I) :
    crossGcd (transpose g) i j = crossGcd g j i := Nat.gcd_comm ..

private theorem col_primitive {g : Grid ℤ} (hg : g ∈ candidates) :
    (colScale g 2).gcd ((colScale g 0).gcd (colScale g 1)) = 1 := by
  by_contra h
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd h
  have a := pd.trans (Nat.gcd_dvd_left ..)
  have bc := pd.trans (Nat.gcd_dvd_right ..)
  have b := bc.trans (Nat.gcd_dvd_left ..)
  have c := bc.trans (Nat.gcd_dvd_right ..)
  have allj (j : I) : p ∣ colScale g j := by fin_cases j <;> assumption
  apply hg.2 p hp
  intro i j
  apply Int.dvd_natAbs.mp
  apply Int.natCast_dvd_natCast.mpr
  rw [cell_factors hg.1 hg.2]
  exact ((allj j).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)

private theorem endpoint {a : I → ℕ} (prim : (a 2).gcd ((a 0).gcd (a 1)) = 1) :
    a 2 ≤ numerator (a 2) (a 0) * numerator (a 2) (a 1) := by
  have eq : (numerator (a 2) (a 0)).lcm (numerator (a 2) (a 1)) = a 2 := by
    unfold numerator
    rw [Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..),
      show ((a 2).gcd (a 0)).gcd ((a 2).gcd (a 1)) = (a 2).gcd ((a 0).gcd (a 1)) by
        simp only [Nat.gcd_assoc, Nat.gcd_left_comm (a 0) (a 2), ←Nat.gcd_assoc (a 2) (a 2), Nat.gcd_self],
      prim, Nat.div_one]
  calc
    a 2 = _ := eq.symm
    _ ≤ _ := by rw [Nat.lcm_eq_mul_div]; exact Nat.div_le_self _ _

/-- One numerator for any increasing row pair gives a bound for the
largest physical root. The upper bound on the cores can be their maximum. -/
theorem height_from_row_numerator {g : Grid ℤ} (hg : g ∈ candidates) {i k : I}
    (ik : i < k) {C : ℕ} (core : ∀ r h, crossGcd g r h ≤ C) :
    (g 2 2).natAbs ≤ (numerator (rowScale g k) (rowScale g i))^4 * C^7 := by
  let u := numerator (rowScale g k) (rowScale g i)
  have col (j l : I) : numerator (colScale g j) (colScale g l) ≤ u*C :=
    (perpendicular_numerator hg ik j l).le.trans (Nat.mul_le_mul_left _ (core k l))
  have row (j l : I) : numerator (rowScale g j) (rowScale g l) ≤ (u*C)*C := by
    have h := perpendicular_numerator (WholeSquareSixShiftShared.transposed hg)
      (by decide : (0:I) < 1) j l
    rw [transpose_core] at h
    exact h.le.trans (Nat.mul_le_mul (col 1 0) (core l 1))
  have ep := (endpoint (col_primitive hg)).trans (Nat.mul_le_mul (col 2 0) (col 2 1))
  have dp := (endpoint (col_primitive (WholeSquareSixShiftShared.transposed hg))).trans
    (Nat.mul_le_mul (row 2 0) (row 2 1))
  rw [cell_factors hg.1 hg.2]
  calc
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul dp ep) (core 2 2)
    _ = _ := by dsimp [u]; ring

theorem height_from_col_numerator {g : Grid ℤ} (hg : g ∈ candidates) {j l : I}
    (jl : j < l) {C : ℕ} (core : ∀ r h, crossGcd g r h ≤ C) :
    (g 2 2).natAbs ≤ (numerator (colScale g l) (colScale g j))^4 * C^7 :=
  height_from_row_numerator (WholeSquareSixShiftShared.transposed hg) jl
    (fun r h => (transpose_core g r h) ▸ core h r)

/-- Bounding the reduced numerator for any one of the six ordered line
pairs, together with the residual cell sizes, places every root in the box. -/
theorem root_box_of_one_ratio {g : Grid ℤ} (hg : g ∈ candidates) {B C : ℕ}
    (core : ∀ i j, crossGcd g i j ≤ C)
    (pair : ∃ i k : I, i < k ∧ (numerator (rowScale g k) (rowScale g i) ≤ B ∨
      numerator (colScale g k) (colScale g i) ≤ B)) :
    ∀ i j, g i j ∈ Set.Icc (1:ℤ) ((B^4*C^7:ℕ):ℤ) := by
  obtain ⟨i,k,ik,hr|hc⟩ := pair
  all_goals
    have bound : (g 2 2).natAbs ≤ B^4*C^7 := by
      first
      | exact (height_from_row_numerator hg ik core).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr _))
      | exact (height_from_col_numerator hg ik core).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _))
    have z : ((g 2 2).natAbs:ℤ) ≤ ((B^4*C^7:ℕ):ℤ) := by exact_mod_cast bound
    rw [Int.natAbs_of_nonneg (hg.1.2.1 2 2).le] at z
    intro r h
    exact ⟨hg.1.2.1 r h, ((hg.1.2.2.1 r).monotone (Fin.le_last h)).trans
      (((hg.1.2.2.2.1 2).monotone (Fin.le_last r)).trans z)⟩

#print axioms perpendicular_numerator
#print axioms height_from_row_numerator
#print axioms height_from_col_numerator
#print axioms root_box_of_one_ratio

end OMA.SemiMagicCubes.WholeSquareRelativeContentHeight
