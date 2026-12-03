import WholeSquareOmittedGapNumerator

/-! Opposite norm blocks for the five-gap numerator. -/
namespace OMA.SemiMagicCubes.WholeSquareOmittedGapNorm

open ResearchClaims WholeSquareQuarticNumerator WholeSquareOmittedGapNumerator
open WholeSquareFaceNormCofactor WholeSquareFaceNormJoint
open WholeSquareMixedMinor WholeSquarePairContentHeight
open WholeSquareRamifiedCofactor (steps_pos steps_transpose minor_transpose det_transpose)
open WholeSquareRamifiedNonunits (complementPair)
open WholeSquareCubicSlopeDet (next prev next_zero next_one next_two prev_zero prev_one prev_two)
open WholeSquareGapRemainder (remainder)
open scoped BigOperators

def across (g : Grid ℤ) (j : Fin 3) : ℤ := SixGaps.gap (SixGaps.transpose g) (complementPair j)

def normReading (g : Grid ℤ) (i j : Fin 3) : ℤ := vertical g i*normBlock g i j

private theorem vertical_square (g : Grid ℤ) (i : Fin 3) :
    (vertical g i)^2=(SixGaps.gap g (complementPair i))^2 := by
  fin_cases i <;> simp [vertical,complementPair,SixGaps.gap,indexPair,
    next_zero,next_one,next_two,prev_zero,prev_one,prev_two]
  all_goals ring

private theorem face_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) : 0<faceNorm g i j := by
  have a : 0<diag g i j := mul_pos (hg.2.1 _ _) (hg.2.1 _ _)
  have b : 0<anti g i j := mul_pos (hg.2.1 _ _) (hg.2.1 _ _)
  change 0<(diag g i j)^2+diag g i j*anti g i j+(anti g i j)^2
  positivity

private theorem reading_nonzero {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    normReading g i j≠0 := by
  have v : vertical g i≠0 := by
    intro e
    have h := vertical_square g i
    rw [e,zero_pow (by decide : 2≠0)] at h
    exact (pow_pos (ResidualGapProduct.gap_pos hg (complementPair i)).1 2).ne' h.symm
  exact mul_ne_zero v (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (face_pos hg _ _).ne' (face_pos hg _ _).ne') (face_pos hg _ _).ne') (face_pos hg _ _).ne')

theorem across_factor {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    (Matrix.of g).det ^ 2*(normReading g i j)^2=
      (SixGaps.gapProduct g / across g j)^2*(dividedMinor g i j)^2 := by
  let H := across g j
  let F := SixGaps.gapProduct g / H
  let D := (Matrix.of g).det
  let A := normReading g i j
  let B := dividedMinor g i j
  obtain ⟨hp,_,hd⟩ := gap_data hg (axial_transpose (axial_gap (g:=SixGaps.transpose g) (complementPair j)))
  change 0<H at hp
  have e : H*F=SixGaps.gapProduct g := Int.mul_ediv_cancel' hd
  have h : (horizontal g j)^2=H^2 := vertical_square (SixGaps.transpose g) j
  have cross : D*(horizontal g j*A)=(H*F)*B := by
    have w : horizontal g j*A=weighted g i j := by
      dsimp [A,weighted,WholeSquareFaceNormJoint.omitted,normReading]
      ring
    rw [e,w]
    exact cancelled hg i j
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
  calc
    H^2*(D^2*A^2) = (D*(horizontal g j*A))^2 := by rw [←h]; ring
    _ = ((H*F)*B)^2 := by rw [cross]
    _ = H^2*(F^2*B^2) := by ring

/-- Every pivot on the omitted face column gives the same reduced numerator.
The determinant is eliminated using the divided norm minor. -/
theorem norm_omitted {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    WholeSquareOmittedGapNumerator.omitted g (across g j)=
      remainder ((normReading g i j)^2)
        ((dividedMinor g i j)^2*(minor g)^2*rootSteps g) := by
  let H := across g j
  let F := SixGaps.gapProduct g / H
  let A := normReading g i j
  let B := dividedMinor g i j
  let K := minor g
  let D := (Matrix.of g).det
  let J := rootSteps g
  obtain ⟨hp,_,hd⟩ := gap_data hg (axial_transpose (axial_gap (g:=SixGaps.transpose g) (complementPair j)))
  change 0<H at hp
  have e : H*F=SixGaps.gapProduct g := Int.mul_ediv_cancel' hd
  have fp : 0<F := pos_of_mul_pos_right (e.symm ▸ ResidualGapProduct.gapProduct_pos hg) hp.le
  have ap : 0<A^2 := sq_pos_of_ne_zero (reading_nonzero hg i j)
  have dp : 0<D := RootDeterminant.det_pos_int hg
  have kp : 0<K := minor_pos_int hg
  have jp : 0<J := steps_pos hg
  have eq : D^2*A^2=F^2*B^2 := across_factor hg i j
  have b0 : B≠0 := by
    intro z
    rw [z,zero_pow (by decide : 2≠0),mul_zero] at eq
    exact (mul_pos (pow_pos dp 2) ap).ne' eq
  have w : 0<weight g := mul_pos (pow_pos (mul_pos kp dp) 2) jp
  have r : 0<B^2*K^2*J := mul_pos (mul_pos (sq_pos_of_ne_zero b0) (pow_pos kp 2)) jp
  change remainder (F^2) (weight g)=remainder (A^2) (B^2*K^2*J)
  apply same_remainder (pow_pos fp 2) ap _ w.ne' r.ne'
  calc
    F^2*(B^2*K^2*J) = (F^2*B^2)*K^2*J := by ring
    _ = A^2*weight g := by rw [←eq]; unfold weight; dsimp [K,D,J]; ring

def columnGcd (f : Fin 3 → ℤ) : ℤ := (Finset.univ.gcd fun i => (f i).natAbs : ℕ)

private theorem column_scale {c : ℤ} (cn : 0≤c) (f : Fin 3 → ℤ) :
    columnGcd (fun i => c*f i)=c*columnGcd f := by
  simp only [columnGcd,Int.natAbs_mul,Finset.gcd_mul_left,normalize_eq,Nat.cast_mul,
    Int.natAbs_of_nonneg cn]

private theorem column_pos {f : Fin 3 → ℤ} (h : f 0≠0) : 0<columnGcd f :=
  Int.natCast_pos.mpr (Nat.pos_of_dvd_of_pos
    (Finset.gcd_dvd (f:=fun i => (f i).natAbs) (Finset.mem_univ 0)) (Int.natAbs_pos.mpr h))

/-- Taking common divisors over all three pivots commutes with the exact
norm reduction, even when the minimizing pivot depends on the prime. -/
theorem norm_column_exact {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) :
    WholeSquareOmittedGapNumerator.omitted g (across g j)=
      remainder (columnGcd (fun i => (normReading g i j)^2))
        (columnGcd (fun i => (dividedMinor g i j)^2)*(minor g)^2*rootSteps g) := by
  let F := SixGaps.gapProduct g / across g j
  let D := (Matrix.of g).det
  let A (i : Fin 3) := (normReading g i j)^2
  let B (i : Fin 3) := (dividedMinor g i j)^2
  obtain ⟨hp,_,hd⟩ := gap_data hg (axial_transpose (axial_gap (g:=SixGaps.transpose g) (complementPair j)))
  have f : across g j*F=SixGaps.gapProduct g := Int.mul_ediv_cancel' hd
  have fp : 0<F := pos_of_mul_pos_right (f.symm ▸ ResidualGapProduct.gapProduct_pos hg) hp.le
  have ap : 0<A 0 := sq_pos_of_ne_zero (reading_nonzero hg 0 j)
  have dp : 0<D := RootDeterminant.det_pos_int hg
  have kp := minor_pos_int hg
  have jp := steps_pos hg
  have e (i : Fin 3) : D^2*A i=F^2*B i := across_factor hg i j
  have e' := congrArg columnGcd (funext e)
  rw [column_scale (sq_nonneg D),column_scale (sq_nonneg F)] at e'
  have bp : 0<B 0 := pos_of_mul_pos_right (e 0 ▸ mul_pos (pow_pos dp 2) ap) (sq_nonneg F)
  have w : 0<weight g := mul_pos (pow_pos (mul_pos kp dp) 2) jp
  have t : 0<columnGcd B*(minor g)^2*rootSteps g :=
    mul_pos (mul_pos (column_pos bp.ne') (pow_pos kp 2)) jp
  change remainder (F^2) (weight g)=remainder (columnGcd A) (columnGcd B*(minor g)^2*rootSteps g)
  apply same_remainder (pow_pos fp 2) (column_pos ap.ne') _ w.ne' t.ne'
  calc
    _ = (F^2*columnGcd B)*(minor g)^2*rootSteps g := by ring
    _ = columnGcd A*weight g := by rw [←e']; unfold weight; dsimp [D]; ring

theorem norm_column_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) :
    WholeSquareOmittedGapNumerator.omitted g (across g j) ∣ columnGcd (fun i => (normReading g i j)^2) := by
  rw [norm_column_exact hg j]
  exact ⟨_,(Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)).symm⟩

theorem transpose_omitted (g : Grid ℤ) (H : ℤ) :
    WholeSquareOmittedGapNumerator.omitted (SixGaps.transpose g) H=
      WholeSquareOmittedGapNumerator.omitted g H := by
  unfold WholeSquareOmittedGapNumerator.omitted weight
  rw [minor_transpose,det_transpose,steps_transpose,
    show SixGaps.gapProduct (SixGaps.transpose g)=SixGaps.gapProduct g from mul_comm _ _]

#print axioms across_factor
#print axioms norm_omitted
#print axioms norm_column_exact
#print axioms norm_column_dvd
#print axioms transpose_omitted

end OMA.SemiMagicCubes.WholeSquareOmittedGapNorm
