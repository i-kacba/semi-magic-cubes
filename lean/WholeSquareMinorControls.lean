import WholeSquareMixedHeight

/-! Elementary bounds and a congruence for the mixed minor. -/
namespace OMA.SemiMagicCubes.WholeSquareMinorControls

open ResearchClaims WholeSquareMixedMinor WholeSquareMixedHeight

private theorem outer_sum (g : Grid ℤ) :
    outer g = m g 0 0 + m g 0 1 + m g 1 0 + m g 1 1 := by
  simp only [outer,m,show (0 : Fin 2).castSucc=0 from rfl,
    show (1 : Fin 2).castSucc=1 from rfl,show (0 : Fin 2).succ=1 from rfl,
    show (1 : Fin 2).succ=2 from rfl]
  ring

/-- Only the four lower bounds, positivity of the minor, and
divisibility of the outer difference are needed. -/
theorem outer_controls_of_mixed {g : Grid ℤ} (lower : ∀ i j, 6 ≤ m g i j)
    (divides : (6 : ℤ) ∣ outer g) (pos : 0 < minor g) :
    30 ≤ outer g ∧ (6 : ℤ) ∣ outer g ∧
      4*minor g ≤ outer g*(outer g-24) := by
  have a := lower 0 0
  have b := lower 0 1
  have c := lower 1 0
  have d := lower 1 1
  have sum := outer_sum g
  have big : 24 < outer g := by
    by_contra! h
    have ea : m g 0 0=6 := by omega
    have eb : m g 0 1=6 := by omega
    have ec : m g 1 0=6 := by omega
    have ed : m g 1 1=6 := by omega
    unfold minor at pos
    rw [ea,eb,ec,ed] at pos
    norm_num at pos
  have other : (36 : ℤ) ≤ m g 0 1*m g 1 0 := by
    simpa using mul_le_mul b c (by decide : (0 : ℤ) ≤ 6) (by omega)
  have product := mul_nonneg
    (by omega : 0 ≤ outer g-12-(m g 0 0+m g 1 1))
    (by omega : 0 ≤ outer g-12+(m g 0 0+m g 1 1))
  refine ⟨by omega,divides,?_⟩
  unfold minor
  nlinarith only [other,product,sq_nonneg (m g 0 0-m g 1 1)]

theorem outer_controls {g : Grid ℤ} (hg : SortedRootGrid g) :
    30 ≤ outer g ∧ (6 : ℤ) ∣ outer g ∧
      4*minor g ≤ outer g*(outer g-24) := by
  apply outer_controls_of_mixed _ _ (minor_pos_int hg)
  · intro i j
    exact SpreadHeight.rectangle_mixed_at_least_six hg
      (by fin_cases i <;> decide : i.castSucc < i.succ)
      (by fin_cases j <;> decide : j.castSucc < j.succ)
  · exact six_dvd_mixed_difference _ _ _ _ (by
      linarith only [AxialSearch.rectangle hg 0 2 0 2])

/-- The cubic evaluation has a constant mixed-minor quotient by the
product of the two Vandermondes. -/
theorem cubic_minor {R : Type} [CommRing R] (A B : Fin 3 → R) :
    minor (fun i j => (A i+B j)^3) = -9*(delta A*delta B) := by
  simp only [minor,m,delta,show (0 : Fin 2).castSucc=0 from rfl,
    show (1 : Fin 2).castSucc=1 from rfl,show (0 : Fin 2).succ=1 from rfl,
    show (1 : Fin 2).succ=2 from rfl]
  ring

/-- Modulo five every residue, including zero, is the cube of its cube. -/
theorem minor_eq_gapProduct_mod_five {g : Grid ℤ} (hg : SixGaps.AdditiveCubes g) :
    ((minor g : ℤ) : ZMod 5) = (SixGaps.gapProduct g : ZMod 5) := by
  let A (i : Fin 3) : ZMod 5 := (g i 0 : ZMod 5)^3
  let B (j : Fin 3) : ZMod 5 := (g 0 j : ZMod 5)^3-(g 0 0 : ZMod 5)^3
  have cube : ∀ x : ZMod 5, x=(x^3)^3 := by decide +kernel
  have cells : (fun i j => (g i j : ZMod 5)) = fun i j => (A i+B j)^3 := by
    funext i j
    have eq := congrArg (fun z : ℤ => (z : ZMod 5)) (hg i j)
    push_cast at eq
    have co : A i+B j=(g i j : ZMod 5)^3 := by
      dsimp [A,B]
      linear_combination -eq
    rw [co]
    exact cube _
  have cm : ((minor g : ℤ) : ZMod 5) = minor (fun i j => (g i j : ZMod 5)) := by
    simp only [minor,m,Int.cast_add,Int.cast_sub,Int.cast_mul]
  have cg : (SixGaps.gapProduct g : ZMod 5) = delta A*delta B := by
    simp only [SixGaps.gapProduct,SixGaps.gap,SixGaps.transpose,Fin.prod_univ_three,
      Int.cast_mul,Int.cast_sub,Int.cast_pow,indexPair,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,delta,A,B]
    ring
  rw [cm,cells,cubic_minor,cg,show (-9 : ZMod 5)=1 by decide,one_mul]

theorem five_dvd_minor_sub_gapProduct {g : Grid ℤ} (hg : SixGaps.AdditiveCubes g) :
    (5 : ℤ) ∣ minor g-SixGaps.gapProduct g := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  rw [Int.cast_sub,minor_eq_gapProduct_mod_five hg,sub_self]

#print axioms outer_controls_of_mixed
#print axioms outer_controls
#print axioms cubic_minor
#print axioms minor_eq_gapProduct_mod_five
#print axioms five_dvd_minor_sub_gapProduct

end OMA.SemiMagicCubes.WholeSquareMinorControls
