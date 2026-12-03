import WholeSquareRamifiedCofactorBudget

/-! Edge and determinant valuations used in the ramified numerator. -/
namespace OMA.SemiMagicCubes.WholeSquareRamifiedNumerator

open ResearchClaims WholeSquareMixedMinor WholeSquareMixedDivisors
open WholeSquareRamifiedCofactor WholeSquarePairContentHeight WholeSquareLineContentHeight
open WholeSquareLocalGapContent
open scoped BigOperators

local notation "v" => padicValInt 3

def gaps (g : Grid ℤ) := ∑ r, v (SixGaps.gap g r)

def Fits (g : Grid ℤ) : Prop :=
  2*v (SixGaps.gapProduct g) ≤ v (rootSteps g)+2*(v (minor g)+v (Matrix.of g).det)

theorem fits_transpose (g : Grid ℤ) : Fits (SixGaps.transpose g) ↔ Fits g := by
  unfold Fits
  rw [minor_transpose,det_transpose,steps_transpose,
    show SixGaps.gapProduct (SixGaps.transpose g)=SixGaps.gapProduct g from mul_comm _ _]

theorem fit_of_axes {g : Grid ℤ} (hg : SortedRootGrid g) {a b : ℕ}
    (A : 2*gaps g≤v (allRootSteps g)+a)
    (B : 2*gaps (SixGaps.transpose g)≤v (allRootSteps (SixGaps.transpose g))+b)
    (C : a+b≤2*(v (minor g)+v (Matrix.of g).det)) : Fits g := by
  have val : v (SixGaps.gapProduct g)=gaps g+gaps (SixGaps.transpose g) :=
    ResidualGapProduct.val_gapProduct hg 3
  unfold Fits
  rw [val,val_steps hg]
  omega

theorem edge_split {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    let a := edgeDepth g r j
    let d := v (step g r j)
    let e := v (SixGaps.gap g r)
    (e=3*a ∧ d=a) ∨ (3*a+2≤e ∧ e=d+2*a+1 ∧
      v (g (indexPair r).1 j)=v (g (indexPair r).2 j)) := by
  let x := g (indexPair r).2 j
  let y := g (indexPair r).1 j
  have x0 : x≠0 := (hg.2.1 _ _).ne'
  have y0 : y≠0 := (hg.2.1 _ _).ne'
  have xy : x≠y := (hg.2.2.2.1 j (ordered r)).ne'
  have base := cube_sub_val x0 y0 xy
  rw [←show SixGaps.gap g r=x^3-y^3 from gap_at hg r j,min_comm] at base
  change v (SixGaps.gap g r)=v (step g r j)+2*edgeDepth g r j+sameLead x y at base
  by_cases h : sameLead x y=0
  · have d := (key x0 y0).2.1 h
    rw [min_comm] at d
    change v (step g r j)=edgeDepth g r j at d
    exact Or.inl ⟨by omega,d⟩
  · have one : sameLead x y=1 := by have := sameLead_le_one x y; omega
    have t := (key x0 y0).2.2 one
    rw [min_comm] at t
    have d : edgeDepth g r j+1≤v (step g r j) := depth_le (sub_ne_zero.mpr xy) t
    have eq : v y=v x := by
      unfold sameLead at one
      split at one
      · rename_i h; exact h.1.symm
      · omega
    exact Or.inr ⟨by omega,by omega,eq⟩

theorem depth_pos {z : ℤ} (nz : z≠0) (h : (3:ℤ)∣z) : 1≤v z := by
  apply depth_le nz
  simpa only [pow_one] using h

theorem mixed_three {g : Grid ℤ} (hg : SortedRootGrid g) (i k j l : Fin 3) :
    (3:ℤ)∣g i j+g k l-g k j-g i l := by
  have A := RootDeterminant.three_dvd_cube_sub (g i j)
  have B := RootDeterminant.three_dvd_cube_sub (g k l)
  have C := RootDeterminant.three_dvd_cube_sub (g k j)
  have D := RootDeterminant.three_dvd_cube_sub (g i l)
  have e := AxialSearch.rectangle hg i k j l
  omega

theorem rect_three {g : Grid ℤ} (hg : SortedRootGrid g) (r s : Fin 3) :
    (3:ℤ)∣(rect g r s).mixed := by
  have e : (rect g r s).mixed = -(g (indexPair r).1 (indexPair s).1+
      g (indexPair r).2 (indexPair s).2-g (indexPair r).2 (indexPair s).1-
      g (indexPair r).1 (indexPair s).2) := by
    unfold rect box Corners.mixed
    ring
  rw [e,dvd_neg]
  exact mixed_three hg (indexPair r).1 (indexPair r).2 (indexPair s).1 (indexPair s).2

theorem minor_two {g : Grid ℤ} (hg : SortedRootGrid g) : 2≤v (minor g) := by
  apply depth_le (minor_pos_int hg).ne'
  rw [← all_minors_eq g 0 0,pow_two]
  exact dvd_sub (mul_dvd_mul (rect_three hg 0 0) (rect_three hg 1 1))
    (mul_dvd_mul (rect_three hg 0 1) (rect_three hg 1 0))

theorem det_one {g : Grid ℤ} (hg : SortedRootGrid g) : 1≤v (Matrix.of g).det := by
  let f : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => g i 0+g 0 j-g 0 0
  have e : f.det=0 := by simp [f,Matrix.det_fin_three]; ring
  have a : ∀ i j, ((3:ℕ):ℤ)∣1*(Matrix.of g) i j-1*f i j := by
    intro i j
    simpa [f,show g i j-(g i 0+g 0 j-g 0 0)=g i j+g 0 0-g 0 j-g i 0 by ring]
      using mixed_three hg i 0 j 0
  have h := CompatibleGap.det_congr (n:=3) a
  exact depth_pos (RootDeterminant.det_pos_int hg).ne' (by simpa [e] using h)

theorem pair_det {g : Grid ℤ} {r s : Fin 3} (rs : r≠s) {A B : ℤ}
    (ha : ∀ j, A∣step g r j) (hb : ∀ j, B∣step g s j) : A*B∣(Matrix.of g).det := by
  let H : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![g 0,step g r,step g s]
  have d : A*B∣H.det := by
    let c : Fin 3 → ℤ := ![1,A,B]
    have f (i j : Fin 3) : c i∣H i j := by
      fin_cases i
      · exact one_dvd _
      · exact ha j
      · exact hb j
    let F : Matrix (Fin 3) (Fin 3) ℤ := fun i j => H i j/c i
    have e : H=Matrix.of (fun i j => c i*F i j) := by
      ext i j
      exact (Int.mul_ediv_cancel' (f i j)).symm
    rw [e,Matrix.det_mul_column,Fin.prod_univ_three]
    simp [c,dvd_mul_right]
  have e : H.det=(Matrix.of g).det ∨ H.det= -(Matrix.of g).det := by
    fin_cases r <;> fin_cases s <;> simp_all [H,step,indexPair,Matrix.det_fin_three] <;>
      first | (left; ring1) | (right; ring1)
  rcases e with e|e
  · rwa [e] at d
  · rwa [e,dvd_neg] at d

theorem pair_det_depth {g : Grid ℤ} (hg : SortedRootGrid g) {r s : Fin 3} (rs : r≠s)
    {a b : ℕ} (ha : ∀ j, a≤v (step g r j)) (hb : ∀ j, b≤v (step g s j)) :
    a+b≤v (Matrix.of g).det := by
  apply depth_le (RootDeterminant.det_pos_int hg).ne'
  rw [pow_add]
  exact pair_det rs (fun j => depth_dvd (ha j)) (fun j => depth_dvd (hb j))

theorem unit_depth_zero {z : ℤ} (h : ¬ (3:ℤ)∣z) : v z=0 := padicValInt.eq_zero_of_not_dvd h

theorem mixed_gap_zero {g : Grid ℤ} (hg : SortedRootGrid g) {r j : Fin 3}
    (h : ((3:ℤ)∣g (indexPair r).1 j) ≠ ((3:ℤ)∣g (indexPair r).2 j)) :
    v (SixGaps.gap g r)=0 := by
  rw [gap_at hg r j]
  apply unit_depth_zero
  intro d
  apply h
  apply propext
  have a := RootDeterminant.three_dvd_cube_sub (g (indexPair r).1 j)
  have b := RootDeterminant.three_dvd_cube_sub (g (indexPair r).2 j)
  omega

theorem omit_ne (c : Fin 3) :
    (indexPair (WholeSquareRamifiedNonunits.complementPair c)).1≠c ∧
      (indexPair (WholeSquareRamifiedNonunits.complementPair c)).2≠c := by decide +revert

theorem contains (c r : Fin 3) (h : r≠WholeSquareRamifiedNonunits.complementPair c) :
    (indexPair r).1=c ∨ (indexPair r).2=c := by
  fin_cases c <;> fin_cases r <;> simp_all [WholeSquareRamifiedNonunits.complementPair,indexPair]

theorem other_eq (c j : Fin 3) (h : j≠c) :
    j=(indexPair (WholeSquareRamifiedNonunits.complementPair c)).1 ∨
      j=(indexPair (WholeSquareRamifiedNonunits.complementPair c)).2 := by
  fin_cases c <;> fin_cases j <;> simp_all [WholeSquareRamifiedNonunits.complementPair,indexPair]

theorem sum_gap_single {g : Grid ℤ} (r : Fin 3)
    (h : ∀ s≠r, v (SixGaps.gap g s)=0) : gaps g=v (SixGaps.gap g r) := by
  unfold gaps
  exact Finset.sum_eq_single r (fun s _ hs => h s hs) (by simp)

theorem step_sum_le {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    (∑ j, v (step g r j))≤v (allRootSteps g) := by
  rw [(val_axis hg).2]
  exact Finset.single_le_sum (f:=fun r => ∑ j, v (step g r j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

#print axioms edge_split
#print axioms minor_two
#print axioms det_one
#print axioms pair_det_depth
#print axioms mixed_gap_zero

end OMA.SemiMagicCubes.WholeSquareRamifiedNumerator
