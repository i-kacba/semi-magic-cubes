import WholeSquarePhaseSizePartition
import WholeSquareRamifiedCofactorBudget

/-! Endpoint-sensitive estimates for the common quadratic-norm contents. -/
namespace OMA.SemiMagicCubes.WholeSquareTransverseNorm

open ResearchClaims WholeSquareSplitPhase WholeSquarePhaseSize
open MixedGapObstruction (quad)

private theorem pair_order (r : Fin 3) : (indexPair r).1 < (indexPair r).2 := by
  fin_cases r <;> decide

private theorem norm_dvd (g : Grid ℤ) (r j : Fin 3) : normContent g r ∣ rowNorm g r j := by
  fin_cases j
  · exact Int.gcd_dvd_left _ _
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)

private theorem certificate_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < normCertificate g := by
  apply Finset.prod_pos
  intro r _
  have root₁ := hg.2.1 (indexPair r).1 0
  have root₂ := hg.2.1 (indexPair r).2 0
  have np : 0 < rowNorm g r 0 := by unfold rowNorm quad; positivity
  unfold normContent
  exact_mod_cast Int.gcd_pos_of_ne_zero_left _ np.ne'

/-- Along a fixed transverse gap the root increments decrease as the
starting roots increase. -/
theorem step_antitone {g : Grid ℤ} (hg : SortedRootGrid g) {i k j l : Fin 3}
    (ik : i < k) (jl : j < l) : g k l - g k j < g i l - g i j := by
  have h := mixed_difference_pos (g i j) (g i l) (g k j) (g k l)
    (hg.2.1 i j) (hg.2.2.1 i jl) (hg.2.2.2.1 j ik)
    (by linarith only [AxialSearch.rectangle hg i k j l])
  linarith only [h]

/-- Each content divides the positive difference of its two norms. The
upper endpoint of this pair and its two widths suffice to bound the difference. -/
theorem pair_bound {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) {j l : Fin 3} (jl : j < l) :
    let i := (indexPair r).1
    let k := (indexPair r).2
    let d₁ := g i l - g i j
    let d₂ := g k l - g k j
    normContent g r ∣ rowNorm g r l - rowNorm g r j ∧
      normContent g r ≤ rowNorm g r l - rowNorm g r j ∧
      rowNorm g r l - rowNorm g r j ≤ 3 * g k l * (d₁+d₂) ∧
      3 * g k l * (d₁+d₂) < 6 * g k l * d₁ := by
  let i := (indexPair r).1
  let k := (indexPair r).2
  let x := g i j
  let y := g k j
  let X := g i l
  let Y := g k l
  let a := X-x
  let b := Y-y
  have ap : 0 < a := sub_pos.mpr (hg.2.2.1 i jl)
  have bp : 0 < b := sub_pos.mpr (hg.2.2.1 k jl)
  have Yp : 0 < Y := hg.2.1 k l
  have ik : i < k := pair_order r
  have xX : x ≤ X := (hg.2.2.1 i jl).le
  have XY : X ≤ Y := (hg.2.2.2.1 l ik).le
  have yY : y ≤ Y := (hg.2.2.1 k jl).le
  have dif := dvd_sub (norm_dvd g r l) (norm_dvd g r j)
  refine ⟨dif, Int.le_of_dvd (sub_pos.mpr (norm_strictMono hg r jl)) dif, ?_, ?_⟩
  · change quad X Y - quad x y ≤ 3*Y*(a+b)
    calc
      _ = (X+x+Y)*a + (Y+y+x)*b := by unfold quad; dsimp only [a,b]; ring
      _ ≤ (3*Y)*a + (3*Y)*b := add_le_add
        (mul_le_mul_of_nonneg_right (by linarith only [xX,XY]) ap.le)
        (mul_le_mul_of_nonneg_right (by linarith only [xX,XY,yY]) bp.le)
      _ = _ := by ring
  · change 3*Y*(a+b) < 6*Y*a
    have ba : b < a := step_antitone hg ik jl
    calc
      _ < 3*Y*(a+a) := mul_lt_mul_of_pos_left (by linarith only [ba]) (by positivity)
      _ = _ := by ring

theorem transverse_product {g : Grid ℤ} (hg : SortedRootGrid g) {j l : Fin 3} (jl : j < l) :
    let d (i : Fin 3) := g i l - g i j
    normCertificate g ≤ 216*g 1 l*(g 2 l)^2*(d 0)^2*d 1 := by
  let y (i : Fin 3) := g i l
  let d (i : Fin 3) := g i l - g i j
  have hp (i : Fin 3) : 0 < y i := hg.2.1 i l
  have dp (i : Fin 3) : 0 < d i := sub_pos.mpr (hg.2.2.1 i jl)
  have b (r : Fin 3) : normContent g r ≤
      6*y (indexPair r).2*d (indexPair r).1 := by
    obtain ⟨_,hl,hm,hu⟩ := pair_bound hg r jl
    exact hl.trans (hm.trans_lt hu).le
  have np (r : Fin 3) : 0 ≤ normContent g r := by unfold normContent; positivity
  have b₀ : normContent g 0 ≤ 6*y 1*d 0 := b 0
  have b₁ : normContent g 1 ≤ 6*y 2*d 0 := b 1
  have b₂ : normContent g 2 ≤ 6*y 2*d 1 := b 2
  have rp₀ : 0 ≤ 6*y 1*d 0 := mul_nonneg (mul_nonneg (by decide) (hp 1).le) (dp 0).le
  have rp₁ : 0 ≤ 6*y 2*d 0 := mul_nonneg (mul_nonneg (by decide) (hp 2).le) (dp 0).le
  change normCertificate g ≤ 216*y 1*(y 2)^2*(d 0)^2*d 1
  unfold normCertificate
  rw [Fin.prod_univ_three]
  calc
    _ ≤ (6*y 1*d 0)*(6*y 2*d 0)*(6*y 2*d 1) :=
      mul_le_mul (mul_le_mul b₀ b₁ (np 1) rp₀) b₂ (np 2) (mul_nonneg rp₀ rp₁)
    _ = _ := by ring

theorem transverse_cube {g : Grid ℤ} (hg : SortedRootGrid g) {j l : Fin 3} (jl : j < l) :
    (normCertificate g)^3 < 216^3 * (g 0 l^3-g 0 j^3)^7 := by
  let y (i : Fin 3) := g i l
  let d (i : Fin 3) := g i l - g i j
  let H := g 0 l^3-g 0 j^3
  have yp (i : Fin 3) : 0 < y i := hg.2.1 i l
  have dp (i : Fin 3) : 0 < d i := sub_pos.mpr (hg.2.2.1 i jl)
  have same (i : Fin 3) : y i ^ 3-(g i j)^3 = H := by
    dsimp only [y,H]
    linarith only [AxialSearch.rectangle hg 0 i j l]
  have y₂ : (y 2)^2 < H :=
    (AxialSearch.square_lt_cube_gap (hg.2.1 2 j) (hg.2.2.1 2 jl)).trans_eq (same 2)
  have hp : 0 < H := (sq_nonneg _).trans_lt y₂
  have d₀ : (d 0)^3 < H := by
    have h := mul_pos (mul_pos (hg.2.1 0 j) (hg.2.1 0 l)) (dp 0)
    dsimp only [d] at h
    dsimp only [d]
    nlinarith only [same 0, h]
  have y₁d₁ : ((y 1)*(d 1))^3 < H^2 := by
    have fact : (y 1)^2 * d 1 < H := by
      have h := mul_pos (dp 1) (add_pos (mul_pos (hg.2.1 1 j) (yp 1)) (pow_pos (hg.2.1 1 j) 2))
      dsimp only [d,y] at h ⊢
      nlinarith only [h, same 1]
    have dlt : d 1 < y 1 := sub_lt_self _ (hg.2.1 1 j)
    calc
      _ = ((y 1)^3*(d 1)^2)*d 1 := by ring
      _ < ((y 1)^3*(d 1)^2)*y 1 :=
        mul_lt_mul_of_pos_left dlt (mul_pos (pow_pos (yp 1) 3) (pow_pos (dp 1) 2))
      _ = ((y 1)^2*d 1)^2 := by ring
      _ < _ := pow_lt_pow_left₀ fact (mul_nonneg (sq_nonneg _) (dp 1).le) (by decide)
  have a : ((y 2)^2)^3 < H^3 := pow_lt_pow_left₀ y₂ (sq_nonneg _) (by decide)
  have b : ((d 0)^3)^2 < H^2 :=
    pow_lt_pow_left₀ d₀ (pow_nonneg (dp 0).le 3) (by decide)
  have a0 := pow_nonneg (sq_nonneg (y 2)) 3
  have b0 := sq_nonneg ((d 0)^3)
  have ab := mul_lt_mul'' a b a0 b0
  have abc := mul_lt_mul'' ab y₁d₁
    (mul_nonneg a0 b0) (pow_nonneg (mul_pos (yp 1) (dp 1)).le 3)
  calc
    _ ≤ (216*y 1*(y 2)^2*(d 0)^2*d 1)^3 :=
      pow_le_pow_left₀ (certificate_pos hg).le (transverse_product hg jl) 3
    _ = 216^3 * (((y 2)^2)^3*((d 0)^3)^2*((y 1)*(d 1))^3) := by ring
    _ < 216^3 * (H^3*H^2*H^2) := mul_lt_mul_of_pos_left abc (by decide)
    _ = _ := by ring

private theorem joint_for_vertical {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    (normCertificate g * normCertificate (SixGaps.transpose g))^3 <
      7776^3 * (g 2 2)^6 * (SixGaps.gap g r)^13 := by
  let H := SixGaps.gap g r
  let Z := g 2 2
  let a := normCertificate g
  let b := normCertificate (SixGaps.transpose g)
  have ap : 0 < a := certificate_pos hg
  have ht := AxialSearch.transpose_grid hg
  have bp : 0 < b := certificate_pos ht
  have zp : 0 < Z := hg.2.1 2 2
  have hp : 0 < H := (ResidualGapProduct.gap_pos hg r).1
  have v : a^3 < (36*Z^2*H^2)^3 :=
    pow_lt_pow_left₀ (norm_vertical hg r) ap.le (by decide)
  have h : b^3 < 216^3*H^7 := transverse_cube ht (pair_order r)
  calc
    _ = a^3*b^3 := mul_pow _ _ _
    _ < (36*Z^2*H^2)^3 * (216^3*H^7) := mul_lt_mul'' v h (by positivity) (by positivity)
    _ = _ := by ring

/-- The two axes share the same gap. The transversal bound and the parallel
bound can be applied simultaneously before discarding the endpoints. -/
theorem joint_cube {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ}
    (axis : WholeSquarePrimitiveFiniteness.Axial g H) :
    (normCertificate g * normCertificate (SixGaps.transpose g))^3 <
      7776^3 * (g 2 2)^6 * H^13 := by
  obtain ⟨j,l,jl,h | h⟩ := axis
  all_goals
    obtain ⟨r, hr⟩ := (by decide : ∀ j l : Fin 3, j < l → ∃ r, indexPair r = (j,l)) j l jl
  · have eq : H = SixGaps.gap (SixGaps.transpose g) r := by
      rw [h,SixGaps.gap,hr]
      rfl
    rw [eq]
    have bound := joint_for_vertical (AxialSearch.transpose_grid hg) r
    change (normCertificate (SixGaps.transpose g) * normCertificate g)^3 <
      7776^3 * (g 2 2)^6 * (SixGaps.gap (SixGaps.transpose g) r)^13 at bound
    rwa [mul_comm (normCertificate g) (normCertificate (SixGaps.transpose g))]
  · have eq : H = SixGaps.gap g r := by rw [h,SixGaps.gap,hr]
    rw [eq]
    exact joint_for_vertical hg r

/-- This bounds the measured portions on the two nonordinary split supports
at the same time. The input may be any actual cofactor dividing the six gaps. -/
theorem selected_joint_cube {g : Grid ℤ} (hg : SortedRootGrid g) {H N : ℤ}
    (axis : WholeSquarePrimitiveFiniteness.Axial g H) (hN : N ∣ SixGaps.gapProduct g)
    (S T : Finset ℕ) (ps : ∀ p ∈ S, p.Prime) (pt : ∀ p ∈ T, p.Prime)
    (hs : ∀ p ∈ S, NoTrivial p g) (ht : ∀ p ∈ T, NoTrivial p (SixGaps.transpose g)) :
    (selectedPart N (S ∪ T))^3 < 7776^3 * (g 2 2)^6 * H^13 := by
  have hgt := AxialSearch.transpose_grid hg
  have teq : SixGaps.gapProduct (SixGaps.transpose g) = SixGaps.gapProduct g := mul_comm _ _
  have a := no_trivial_content hg hN S ps hs
  have b := no_trivial_content hgt (teq.symm ▸ hN) T pt ht
  have pos (U : Finset ℕ) : 0 ≤ selectedPart N U :=
    Finset.prod_nonneg fun p _ => pow_nonneg (by positivity) _
  have prod := mul_le_mul (Int.le_of_dvd (certificate_pos hg) a)
    (Int.le_of_dvd (certificate_pos hgt) b) (pos T) (certificate_pos hg).le
  have disj : Disjoint S T := Finset.disjoint_left.mpr fun p hp hq => by
    obtain ⟨r,vr,_⟩ := hs p hp
    obtain ⟨s,tr,_⟩ := ht p hq
    exact vr.2.2 s tr.1
  rw [show selectedPart N (S ∪ T) = selectedPart N S * selectedPart N T by
    unfold selectedPart
    exact Finset.prod_union disj]
  exact (pow_le_pow_left₀ (mul_nonneg (pos S) (pos T)) prod 3).trans_lt (joint_cube hg axis)

open WholeSquareTwoAgreementResidual WholeSquareDoubleLineCofactorAspect
open WholeSquareRamifiedCofactor WholeSquareMixedVandermonde

/-- In the split cofactor itself, the selected nonordinary portions on the
two axes satisfy the same endpoint estimate at their actual depths. -/
theorem selected_split_joint_cube {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ}
    (axis : WholeSquarePrimitiveFiniteness.Axial g H) (U S T : Finset ℕ)
    (ps : ∀ p ∈ S, p.Prime) (pt : ∀ p ∈ T, p.Prime)
    (hs : ∀ p ∈ S, NoTrivial p g) (ht : ∀ p ∈ T, NoTrivial p (SixGaps.transpose g)) :
    (selectedPart (splitCofactor g U) (S ∪ T))^3 < 7776^3 * (g 2 2)^6 * H^13 := by
  have sq : splitCofactor g U ∣ afterInert g U := ⟨_,(split_factor g U).symm⟩
  have qe : afterInert g U ∣ cofactor g U := ⟨_,(after_inert_factor g U).symm⟩
  have eR : cofactor g U ∣ residual g :=
    ⟨_,(Int.ediv_mul_cancel (Int.gcd_dvd_left (residual g) (multiplier g U))).symm⟩
  have rΔ : residual g ∣ SixGaps.gapProduct g := by
    rw [residual_factor]
    exact dvd_mul_left _ _
  exact selected_joint_cube hg axis (sq.trans (qe.trans (eR.trans rΔ))) S T ps pt hs ht

#print axioms step_antitone
#print axioms pair_bound
#print axioms transverse_product
#print axioms transverse_cube
#print axioms joint_cube
#print axioms selected_joint_cube
#print axioms selected_split_joint_cube

end OMA.SemiMagicCubes.WholeSquareTransverseNorm
