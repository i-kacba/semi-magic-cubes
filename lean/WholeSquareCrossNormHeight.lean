import WholeSquareCrossNormDepth
import WholeSquareNumeratorNormSaving

/-! The crossed rectangle norm budget converts to a uniform height bound. -/
namespace OMA.SemiMagicCubes.WholeSquareCrossNormHeight

open ResearchClaims WholeSquareCrossNormCoupling
open WholeSquareNumeratorNormMedian WholeSquareQuarticNumerator WholeSquarePhasePartition
open SixGapSharpness (indexPair)
open scoped BigOperators

private abbrev I := Fin 3

def boxNorm (g : Grid ℤ) (i j : I) :=
  Q (g (indexPair i).1 (indexPair j).1*g (indexPair i).2 (indexPair j).2)
    (g (indexPair i).1 (indexPair j).2*g (indexPair i).2 (indexPair j).1)

def boxMinor (g : Grid ℤ) (i j : I) :=
  -X (g (indexPair i).1 (indexPair j).1) (g (indexPair i).1 (indexPair j).2)
    (g (indexPair i).2 (indexPair j).1) (g (indexPair i).2 (indexPair j).2)

def crossNorms (g : Grid ℤ) := ∏ i : I, ∏ j : I, boxNorm g i j

def crossMinors (g : Grid ℤ) := ∏ i : I, ∏ j : I, boxMinor g i j

theorem box_budget {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    boxMinor g i j * boxNorm g i j = SixGaps.gap g i * SixGaps.gap (SixGaps.transpose g) j := by
  have e : g (indexPair i).1 (indexPair j).1 ^ 3 + g (indexPair i).2 (indexPair j).2 ^ 3 =
      g (indexPair i).1 (indexPair j).2 ^ 3 + g (indexPair i).2 (indexPair j).1 ^ 3 := by
    linarith only [AxialSearch.rectangle hg (indexPair i).1 (indexPair i).2 (indexPair j).1 (indexPair j).2]
  rw [boxMinor,boxNorm,neg_mul,(cube_identities e).1,gap_eq_cubes hg i (indexPair j).1,
    gap_eq_cubes (g:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) j (indexPair i).1]
  unfold SixGaps.transpose
  ring

theorem boxNorm_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) : 0 < boxNorm g i j := by
  have a := hg.2.1 (indexPair i).1 (indexPair j).1
  have b := hg.2.1 (indexPair i).1 (indexPair j).2
  have c := hg.2.1 (indexPair i).2 (indexPair j).1
  have d := hg.2.1 (indexPair i).2 (indexPair j).2
  unfold boxNorm Q
  positivity

theorem boxMinor_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) : 0 < boxMinor g i j :=
  pos_of_mul_pos_left (box_budget hg i j ▸ mul_pos (ResidualGapProduct.gap_pos hg i).1
    (ResidualGapProduct.gap_pos (AxialSearch.transpose_grid hg) j).1) (boxNorm_pos hg i j).le

theorem cube_budget {g : Grid ℤ} (hg : SortedRootGrid g) :
    crossMinors g * crossNorms g = SixGaps.gapProduct g ^ 3 := by
  unfold crossMinors crossNorms
  simp only [← Finset.prod_mul_distrib]
  simp_rw [box_budget hg]
  simp only [SixGaps.gapProduct,Fin.prod_univ_three]
  ring

theorem norm_step_identity {g : Grid ℤ} (hg : SortedRootGrid g) :
    packet g * SixGaps.gapProduct g = allNorms g * stepGcds g := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) :
      WholeSquareLineContentHeight.allRootSteps f * (∏ i : I, ∏ j : I, (q f i j : ℤ)) =
        (∏ r : I, SixGaps.gap f r)^3 := by
    rw [show WholeSquareLineContentHeight.allRootSteps f = ∏ i : I, ∏ j : I, (d f i j : ℤ) by
      simp [WholeSquareLineContentHeight.allRootSteps,WholeSquareLineContentHeight.rootStepProduct,d_cast hf,Fin.prod_univ_three,indexPair]]
    rw [← Finset.prod_mul_distrib,← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_mul_distrib]
    have eq (j : I) : (d f i j : ℤ)*(q f i j : ℤ)=SixGaps.gap f i := by
      rw [d_cast hf,q_cast hf,gap_eq_cubes hf i j]
      ring
    simp_rw [eq,Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have initial : WholeSquarePairContentHeight.rootSteps g * allNorms g =
      (SixGaps.gapProduct g)^3 := by
    unfold WholeSquarePairContentHeight.rootSteps allNorms both SixGaps.gapProduct
    calc
      _ = (WholeSquareLineContentHeight.allRootSteps g * (∏ i : I, ∏ j : I, (q g i j : ℤ))) *
          (WholeSquareLineContentHeight.allRootSteps (SixGaps.transpose g) *
            (∏ i : I, ∏ j : I, (q (SixGaps.transpose g) i j : ℤ))) := by ring
      _ = _ := by rw [axis hg,axis (f:=SixGaps.transpose g) (AxialSearch.transpose_grid hg),mul_pow]
  apply mul_left_cancel₀ (WholeSquareRamifiedCofactor.steps_pos hg).ne'
  linear_combination -(SixGaps.gapProduct g) * full_step_balance hg +
    -stepGcds g * initial

private def rootEnvelope (g : Grid ℤ) :=
  ∏ i : I, ∏ j : I, g i j ^ (2*(i.val+j.val))

private def rootFloor (g : Grid ℤ) :=
  ∏ i : I, ∏ j : I, g i j ^ (4*(i.val+j.val-i.val*j.val))

theorem all_norms_upper {g : Grid ℤ} (hg : SortedRootGrid g) :
    allNorms g ≤ 3^18 * rootEnvelope g := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) :
      (∏ i : I, ∏ j : I, (q f i j : ℤ)) ≤ ∏ i : I, ∏ j : I, 3 * f (indexPair i).2 j ^ 2 := by
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro i _
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro j _
    rw [q_cast hf]
    have pos := hf.2.1 (indexPair i).1 j
    have le := (hf.2.2.2.1 j).monotone (show (indexPair i).1 ≤ (indexPair i).2 by fin_cases i <;> decide)
    nlinarith only [pow_le_pow_left₀ pos.le le 2, mul_le_mul_of_nonneg_right le
      (hf.2.1 (indexPair i).2 j).le]
  have cap := mul_le_mul (axis hg) (axis (AxialSearch.transpose_grid hg))
    (show 0≤∏ i : I, ∏ j : I, (q (SixGaps.transpose g) i j : ℤ) by positivity)
    (show 0≤∏ i : I, ∏ j : I, 3 * g (indexPair i).2 j ^ 2 by positivity)
  unfold allNorms both
  refine cap.trans_eq ?_
  unfold rootEnvelope
  simp only [Fin.prod_univ_three]
  simp [indexPair]
  ring

theorem cross_norms_lower {g : Grid ℤ} (hg : SortedRootGrid g) :
    rootFloor g ≤ crossNorms g := by
  let opp (i j : I) := (g (indexPair i).1 (indexPair j).2 * g (indexPair i).2 (indexPair j).1)^2
  have lo : (∏ i : I, ∏ j : I, opp i j) ≤ crossNorms g := by
    apply Finset.prod_le_prod (fun _ _ => by dsimp [opp]; positivity)
    intro i _
    apply Finset.prod_le_prod (fun _ _ => by dsimp [opp]; positivity)
    intro j _
    dsimp [opp,boxNorm,Q]
    have h₁ := hg.2.1 (indexPair i).1 (indexPair j).1
    have h₂ := hg.2.1 (indexPair i).2 (indexPair j).2
    have h₃ := hg.2.1 (indexPair i).1 (indexPair j).2
    have h₄ := hg.2.1 (indexPair i).2 (indexPair j).1
    have h : 0 ≤ g (indexPair i).1 (indexPair j).1 * g (indexPair i).2 (indexPair j).2 *
      (g (indexPair i).1 (indexPair j).2 * g (indexPair i).2 (indexPair j).1) := by positivity
    linarith only [h, sq_nonneg (g (indexPair i).1 (indexPair j).1*g (indexPair i).2 (indexPair j).2)]
  refine le_trans (le_of_eq ?_) lo
  unfold rootFloor
  simp only [Fin.prod_univ_three]
  simp [opp,indexPair]
  ring

/-- An arithmetic budget for the crossed norm product gives a bound
valid for any positive shape, without a lower bound for the smallest root. -/
theorem height_of_budget {g : Grid ℤ} (hg : SortedRootGrid g) {A : ℤ} (nonneg : 0 ≤ A)
    (budget : A * crossNorms g ^ 2 ≤ allNorms g ^ 7) :
    A ≤ 3^126 * g 2 2 ^ 180 := by
  let W := ∏ i : I, ∏ j : I, g i j ^ (6*(i.val+j.val)+8*i.val*j.val)
  have top (i j : I) : g i j ≤ g 2 2 :=
    ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))
  have wp : W ≤ g 2 2 ^ 180 := by
    have h : W ≤ ∏ i : I, ∏ j : I, g 2 2 ^ (6*(i.val+j.val)+8*i.val*j.val) := by
      apply Finset.prod_le_prod (fun i _ => Finset.prod_nonneg (fun j _ => pow_nonneg (hg.2.1 i j).le _))
      intro i _
      apply Finset.prod_le_prod (fun j _ => pow_nonneg (hg.2.1 i j).le _)
      intro j _
      exact pow_le_pow_left₀ (hg.2.1 i j).le (top i j) _
    refine h.trans_eq ?_
    simp only [Fin.prod_univ_three]
    norm_num
    ring
  have floorpos : 0 < rootFloor g :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => pow_pos (hg.2.1 i j) _
  have normpos : 0 < allNorms g := by
    unfold allNorms both
    have axis {f : Grid ℤ} (hf : SortedRootGrid f) :
        0 < ∏ i : I, ∏ j : I, (q f i j : ℤ) :=
      Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
        Int.natCast_pos.mpr (Nat.pos_of_ne_zero (pair_nz hf i j).2)
    exact mul_pos (axis hg) (axis (AxialSearch.transpose_grid hg))
  have combine : (3^18*rootEnvelope g)^7 = (3^126*W)*rootFloor g ^ 2 := by
    unfold rootEnvelope rootFloor W
    simp only [Fin.prod_univ_three]
    norm_num
    ring
  apply le_of_mul_le_mul_right _ (pow_pos floorpos 2)
  calc
    _ ≤ A * crossNorms g ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ floorpos.le (cross_norms_lower hg) 2) nonneg
    _ ≤ allNorms g ^7 := budget
    _ ≤ (3^18*rootEnvelope g)^7 := pow_le_pow_left₀ normpos.le (all_norms_upper hg) 7
    _ = (3^126*W)*rootFloor g ^ 2 := combine
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wp (by positivity)) (by positivity)

#print axioms cube_budget
#print axioms norm_step_identity
#print axioms all_norms_upper
#print axioms cross_norms_lower
#print axioms height_of_budget

end OMA.SemiMagicCubes.WholeSquareCrossNormHeight
