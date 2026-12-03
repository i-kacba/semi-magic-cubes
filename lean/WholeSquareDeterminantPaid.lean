import WholeSquareCoreCofactorJoint
import WholeSquareJointInterpolationIntegral
import WholeSquareQuarticNumeratorWidth
import WholeSquareMixedVandermondeArithmetic

/-! The exact determinant gcd in the ordinary-step budget. -/
namespace OMA.SemiMagicCubes.WholeSquareDeterminantPaid

open ResearchClaims WholeSquareMixedMinor
open WholeSquarePhasePartition (determinantProduct)
open WholeSquareUncreditedGap (Q_pos)
open WholeSquareTwoAgreementResidual (Eligible cofactor multiplier)
open WholeSquareDoubleLineCofactorAspect (afterInert after_inert_factor)
open WholeSquareDoubleLineCofactorBudget (inertPart cofactor_joint_steps)
open WholeSquarePairContentHeight (rootSteps incidenceProduct)
open WholeSquareGapRemainder (remainder complementary_dvd)
open scoped BigOperators

local notation "Δ" => SixGaps.gapProduct
local notation "T" => determinantProduct
local notation "E" => afterInert

def paid (g : Grid ℤ) : ℤ := Int.gcd (Δ g) (T g)
def unused (g : Grid ℤ) : ℤ := T g / paid g
noncomputable def discarded (g : Grid ℤ) (S : Finset ℕ) : ℤ := (Δ g / paid g) / E g S

private theorem product_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < T g :=
  mul_pos (RootDeterminant.det_pos_int hg) (minor_pos_int hg)

private theorem paid_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < paid g := by
  dsimp [paid]
  exact_mod_cast Int.gcd_pos_of_ne_zero_left (T g) (ResidualGapProduct.gapProduct_pos hg).ne'

private theorem unused_factor (g : Grid ℤ) : unused g * paid g = T g :=
  Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)

private theorem unused_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < unused g :=
  pos_of_mul_pos_left ((unused_factor g).symm ▸ product_pos hg) (paid_pos hg).le

theorem divisor_factor {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) : E g S * paid g * discarded g S = Δ g := by
  have div : E g S ∣ Δ g / paid g := by
    apply (WholeSquareUncreditedGap.dvd_iff hg hs _).mpr
    have d := Int.gcd_dvd_right (Δ g) (T g)
    change paid g ∣ T g at d
    have m := mul_dvd_mul d (dvd_refl (Δ g / paid g))
    have f : paid g * (Δ g / paid g) = Δ g := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
    rw [f] at m
    exact (WholeSquareUncreditedGap.B_dvd_delta g S).trans m
  have d₂ : paid g * (Δ g / paid g) = Δ g := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have f : E g S * discarded g S = Δ g / paid g := Int.mul_ediv_cancel' div
  calc
    _ = paid g * (E g S * discarded g S) := by ring
    _ = _ := by rw [f,d₂]

private theorem discarded_pos {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) : 0 < discarded g S :=
  pos_of_mul_pos_right ((divisor_factor hg hs).symm ▸ ResidualGapProduct.gapProduct_pos hg)
    (mul_pos (Q_pos hg S) (paid_pos hg)).le

/-- Only the part of the discarded gap product which the determinants
do not already pay is charged to the ordinary step budget. -/
theorem discarded_step_dvd {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    (discarded g S)^4 ∣ (rootSteps g)^2 := by
  let I := incidenceProduct g
  let L := WholeSquareRectangleContent.budget g
  let P := DeterminantCredit.credit S g
  let J := inertPart g S
  let X := I*L*P*J
  let G : ℤ := Int.gcd (Δ g) (minor g * multiplier g S)
  have x4 : X^4 ∣ (rootSteps g)^2 := by
    have d : I^4 ∣ I^7 := pow_dvd_pow _ (by decide)
    calc
      X^4 = (P^4*(I^4*L^4))*J^4 := by dsimp [X]; ring
      _ ∣ (P^4*(I^7*L^4))*J^4 :=
        mul_dvd_mul (mul_dvd_mul (dvd_refl _) (mul_dvd_mul d (dvd_refl _))) (dvd_refl _)
      _ ∣ _ := cofactor_joint_steps hg prim hs
  have fact : E g S * (G*J) = Δ g := by
    calc
      _ = (E g S*J)*G := by ring
      _ = cofactor g S*G := by rw [show E g S*J=cofactor g S from after_inert_factor g S]
      _ = _ := WholeSquareDeterminantLattices.gap_factor hg S
  have gj : G*J ∣ T g * X := by
    have hd := mul_dvd_mul (Int.gcd_dvd_right (Δ g) (minor g * multiplier g S)) (dvd_refl J)
    change G*J ∣ _ at hd
    have eq : minor g * multiplier g S * J = T g * X := by
      dsimp [multiplier,determinantProduct,X,I,L,P]
      ring
    rwa [eq] at hd
  have base : Δ g ∣ T g * (E g S * X) := by
    rw [← fact,show T g * (E g S * X) = E g S * (T g * X) by ring]
    exact mul_dvd_mul (dvd_refl _) gj
  have reduced : Δ g / paid g ∣ E g S * X := complementary_dvd
    (ResidualGapProduct.gapProduct_pos hg) base
  have fac : Δ g / paid g = E g S * discarded g S := by
    apply mul_right_cancel₀ (paid_pos hg).ne'
    rw [Int.ediv_mul_cancel (show paid g ∣ Δ g from Int.gcd_dvd_left _ _)]
    calc
      _ = E g S * paid g * discarded g S := (divisor_factor hg hs).symm
      _ = _ := by ring
  rw [fac] at reduced
  obtain ⟨k,hk⟩ := reduced
  have d : discarded g S ∣ X := by
    refine ⟨k, mul_left_cancel₀ (Q_pos hg S).ne' ?_⟩
    simpa only [mul_assoc] using hk
  exact (pow_dvd_pow_of_dvd d 4).trans x4

theorem discarded_step_bound {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    (discarded g S)^2 ≤ rootSteps g := by
  have h := Int.le_of_dvd (pow_pos (WholeSquareRamifiedCofactor.steps_pos hg) 2) (discarded_step_dvd hg prim hs)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (WholeSquareRamifiedCofactor.steps_pos hg).le
  rw [←pow_mul]
  exact h

theorem step_budget_paid {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    (Δ g)^2 ≤ (E g S)^2 * (paid g)^2 * rootSteps g := by
  rw [←divisor_factor hg hs,mul_pow,mul_pow (E g S) (paid g)]
  exact mul_le_mul_of_nonneg_left (discarded_step_bound hg prim hs) (by positivity)

/-- The arithmetic floor uses the gcd with the full Vandermonde,
including at primes removed by the projection. -/
theorem weighted_paid {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    WholeSquareQuarticCofactor.armProduct g * g 2 2^4 < E g S * paid g := by
  let A := WholeSquareQuarticCofactor.armProduct g * g 2 2^4
  let C := E g S * paid g
  let R := discarded g S
  have h : rootSteps g * A^2 < (Δ g)^2 := WholeSquareQuarticCofactor.gap_budget hg
  rw [← divisor_factor hg hs, mul_pow (E g S * paid g)] at h
  have sr : R^2 ≤ rootSteps g := discarded_step_bound hg prim hs
  have h' : R^2 * A^2 < R^2 * C^2 := by
    calc
      _ ≤ rootSteps g * A^2 := mul_le_mul_of_nonneg_right sr (sq_nonneg _)
      _ < _ := by
        change rootSteps g * A^2 < C^2 * R^2 at h
        rwa [mul_comm (R^2)]
  have ar : A^2 < C^2 :=
    lt_of_mul_lt_mul_left h' (sq_nonneg _)
  exact lt_of_pow_lt_pow_left₀ 2 (mul_pos (Q_pos hg S) (paid_pos hg)).le ar

theorem quartic_unused {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    4 * (g 2 2)^4 * unused g < E g S := by
  have bound : 4 * T g < WholeSquareQuarticCofactor.armProduct g := by
    simpa only [determinantProduct,mul_comm (minor g)] using WholeSquareQuarticCofactor.determinant_bound hg
  have h := (mul_lt_mul_of_pos_right bound (pow_pos (hg.2.1 2 2) 4)).trans (weighted_paid hg prim hs)
  apply lt_of_mul_lt_mul_right (a := paid g) _ (paid_pos hg).le
  calc
    _ = 4 * T g * (g 2 2)^4 := by rw [← unused_factor g]; ring
    _ < _ := h

theorem ratio_product {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) :
    E g S * discarded g S * T g = Δ g * unused g := by
  calc
    _ = (E g S * paid g * discarded g S) * unused g := by rw [←unused_factor g]; ring
    _ = _ := by rw [divisor_factor hg hs]

private theorem cast_grid {g : Grid ℤ} (hg : SortedRootGrid g) :
    SortedRootGrid (fun i j => (g i j : ℝ)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i k j l e
    apply hg.1
    change (g i j : ℝ) = g k l at e
    exact_mod_cast e
  · intro i j; dsimp only; exact_mod_cast hg.2.1 i j
  · intro i j k h; dsimp only; exact_mod_cast hg.2.2.1 i h
  · intro j i k h; dsimp only; exact_mod_cast hg.2.2.2.1 j h
  · intro i j; dsimp only; exact_mod_cast hg.2.2.2.2 i j

private theorem ratio_upper {g : Grid ℤ} (hg : SortedRootGrid g) :
    5 * (Matrix.of g).det < 9 * g 2 2 * minor g := by
  have h := (WholeSquareDetRatio.grid_ratio_bounds (cast_grid hg)).2
  simp only [Matrix.det_fin_three,Matrix.of_apply,minor,m] at h ⊢
  exact_mod_cast h

private theorem ratio_lower {g : Grid ℤ} (hg : SortedRootGrid g) :
    g 2 2 * minor g < (Matrix.of g).det := by
  have h := WholeSquareJointInterpolation.far_center_positive_int hg
  change 0 < (Matrix.of g).det - g 2 2 * minor g at h
  omega

/-- Two-sided comparison using the divided-difference minor and the
determinant pencil rather than independent coarse determinant bounds. -/
theorem normalized_product_bounds {g : Grid ℤ} (hg : SortedRootGrid g) :
    6561 * (g 0 0)^32 * T g < 5 * g 2 2 * (Δ g)^2 ∧
      25 * (Δ g)^2 < 59049 * (g 2 2)^31 * T g := by
  let a := g 0 0
  let Z := g 2 2
  let K := minor g
  let D := (Matrix.of g).det
  have ap : 0 < a := hg.2.1 0 0
  have zp : 0 < Z := hg.2.1 2 2
  have kp : 0 < K := minor_pos_int hg
  have dp : 0 < Δ g := ResidualGapProduct.gapProduct_pos hg
  have lo : 243*a^16*K < 5*Δ g := (magnitude_int hg).1
  have hi : 5*Δ g < 243*Z^16*K := (magnitude_int hg).2
  have rhi : 5*D < 9*Z*K := ratio_upper hg
  have rlo : Z*K < D := ratio_lower hg
  constructor
  · have s := pow_lt_pow_left₀ lo (by positivity : 0 ≤ 243*a^16*K) (by decide : 2 ≠ 0)
    have r := mul_lt_mul_of_pos_left rhi (show 0 < 6561*a^32*K by positivity)
    have q := mul_lt_mul_of_pos_left s (pow_pos zp 1)
    change 6561*a^32*(D*K) < 5*Z*(Δ g)^2
    nlinarith only [r,q]
  · have s := pow_lt_pow_left₀ hi (by positivity : 0 ≤ 5*Δ g) (by decide : 2 ≠ 0)
    have r := mul_lt_mul_of_pos_left rlo (show 0 < 59049*Z^31*K by positivity)
    change 25*(Δ g)^2 < 59049*Z^31*(D*K)
    nlinarith only [s,r]

theorem normalized_remainder_bounds {g : Grid ℤ} (hg : SortedRootGrid g)
    {S : Finset ℕ} (hs : Eligible g S) :
    6561 * (g 0 0)^32 * unused g < 5 * g 2 2 * Δ g * (E g S * discarded g S) ∧
      25 * Δ g * (E g S * discarded g S) < 59049 * (g 2 2)^31 * unused g := by
  let M := E g S * discarded g S
  have mp : 0 < M := mul_pos (Q_pos hg S) (discarded_pos hg hs)
  have dp : 0 ≤ Δ g := (ResidualGapProduct.gapProduct_pos hg).le
  have e : M*T g=Δ g*unused g := ratio_product hg hs
  obtain ⟨a,b⟩ := normalized_product_bounds hg
  constructor
  · apply lt_of_mul_lt_mul_right (a := Δ g) _ dp
    calc
      _ = (6561 * (g 0 0)^32 * T g) * M := by
        linear_combination -(6561 * (g 0 0)^32) * e
      _ < (5 * g 2 2 * (Δ g)^2) * M := mul_lt_mul_of_pos_right a mp
      _ = _ := by dsimp [M]; ring
  · apply lt_of_mul_lt_mul_right (a := Δ g) _ dp
    calc
      _ = (25 * (Δ g)^2) * M := by dsimp [M]; ring
      _ < (59049 * (g 2 2)^31 * T g) * M := mul_lt_mul_of_pos_right b mp
      _ = _ := by linear_combination (59049 * (g 2 2)^31) * e

private theorem paid_depth {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [pr : Fact p.Prime] :
    padicValInt p (paid g) = min (padicValInt p (Δ g)) (padicValInt p (T g)) := by
  change padicValInt p ((Int.gcd (Δ g) (T g) : ℕ) : ℤ) = _
  rw [padicValInt.of_nat,← Nat.factorization_def _ pr.out]
  change ((Δ g).natAbs.gcd (T g).natAbs).factorization p = _
  rw [Nat.factorization_gcd (Int.natAbs_ne_zero.mpr (ResidualGapProduct.gapProduct_pos hg).ne')
    (Int.natAbs_ne_zero.mpr (product_pos hg).ne'),Finsupp.inf_apply,
    WholeSquarePhasePartition.factorization_natAbs,WholeSquarePhasePartition.factorization_natAbs]

theorem discarded_depth {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) {p : ℕ} [Fact p.Prime] :
    padicValInt p (discarded g S) =
      if p % 3 ≠ 2 ∧ p ∉ S then 0 else padicValInt p (Δ g) - padicValInt p (T g) := by
  have f := congrArg (padicValInt p) (divisor_factor hg hs)
  rw [padicValInt.mul (mul_pos (Q_pos hg S) (paid_pos hg)).ne' (discarded_pos hg hs).ne',
    padicValInt.mul (Q_pos hg S).ne' (paid_pos hg).ne',paid_depth hg,
    WholeSquareUncreditedGap.Q_depth hg hs] at f
  split_ifs at f ⊢ <;> omega

theorem discarded_width {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    4096 * discarded g S ≤ (g 2 2-g 0 0)^9 := by
  have w : 0 ≤ g 2 2-g 0 0 :=
    sub_nonneg.mpr (((hg.2.2.1 0).monotone (by decide : (0:Fin 3)≤2)).trans
      ((hg.2.2.2.1 2).monotone (by decide : (0:Fin 3)≤2)))
  have h := (mul_le_mul_of_nonneg_left (discarded_step_bound hg prim hs)
    (by norm_num : (0:ℤ) ≤ 4096^2)).trans (WholeSquareQuarticNumeratorWidth.steps_width hg)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (pow_nonneg w 9)
  rw [mul_pow,←pow_mul]
  exact h

theorem required_width {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    110592 * (g 0 0)^16 * (g 2 2)^3 * unused g < E g S * (g 2 2-g 0 0)^15 := by
  let W := g 2 2-g 0 0
  let A := 27 * (g 0 0)^16 * (g 2 2)^3
  have wp : 0 ≤ W :=
    sub_nonneg.mpr (((hg.2.2.1 0).monotone (by decide : (0:Fin 3)≤2)).trans
      ((hg.2.2.2.1 2).monotone (by decide : (0:Fin 3)≤2)))
  have h : A*T g < Δ g*W^6 := by
    simpa only [A,W,determinantProduct,mul_comm (minor g)] using
      WholeSquareQuarticNumeratorWidth.determinants_width hg
  have step : A * unused g < E g S * discarded g S * W^6 := by
    apply lt_of_mul_lt_mul_right (a := T g) _ (product_pos hg).le
    calc
      _ = (A * T g) * unused g := by ring
      _ < (Δ g * W^6) * unused g := mul_lt_mul_of_pos_right h (unused_pos hg)
      _ = _ := by linear_combination -(W^6) * ratio_product hg hs
  calc
    _ = 4096*(A * unused g) := by unfold A; ring
    _ < 4096*(E g S * discarded g S * W^6) := mul_lt_mul_of_pos_left step (by decide)
    _ = E g S*(4096*discarded g S)*W^6 := by ring
    _ ≤ E g S * W^9 * W^6 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (discarded_width hg prim hs) (Q_pos hg S).le) (pow_nonneg wp 6)
    _ = _ := by unfold W; ring

theorem width_under_quartic_cap {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S)
    {L M : ℤ} (aspect : g 2 2 ≤ L*g 0 0) (cap : E g S ≤ M*g 2 2^4) :
    110592 * unused g * (g 2 2)^15 < M*L^16*(g 2 2-g 0 0)^15 := by
  let a := g 0 0
  let Z := g 2 2
  let W := Z-a
  have zp : 0 < Z := hg.2.1 2 2
  have ap : 0 < a := hg.2.1 0 0
  have wp : 0 ≤ W :=
    sub_nonneg.mpr (((hg.2.2.1 0).monotone (by decide : (0:Fin 3)≤2)).trans
      ((hg.2.2.2.1 2).monotone (by decide : (0:Fin 3)≤2)))
  have m : 0 < M := pos_of_mul_pos_left ((Q_pos hg S).trans_le cap) (pow_nonneg zp.le _)
  have main := (required_width hg prim hs).trans_le (mul_le_mul_of_nonneg_right cap (pow_nonneg wp 15))
  change 110592*a^16*Z^3*unused g < M*Z^4*W^15 at main
  have reduced : 110592*a^16*unused g < M*Z*W^15 := by
    apply lt_of_mul_lt_mul_right (a := Z^3) _ (pow_nonneg zp.le _)
    linarith only [main]
  have h := mul_lt_mul_of_pos_right reduced (pow_pos zp 15)
  have comp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zp.le aspect 16)
    (mul_nonneg m.le (pow_nonneg wp 15))
  apply lt_of_mul_lt_mul_right (a := a^16) _ (pow_nonneg ap.le _)
  calc
    _ = (110592*a^16*unused g)*Z^15 := by ring
    _ < (M*Z*W^15)*Z^15 := h
    _ = (M*W^15)*Z^16 := by ring
    _ ≤ (M*W^15)*(L*a)^16 := comp
    _ = _ := by ring

/-- At fixed aspect and a quartic cap, a sublinear width of exponent
fourteen fifteenths gives a finite box with an explicit constant. -/
theorem cutoff_of_width {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S)
    {L M N : ℤ} (aspect : g 2 2 ≤ L*g 0 0) (cap : E g S ≤ M*g 2 2^4)
    (width : (g 2 2-g 0 0)^15 ≤ N*g 2 2^14) :
    110592 * g 2 2 * unused g < M*N*L^16 := by
  have zp := hg.2.1 2 2
  have m : 0 < M := pos_of_mul_pos_left ((Q_pos hg S).trans_le cap) (pow_nonneg zp.le _)
  have h := (width_under_quartic_cap hg prim hs aspect cap).trans_le
    (mul_le_mul_of_nonneg_left width (mul_nonneg m.le (by positivity : 0 ≤ L^16)))
  apply lt_of_mul_lt_mul_right (a := (g 2 2)^14) _ (pow_nonneg zp.le _)
  linarith only [h]

theorem opposite_unused_floor {g : Grid ℤ} (hg : g ∈ WholeSquarePrimitiveFiniteness.candidates)
    {S : Finset ℕ} (hs : Eligible g S) :
    4 * g 2 2 * unused g * WholeSquareCoreCofactorJoint.core g 2 2^3 *
        remainder (WholeSquareCoreCofactorJoint.cornerCarrier g) (E g S) <
      WholeSquareCoreCofactorJoint.cornerQuotients g *
        remainder (E g S) (WholeSquareCoreCofactorJoint.cornerCarrier g) := by
  apply lt_of_not_ge
  intro h
  have cap := (WholeSquareCoreCofactorJoint.corner_cap_iff hg S (4 * g 2 2 * unused g)).mpr h
  exact (quartic_unused hg.1 hg.2 hs).not_ge (cap.trans_eq (by ring))

/-- The least common denominator of the two ratios with Vandermonde
denominator, expressed as a universal property over the integers. -/
theorem common_denominator {a d k t : ℤ} (a0 : 0 < a) :
    (a ∣ t*d ∧ a ∣ t*k) ↔ a / (Int.gcd a (Int.gcd d k : ℤ) : ℤ) ∣ t := by
  let b : ℤ := Int.gcd d k
  let h : ℤ := Int.gcd a b
  have both : (a ∣ t*d ∧ a ∣ t*k) ↔ a ∣ t*b := by
    constructor
    · rintro ⟨d₁,d₂⟩
      have e : b = d * Int.gcdA d k + k * Int.gcdB d k := Int.gcd_eq_gcd_ab _ _
      rw [e,mul_add,←mul_assoc,←mul_assoc]
      exact dvd_add (d₁.mul_right _) (d₂.mul_right _)
    · intro hd
      exact ⟨hd.trans (mul_dvd_mul (dvd_refl _) (Int.gcd_dvd_left _ _)),
        hd.trans (mul_dvd_mul (dvd_refl _) (Int.gcd_dvd_right _ _))⟩
  rw [both]
  constructor
  · intro ht
    apply complementary_dvd a0
    rwa [mul_comm]
  · intro ht
    have e : (a / h) * h = a := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
    calc
      a = (a / h) * h := e.symm
      _ ∣ t*b := mul_dvd_mul ht (Int.gcd_dvd_right _ _)

/-- Removing the joint content of the two ratios leaves an extra copy
of that content in their product. -/
theorem product_denominator {h q d k : ℤ} (hp : 0 < h) (qp : 0 < q) :
    remainder (h*q) ((h*d)*(h*k)) = remainder q (h*d*k) := by
  have eq : h*d*(h*k) = h*(h*d*k) := by ring
  rw [eq,remainder,Int.gcd_mul_left]
  simp only [Int.natCast_mul,Int.natAbs_of_nonneg hp.le]
  let G : ℤ := Int.gcd q (h*d*k)
  have gp : 0 < G := by
    dsimp [G]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (h*d*k) qp.ne'
  change h*q/(h*G) = q/G
  apply Int.ediv_eq_of_eq_mul_right (mul_ne_zero hp.ne' gp.ne')
  have f : (q/G)*G = q := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  linear_combination -h*f

/-- The two far-arm weights give a sixth-power cutoff in the common
denominator of the normalized determinant and minor. -/
theorem corner_common_denominator {g : Grid ℤ} (hg : SortedRootGrid g) :
    128 * (g 2 2)^6 <
      5 * (Δ g / (Int.gcd (Δ g) (Int.gcd (Matrix.of g).det (minor g) : ℤ) : ℤ)) := by
  let D := (Matrix.of g).det
  let K := minor g
  let Z := g 2 2
  let h : ℤ := Int.gcd (Δ g) (Int.gcd D K : ℤ)
  let q := Δ g / h
  let Y := WholeSquareJointInterpolation.shiftForm g Z
  have hp : 0 < h := by
    dsimp [h]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (Int.gcd D K : ℤ)
      (ResidualGapProduct.gapProduct_pos hg).ne'
  have hy : h ≤ Y := by
    apply Int.le_of_dvd (WholeSquareJointInterpolation.far_center_positive_int hg)
    have hdk : h ∣ (Int.gcd D K : ℤ) := Int.gcd_dvd_right _ _
    have hd := hdk.trans (Int.gcd_dvd_left D K)
    have hk := hdk.trans (Int.gcd_dvd_right D K)
    change h ∣ D-Z*K
    exact dvd_sub hd (hk.mul_left Z)
  have f : Δ g = q*h := (Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)).symm
  have axis (w : Grid ℤ) :
      WholeSquareJointInterpolation.axisSpan w *
        WholeSquareJointInterpolation.axisSpan (SixGaps.transpose w) = Δ w := by
    simp only [WholeSquareJointInterpolation.axisSpan,SixGaps.gapProduct,SixGaps.gap,
      SixGaps.transpose,Fin.prod_univ_three,indexPair,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    ring
  have v := WholeSquareJointInterpolation.six_gap_weighted hg
  have w := WholeSquareJointInterpolation.six_gap_weighted (AxialSearch.transpose_grid hg)
  rw [mul_assoc (5:ℤ),axis g, f] at v
  change g 0 1^2*g 0 2^6*g 1 0^7*
      WholeSquareJointInterpolation.shiftForm (SixGaps.transpose g) Z <
        5*WholeSquareJointInterpolation.axisSpan (SixGaps.transpose g)*
          WholeSquareJointInterpolation.axisSpan (SixGaps.transpose (SixGaps.transpose g)) at w
  rw [mul_assoc (5:ℤ),axis (SixGaps.transpose g), show Δ (SixGaps.transpose g) = Δ g from mul_comm _ _,
    f,WholeSquareJointInterpolation.shift_transpose] at w
  have b : 2 ≤ g 0 1 := by
    have h : g 0 0 < g 0 1 := hg.2.2.1 0 (by decide)
    have := hg.2.1 0 0
    omega
  have c : 2 ≤ g 1 0 := by
    have h : g 0 0 < g 1 0 := hg.2.2.2.1 0 (by decide)
    have := hg.2.1 0 0
    omega
  have lower (x y z : ℤ) (xp : 0 < x) (yb : 2 ≤ y) (zb : 2 ≤ z) :
      512 * x^6 ≤ y^2*x^6*z^7 := by
    have m := mul_le_mul (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) yb 2)
      (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) zb 7)
      (by positivity : 0 ≤ (2:ℤ)^7) (pow_nonneg (by omega : 0≤y) 2)
    calc
      _ = ((2:ℤ)^2*2^7)*x^6 := by norm_num
      _ ≤ (y^2*z^7)*x^6 := mul_le_mul_of_nonneg_right m (pow_nonneg xp.le 6)
      _ = _ := by ring
  have bound (x y z : ℤ) (xp : 0 < x) (yb : 2 ≤ y) (zb : 2 ≤ z)
      (hw : y^2*x^6*z^7*Y < 5*(q*h)) : 512*x^6 < 5*q := by
    have nn : 0 ≤ y^2*x^6*z^7 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg xp.le _)) (pow_nonneg (by omega) _)
    apply lt_of_mul_lt_mul_right (a:=h) _ hp.le
    calc
      _ ≤ (y^2*x^6*z^7)*h := mul_le_mul_of_nonneg_right (lower x y z xp yb zb) hp.le
      _ ≤ (y^2*x^6*z^7)*Y := mul_le_mul_of_nonneg_left hy nn
      _ < _ := by simpa only [mul_assoc] using hw
  change _ < 5*q
  have arm (x y : ℤ) (xy : y ≤ x)
      (cubeEq : x^3+y^3=Z^3+(g 0 0)^3) (bd : 512*x^6 < 5*q) :
      128*Z^6 < 5*q := by
    have h3 := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone xy
    have hZ : Z^3 < 2*x^3 := by
      have := pow_pos (hg.2.1 0 0) 3
      linarith only [h3,cubeEq,this]
    have h6 := pow_lt_pow_left₀ hZ (pow_nonneg (hg.2.1 2 2).le 3) (by decide : 2 ≠ 0)
    nlinarith only [h6,bd]
  have rect := hg.2.2.2.2 2 2
  change g 2 2^3+g 0 0^3=g 2 0^3+g 0 2^3 at rect
  rcases le_total (g 0 2) (g 2 0) with hle | hle
  · exact arm _ _ hle rect.symm (bound _ _ _ (hg.2.1 2 0) c b v)
  · have areaEq : g 0 2^3+g 2 0^3=Z^3+g 0 0^3 := by linarith only [rect]
    change g 0 1^2*g 0 2^6*g 1 0^7*Y < 5*(q*h) at w
    exact arm _ _ hle areaEq (bound _ _ _ (hg.2.1 0 2) b c w)

theorem unused_depth {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [Fact p.Prime] :
    padicValInt p (unused g) = padicValInt p (T g) - padicValInt p (Δ g) := by
  have f := congrArg (padicValInt p) (unused_factor g)
  rw [padicValInt.mul (unused_pos hg).ne' (paid_pos hg).ne',paid_depth hg] at f
  omega

/-- At every inert unit prime both determinants carry the full gap depth.
One copy therefore survives in the reduced numerator of their product. -/
theorem inert_unit_unused {g : Grid ℤ} (hg : SortedRootGrid g) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 3 = 2 ∧ ∀ i j, ¬ (p:ℤ) ∣ g i j) :
    WholeSquareSplitPhase.selectedPart (Δ g) P ∣ unused g := by
  unfold WholeSquareSplitPhase.selectedPart
  apply DeterminantCredit.combine_primes _ (fun p hp => (hP p hp).1)
  intro p hp
  obtain ⟨prime,hmod,unit⟩ := hP p hp
  let : Fact p.Prime := ⟨prime⟩
  have d := DeterminantCredit.inert_factor hg hmod unit
  have k := WholeSquareMixedVandermonde.inert_unit_credit prime hmod hg.2.2.2.2 unit
  have ld := ((padicValInt_dvd_iff _ _).mp d).resolve_left (RootDeterminant.det_pos_int hg).ne'
  have lk := ((padicValInt_dvd_iff _ _).mp k).resolve_left (minor_pos_int hg).ne'
  have ht : padicValInt p (T g) =
      padicValInt p (Matrix.of g).det + padicValInt p (minor g) :=
    padicValInt.mul (RootDeterminant.det_pos_int hg).ne' (minor_pos_int hg).ne'
  exact (padicValInt_dvd_iff _ _).mpr (Or.inr (by rw [unused_depth hg,ht]; omega))

#print axioms product_pos
#print axioms paid_pos
#print axioms unused_factor
#print axioms unused_pos
#print axioms discarded_pos
#print axioms cast_grid
#print axioms ratio_upper
#print axioms ratio_lower
#print axioms paid_depth
#print axioms divisor_factor
#print axioms discarded_step_dvd
#print axioms discarded_step_bound
#print axioms step_budget_paid
#print axioms weighted_paid
#print axioms quartic_unused
#print axioms ratio_product
#print axioms normalized_product_bounds
#print axioms normalized_remainder_bounds
#print axioms discarded_depth
#print axioms discarded_width
#print axioms required_width
#print axioms width_under_quartic_cap
#print axioms cutoff_of_width
#print axioms opposite_unused_floor
#print axioms common_denominator
#print axioms corner_common_denominator
#print axioms product_denominator
#print axioms unused_depth
#print axioms inert_unit_unused

end OMA.SemiMagicCubes.WholeSquareDeterminantPaid
