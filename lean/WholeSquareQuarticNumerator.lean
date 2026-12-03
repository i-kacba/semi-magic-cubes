import WholeSquareQuarticCofactor
import WholeSquareRamifiedCofactorBudget

/-! The numerator of a rational function of the full grid controls height.
The additional factor at three gives a numerator supported only at split primes. -/
namespace OMA.SemiMagicCubes.WholeSquareQuarticNumerator

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight
open WholeSquareDoubleLineCofactorBudget WholeSquareDoubleLineCofactorAspect
open WholeSquareTwoAgreementResidual WholeSquareQuarticCofactor
open WholeSquareRamifiedCofactor WholeSquareGapRemainder

def weight (g : Grid ℤ) := (minor g * (Matrix.of g).det)^2 * rootSteps g

/-- The reduced numerator of Δ² / (b (K det g)² J), for b positive. -/
def numerator (g : Grid ℤ) (b : ℤ) := remainder ((SixGaps.gapProduct g)^2) (b * weight g)

private theorem weight_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < weight g :=
  mul_pos (pow_pos (mul_pos (minor_pos_int hg) (RootDeterminant.det_pos_int hg)) 2) (steps_pos hg)

theorem real_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    (4*g 2 2^4)^2 * weight g < (SixGaps.gapProduct g)^2 := by
  let k := minor g*(Matrix.of g).det
  have kp : 0<k := mul_pos (minor_pos_int hg) (RootDeterminant.det_pos_int hg)
  have a : 4*k*g 2 2^4 < armProduct g*g 2 2^4 :=
    mul_lt_mul_of_pos_right (determinant_bound hg) (pow_pos (hg.2.1 2 2) 4)
  have b := pow_lt_pow_left₀ a (mul_nonneg (mul_nonneg (by decide : (0:ℤ)≤4) kp.le) (pow_nonneg (hg.2.1 2 2).le 4)) (by decide : 2≠0)
  calc
    _ = rootSteps g*(4*k*g 2 2^4)^2 := by unfold weight; dsimp [k]; ring
    _ < _ := (mul_lt_mul_of_pos_left b (steps_pos hg)).trans (gap_budget hg)

theorem numerator_floor {g : Grid ℤ} (hg : SortedRootGrid g) {b : ℤ} (bp : 0<b) :
    (4*g 2 2^4)^2 < b*numerator g b := by
  let d := (SixGaps.gapProduct g)^2
  let w := weight g
  let h : ℤ := Int.gcd d (b*w)
  have wp : 0<w := weight_pos hg
  have dp : 0<d := pow_pos (ResidualGapProduct.gapProduct_pos hg) 2
  have eqn : numerator g b*h=d := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have np : 0 < numerator g b := pos_of_mul_pos_left (eqn.symm ▸ dp) (by dsimp [h]; positivity)
  have le : h≤b*w := Int.le_of_dvd (mul_pos bp wp) (Int.gcd_dvd_right _ _)
  apply lt_of_mul_lt_mul_right (a:=w) _ wp.le
  calc
    _ < d := real_bound hg
    _ = numerator g b*h := eqn.symm
    _ ≤ numerator g b*(b*w) := mul_le_mul_of_nonneg_left le np.le
    _ = _ := by ring

private noncomputable def allocated (g : Grid ℤ) (S : Finset ℕ) :=
  incidenceProduct g*WholeSquareRectangleContent.budget g*DeterminantCredit.credit S g*inertPart g S

private theorem transaction {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    {q b e : ℤ} (cut : e*q=afterInert g S)
    (budget : (allocated g S*q)^4 ∣ (b*rootSteps g)^2) : numerator g b ∣ e^2 := by
  let k := minor g*(Matrix.of g).det
  have d := (WholeSquareDeterminantLattices.cofactor_gap_dvd hg S _).mp (dvd_refl (cofactor g S))
  rw [←after_inert_factor g S, ←cut] at d
  have h : SixGaps.gapProduct g ∣ (e*k)*(allocated g S*q) := by
    convert d using 1
    unfold multiplier allocated
    dsimp [k]
    ring
  apply complementary_dvd (pow_pos (ResidualGapProduct.gapProduct_pos hg) 2)
  apply (Int.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp
  calc
    ((SixGaps.gapProduct g)^2)^2 = (SixGaps.gapProduct g)^4 := by ring
    _ ∣ ((e*k)*(allocated g S*q))^4 := pow_dvd_pow_of_dvd h 4
    _ = (e*k)^4*(allocated g S*q)^4 := mul_pow _ _ _
    _ ∣ (e*k)^4*(b*rootSteps g)^2 := mul_dvd_mul (dvd_refl _) budget
    _ = ((b*weight g)*e^2)^2 := by unfold weight; dsimp [k]; ring

private theorem allocation_dvd (g : Grid ℤ) (S : Finset ℕ) :
    (allocated g S)^4 ∣ previousBudget g S := by
  let i := incidenceProduct g
  have h : i^4 ∣ i^7 := pow_dvd_pow _ (by decide)
  unfold previousBudget allocated
  rw [show (incidenceProduct g*WholeSquareRectangleContent.budget g*DeterminantCredit.credit S g*
      inertPart g S)^4 = (DeterminantCredit.credit S g)^4*
        (i^4*(WholeSquareRectangleContent.budget g)^4)*(inertPart g S)^4 by dsimp [i]; ring]
  exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) (mul_dvd_mul h (dvd_refl _))) (dvd_refl _)

theorem numerator_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) : numerator g 1 ∣ (afterInert g S)^2 := by
  apply transaction hg S (q:=1) (mul_one _)
  simpa only [mul_one,one_mul] using (allocation_dvd g S).trans (cofactor_joint_steps hg hp hs)

theorem split_numerator_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) : numerator g (3^18) ∣ (splitCofactor g S)^2 := by
  apply transaction hg S (split_factor g S)
  rw [mul_pow]
  exact (mul_dvd_mul (allocation_dvd g S) (dvd_refl _)).trans (joint_steps_after_three hg hp hs)

theorem split_primes {g : Grid ℤ} (hg : SortedRootGrid g) (hp : PrimitiveRoots.Primitive g)
    {p : ℕ} (pp : p.Prime) (pd : (p:ℤ) ∣ numerator g (3^18)) : p%3=1 := by
  have empty : Eligible g ∅ := by intro q h; simp at h
  have h := pd.trans (split_numerator_dvd hg hp empty)
  exact split_support hg ∅ pp ((Nat.prime_iff_prime_int.mp pp).dvd_of_dvd_pow h)

theorem cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {c : ℤ} (cp : 0≤c)
    (limit : numerator g 1 ≤ (c*g 2 2^3)^2) : 4*g 2 2<c := by
  have floor := numerator_floor hg (by decide : (0:ℤ)<1)
  rw [one_mul] at floor
  have lt := lt_of_pow_lt_pow_left₀ 2 (mul_nonneg cp (pow_nonneg (hg.2.1 2 2).le 3)) (floor.trans_le limit)
  apply lt_of_mul_lt_mul_right (a:=g 2 2^3) _ (pow_nonneg (hg.2.1 2 2).le 3)
  nlinarith only [lt]

theorem split_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) {c : ℤ} (cp : 0≤c)
    (limit : numerator g (3^18) ≤ (c*g 2 2^3)^2) : 4*g 2 2<3^9*c := by
  have h := (numerator_floor hg (by decide : (0:ℤ)<3^18)).trans_le
    (mul_le_mul_of_nonneg_left limit (by decide : (0:ℤ)≤3^18))
  rw [show (3:ℤ)^18*(c*g 2 2^3)^2=(3^9*c*g 2 2^3)^2 by ring] at h
  have lt := lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (mul_nonneg (by decide : (0:ℤ)≤3^9) cp)
    (pow_nonneg (hg.2.1 2 2).le 3)) h
  apply lt_of_mul_lt_mul_right (a:=g 2 2^3) _ (pow_nonneg (hg.2.1 2 2).le 3)
  nlinarith only [lt]

#print axioms real_bound
#print axioms numerator_floor
#print axioms numerator_dvd
#print axioms split_numerator_dvd
#print axioms split_primes
#print axioms cutoff
#print axioms split_cutoff

end OMA.SemiMagicCubes.WholeSquareQuarticNumerator
