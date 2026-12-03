import WholeSquarePhaseSize
import WholeSquarePhasePartition

/-! Match the analytic certificates with the exact positive factor partition. -/
namespace OMA.SemiMagicCubes.WholeSquarePhaseSize

open ResearchClaims WholeSquareSplitPhase WholeSquarePhasePartition
open MixedGapObstruction (quad)
open WholeSquareLineContentHeight (allRootSteps)

theorem norm_certificate_eq (g : Grid ℤ) :
    (N0 g : ℤ)=normCertificate g := by
  simp only [N0,normCertificate,Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro r _
  simp only [n,gcdThree,normContent,q,rowNorm,quad,Int.gcd,Int.natAbs_natCast,Nat.gcd_assoc]

theorem step_certificate_eq (g : Grid ℤ) :
    (N2 g : ℤ)=stepCertificate g := by
  simp only [N2,stepCertificate,Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro r _
  unfold c lcmThree stepContent pairStepContent
  simp only [← Int.coe_lcm,← Int.coe_gcd,Int.lcm,Int.gcd,Int.natAbs_natCast,
    Nat.lcm_assoc,d,verticalStep]

theorem partition_size_axial {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ}
    (axis : WholeSquarePrimitiveFiniteness.Axial g H) :
    (N0 g : ℤ)^2<9*H^7 ∧ 4096*(N2 g : ℤ)^4<H^11 ∧
      (N2 g : ℤ)^2 ∣ allRootSteps g := by
  rw [norm_certificate_eq,step_certificate_eq]
  exact ⟨norm_axial hg axis,step_axial hg axis,step_square_dvd g hg⟩

#print axioms norm_certificate_eq
#print axioms step_certificate_eq
#print axioms partition_size_axial

end OMA.SemiMagicCubes.WholeSquarePhaseSize
