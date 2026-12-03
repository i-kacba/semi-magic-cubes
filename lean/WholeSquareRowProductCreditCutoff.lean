import WholeSquareRowProductCredit

/-! Applying the common row and column secants to the actual cofactor. -/
namespace OMA.SemiMagicCubes.WholeSquareRowProduct

open ResearchClaims WholeSquareSplitPhase WholeSquareTwoAgreementResidual
open scoped BigOperators

def jointCleanedJ (g : Grid ℤ) : ℤ :=
  lcm (cleanedJ g g) (cleanedJ g (SixGaps.transpose g))

private theorem selected_self {Q : ℤ} (hq : 0 < Q) :
    selectedPart Q Q.natAbs.primeFactors = Q := by
  have f := congrArg (fun m : ℕ => (m : ℤ))
    (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr hq.ne'))
  simp only [Nat.cast_prod,Nat.cast_pow,Int.natAbs_of_nonneg hq.le] at f
  unfold selectedPart
  refine (Finset.prod_congr rfl fun p hp => ?_).trans f.symm
  exact congrArg ((p : ℤ)^ ·) (Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)).symm

/-- If this phase pattern covers the support of the actual cofactor, the
whole cofactor divides the same cleaned common carrier. -/
theorem cofactor_dvd_J_of_support {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset ℕ)
    (hcover : ∀ (p : ℕ) (hp : p.Prime), (p : ℤ) ∣ cofactor g T → p % 3 = 1 ∧
      (@ThreeDistinct p ⟨hp⟩ g ∨ @ThreeDistinct p ⟨hp⟩ (SixGaps.transpose g))) :
    cofactor g T ∣ jointCleanedJ g := by
  let E := cofactor g T
  let S := E.natAbs.primeFactors
  have ep : 0 < E := WholeSquareCubicCofactor.pos hg T
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := Nat.prime_of_mem_primeFactors h
  have d (p : ℕ) (h : p ∈ S) : (p : ℤ) ∣ E := by
    have a : p ∣ E.natAbs := (Nat.mem_primeFactors.mp h).2.1
    apply Int.natAbs_dvd_natAbs.mp
    simpa using a
  have b := selected_cofactor_dvd_both hg T S hp
    (fun p h => (hcover p (hp p h) (d p h)).1)
    (fun p h => (hcover p (hp p h) (d p h)).2)
  change selectedPart E E.natAbs.primeFactors ∣ jointCleanedJ g at b
  rwa [selected_self ep] at b

theorem cutoff_of_J {g : Grid ℤ} (hg : SortedRootGrid g) {T : Finset ℕ} (ht : Eligible g T)
    (hcover : ∀ (p : ℕ) (hp : p.Prime), (p : ℤ) ∣ cofactor g T → p % 3 = 1 ∧
      (@ThreeDistinct p ⟨hp⟩ g ∨ @ThreeDistinct p ⟨hp⟩ (SixGaps.transpose g)))
    {C : ℤ} (hc : 0 ≤ C) (jp : 0 < jointCleanedJ g)
    (cap : jointCleanedJ g ≤ C*(g 2 2)^3) : (g 2 2)^7 < C^27 :=
  WholeSquareCubicCofactor.height_cutoff hg ht hc
    ((Int.le_of_dvd jp (cofactor_dvd_J_of_support hg T hcover)).trans cap)

#print axioms cofactor_dvd_J_of_support
#print axioms cutoff_of_J

end OMA.SemiMagicCubes.WholeSquareRowProduct
