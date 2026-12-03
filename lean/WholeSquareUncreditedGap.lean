import WholeSquareDoubleLineCofactorAspect
import WholeSquareGapRemainder
import WholeSquarePhasePartitionTotal

/-! The exact full-gap representation of the non-inert cofactor. -/
namespace OMA.SemiMagicCubes.WholeSquareUncreditedGap

open ResearchClaims WholeSquareMixedMinor WholeSquareMixedVandermonde
open WholeSquareTwoAgreementResidual WholeSquareDoubleLineCofactorAspect
open WholeSquarePairContentHeight WholeSquareRectangleContent
open WholeSquareSplitPhase (selectedPart)
open WholeSquarePhasePartition (determinantProduct factorization_natAbs)
open scoped BigOperators

def primes (g : Grid ℤ) (S : Finset ℕ) : Finset ℕ :=
  (SixGaps.gapProduct g).natAbs.primeFactors.filter (fun p => p % 3 ≠ 2 ∧ p ∉ S)

def B (g : Grid ℤ) (S : Finset ℕ) : ℤ := selectedPart (SixGaps.gapProduct g) (primes g S)

theorem B_pos (g : Grid ℤ) (S : Finset ℕ) : 0 < B g S := by
  unfold B selectedPart
  apply Finset.prod_pos
  intro p h
  exact pow_pos (by exact_mod_cast
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos) _

theorem B_dvd_delta (g : Grid ℤ) (S : Finset ℕ) : B g S ∣ SixGaps.gapProduct g := by
  unfold B selectedPart
  apply DeterminantCredit.combine_primes _
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  exact fun _ _ => padicValInt_dvd _

theorem Q_pos {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) : 0 < afterInert g S := by
  have pos : 0 < WholeSquareDoubleLineCofactorBudget.inertPart g S := by
    change 0 < ∏ p ∈ (cofactor g S).natAbs.primeFactors.filter (fun p => p % 3 = 2),
      (p : ℤ)^padicValInt p (cofactor g S)
    exact Finset.prod_pos fun p h => pow_pos (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos) _
  exact pos_of_mul_pos_left ((after_inert_factor g S).symm ▸ WholeSquareCubicCofactor.pos hg S)
    pos.le

variable {p : ℕ} [prime : Fact p.Prime]

private theorem not_dvd_power {q n : ℕ} (hq : q.Prime) (hne : q ≠ p) :
    ¬ (p : ℤ) ∣ (q : ℤ)^n := by
  intro h
  have d : p ∣ q := by
    exact_mod_cast (Nat.prime_iff_prime_int.mp prime.out).dvd_of_dvd_pow h
  exact hne ((Nat.prime_dvd_prime_iff_eq prime.out hq).mp d).symm

private theorem val_prod {ι : Type*} (T : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ T, f i ≠ 0) : padicValInt p (∏ i ∈ T, f i) = ∑ i ∈ T, padicValInt p (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
      have nz : ∀ j ∈ T, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        padicValInt.mul (hf i (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr nz),
        ih nz]

theorem selectedPart_depth (a : ℤ) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    padicValInt p (selectedPart a T) = if p ∈ T then padicValInt p a else 0 := by
  unfold selectedPart
  rw [val_prod _ _ (fun q hq => pow_ne_zero _ (by exact_mod_cast (hT q hq).ne_zero))]
  have off (q : ℕ) (hq : q ∈ T) (hne : q ≠ p) :
      padicValInt p ((q : ℤ)^padicValInt q a) = 0 :=
    padicValInt.eq_zero_of_not_dvd (not_dvd_power (hT q hq) hne)
  split_ifs with h
  · rw [Finset.sum_eq_single p off (fun hm => (hm h).elim),
      WholeSquareBlackboard.padicValInt_pow (by exact_mod_cast prime.out.ne_zero), padicValInt_self,
      mul_one]
  · exact Finset.sum_eq_zero fun q hq => off q hq fun e => h (e ▸ hq)

theorem B_depth {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    padicValInt p (B g S) =
      if p % 3 ≠ 2 ∧ p ∉ S then padicValInt p (SixGaps.gapProduct g) else 0 := by
  unfold B
  have support : ∀ q ∈ primes g S, q.Prime := by
    intro q hq
    unfold primes at hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  rw [selectedPart_depth _ _ support]
  by_cases h : p ∈ (SixGaps.gapProduct g).natAbs.primeFactors
  · simp [primes, h]
  · have nv : padicValInt p (SixGaps.gapProduct g) = 0 := by
      apply padicValInt.eq_zero_of_not_dvd
      intro hd
      exact h (Nat.mem_primeFactors.mpr ⟨prime.out, by
        simpa using Int.natAbs_dvd_natAbs.mpr hd,
        Int.natAbs_ne_zero.mpr (ResidualGapProduct.gapProduct_pos hg).ne'⟩)
    simp [nv]

private theorem gcd_quotient_depth {a b : ℤ} (ha : 0 < a) (hb : b ≠ 0) :
    padicValInt p (a / (Int.gcd a b : ℤ)) = padicValInt p a - padicValInt p b := by
  have gg : Int.gcd a b = Nat.gcd a.natAbs b.natAbs := rfl
  have lift : a / (Int.gcd a b : ℤ) = ((a.natAbs / a.natAbs.gcd b.natAbs : ℕ) : ℤ) := by
    rw [gg]
    calc
      _ = (a.natAbs : ℤ) / (a.natAbs.gcd b.natAbs : ℤ) := by rw [Int.natAbs_of_nonneg ha.le]
      _ = _ := by norm_cast
  rw [lift, padicValInt.of_nat, ← Nat.factorization_def _ prime.out,
    Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd (Int.natAbs_ne_zero.mpr ha.ne') (Int.natAbs_ne_zero.mpr hb),
    Finsupp.inf_apply, factorization_natAbs, factorization_natAbs]
  omega

theorem residual_depth {g : Grid ℤ} (hg : SortedRootGrid g) :
    padicValInt p (residual g) =
      padicValInt p (SixGaps.gapProduct g) - padicValInt p (minor g) :=
  gcd_quotient_depth (ResidualGapProduct.gapProduct_pos hg) (minor_pos_int hg).ne'

private theorem incidence_unit {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 ≠ 2) :
    ¬ (p : ℤ) ∣ incidenceProduct g := by
  have pp := Nat.prime_iff_prime_int.mp prime.out
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) : ¬ (p : ℤ) ∣ ∏ r, pairContent f r := by
    unfold pairContent
    apply pp.not_dvd_finsetProd
    intro r _
    apply pp.not_dvd_finsetProd
    intro j _
    apply pp.not_dvd_finsetProd
    intro q hq
    have d := (mem_pairPrimes hf r j q).mp hq
    exact not_dvd_power d.1 fun e => hi (e ▸ d.2.1)
  unfold incidenceProduct
  exact pp.not_dvd_mul (axis hg) (axis (AxialSearch.transpose_grid hg))

private theorem rectangle_unit {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 ≠ 2) :
    ¬ (p : ℤ) ∣ budget g := by
  have pp := Nat.prime_iff_prime_int.mp prime.out
  unfold budget blockProduct
  apply pp.not_dvd_finsetProd
  intro r _
  apply pp.not_dvd_finsetProd
  intro q hq
  have d := (mem_blockPrimes hg r q).mp hq
  exact not_dvd_power d.1 fun e => hi (e ▸ d.2.1)

theorem cofactor_depth_noninert {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) (hi : p % 3 ≠ 2) (ho : p ∉ S) :
    padicValInt p (cofactor g S) =
      padicValInt p (residual g) - padicValInt p (Matrix.of g).det := by
  have ui := incidence_unit (p := p) hg hi
  have ur := rectangle_unit (p := p) hg hi
  have ni : incidenceProduct g ≠ 0 := fun h => ui (h ▸ dvd_zero _)
  have nr : budget g ≠ 0 := fun h => ur (h ▸ dvd_zero _)
  have nd := (RootDeterminant.det_pos_int hg).ne'
  have nc : DeterminantCredit.credit S g ≠ 0 := by
    apply (Finset.prod_pos fun q hq => pow_pos (by exact_mod_cast (hs q hq).1.pos) _).ne'
  have vc : padicValInt p (DeterminantCredit.credit S g) = 0 := by
    change padicValInt p (selectedPart (SixGaps.gapProduct g) S) = 0
    rw [selectedPart_depth _ _ (fun q hq => (hs q hq).1), if_neg ho]
  have vM : padicValInt p (multiplier g S) = padicValInt p (Matrix.of g).det := by
    unfold multiplier
    rw [padicValInt.mul nd (mul_ne_zero (mul_ne_zero ni nr) nc),
      padicValInt.mul (mul_ne_zero ni nr) nc, padicValInt.mul ni nr, vc,
      padicValInt.eq_zero_of_not_dvd ui, padicValInt.eq_zero_of_not_dvd ur]
    simp
  have nz : multiplier g S ≠ 0 := mul_ne_zero nd (mul_ne_zero (mul_ne_zero ni nr) nc)
  unfold cofactor
  rw [gcd_quotient_depth (residual_pos hg) nz, vM]

theorem after_inert_depth_noninert {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (hi : p % 3 ≠ 2) : padicValInt p (afterInert g S) = padicValInt p (cofactor g S) := by
  let I := WholeSquareDoubleLineCofactorBudget.inertPart g S
  let F := (cofactor g S).natAbs.primeFactors.filter (fun q => q % 3 = 2)
  have i0 : I ≠ 0 := by
    intro h
    apply (WholeSquareCubicCofactor.pos hg S).ne'
    rw [← after_inert_factor g S]
    change afterInert g S * I = 0
    rw [h, mul_zero]
  have iv : padicValInt p I = 0 := by
    change padicValInt p (selectedPart (cofactor g S) F) = 0
    rw [selectedPart_depth _ _ (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)]
    have ph : p ∉ F := fun h => hi (Finset.mem_filter.mp h).2
    rw [if_neg ph]
  rw [← after_inert_factor g S, padicValInt.mul (Q_pos hg S).ne' i0, iv, add_zero]

theorem Q_depth {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S) :
    padicValInt p (afterInert g S) =
      if p % 3 ≠ 2 ∧ p ∉ S then
        padicValInt p (SixGaps.gapProduct g) - padicValInt p (determinantProduct g)
      else 0 := by
  by_cases hi : p % 3 = 2
  · rw [if_neg (fun h => h.1 hi)]
    exact padicValInt.eq_zero_of_not_dvd (after_inert_no_inert hg S hi)
  rw [after_inert_depth_noninert hg S hi]
  by_cases hS : p ∈ S
  · rw [if_neg (fun h => h.2 hS)]
    exact padicValInt.eq_zero_of_not_dvd (selected_prime_absent hg hs hS)
  rw [if_pos ⟨hi, hS⟩, cofactor_depth_noninert hg hs hi hS, residual_depth hg,
    determinantProduct, padicValInt.mul (RootDeterminant.det_pos_int hg).ne' (minor_pos_int hg).ne']
  omega

/-- At every retained prime this is the budget from the two axial products together. -/
theorem Q_depth_axes {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S)
    (hi : p % 3 ≠ 2) (ho : p ∉ S) :
    padicValInt p (afterInert g S) =
      ((∑ i, padicValInt p (SixGaps.gap g i)) +
        ∑ i, padicValInt p (SixGaps.gap (SixGaps.transpose g) i)) -
      padicValInt p (Matrix.of g).det - padicValInt p (minor g) := by
  rw [Q_depth hg hs, if_pos ⟨hi, ho⟩, ResidualGapProduct.val_gapProduct hg, determinantProduct,
    padicValInt.mul (RootDeterminant.det_pos_int hg).ne' (minor_pos_int hg).ne', Nat.sub_add_eq]

omit prime in
theorem Q_eq {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S) :
    afterInert g S = B g S / (Int.gcd (B g S) (determinantProduct g) : ℤ) := by
  let N := B g S / (Int.gcd (B g S) (determinantProduct g) : ℤ)
  have fac : N * (Int.gcd (B g S) (determinantProduct g) : ℤ) = B g S :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have gp : 0 < (Int.gcd (B g S) (determinantProduct g) : ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (determinantProduct g) (B_pos g S).ne'
  have np : 0 < N := pos_of_mul_pos_left ((B_pos g S).trans_eq fac.symm) gp.le
  have qp := Q_pos hg S
  have hab : (afterInert g S).natAbs = N.natAbs := by
    apply Nat.factorization_inj (Int.natAbs_ne_zero.mpr qp.ne') (Int.natAbs_ne_zero.mpr np.ne')
    ext p
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      have hk : determinantProduct g ≠ 0 :=
        mul_ne_zero (RootDeterminant.det_pos_int hg).ne' (minor_pos_int hg).ne'
      rw [factorization_natAbs, factorization_natAbs, Q_depth hg hs]
      change _ = padicValInt p (B g S / (Int.gcd (B g S) (determinantProduct g) : ℤ))
      rw [gcd_quotient_depth (B_pos g S) hk, B_depth hg]
      split_ifs <;> simp
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  exact (Int.natAbs_of_nonneg qp.le).symm.trans
    ((congrArg (fun m : ℕ => (m : ℤ)) hab).trans (Int.natAbs_of_nonneg np.le))

omit prime in
theorem dvd_iff {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S)
    (A : ℤ) : afterInert g S ∣ A ↔ B g S ∣ determinantProduct g * A := by
  rw [Q_eq hg hs]
  constructor
  · intro h
    have a := mul_dvd_mul (Int.gcd_dvd_right (B g S) (determinantProduct g)) h
    rwa [mul_comm ((Int.gcd (B g S) (determinantProduct g) : ℤ)),
      Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)] at a
  · exact WholeSquareGapRemainder.complementary_dvd (B_pos g S)

/-- The maximal eligible selection among the primes that occur in the six gaps. -/
noncomputable def maximalEligible (g : Grid ℤ) : Finset ℕ := by
  classical
  exact (SixGaps.gapProduct g).natAbs.primeFactors.filter
    (fun p => p % 3 = 1 ∧
      (WholeSquareTwoAgreements.RowPattern g p ∨
        WholeSquareTwoAgreements.RowPattern (SixGaps.transpose g) p))

theorem maximal_eligible (g : Grid ℤ) : Eligible g (maximalEligible g) := by
  classical
  intro p h
  obtain ⟨hf, hp⟩ := Finset.mem_filter.mp h
  exact ⟨Nat.prime_of_mem_primeFactors hf, hp⟩

theorem maximal_primes_subset {g : Grid ℤ} {S : Finset ℕ} (hs : Eligible g S) :
    primes g (maximalEligible g) ⊆ primes g S := by
  classical
  intro p hp
  obtain ⟨hΔ, hi, ho⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hΔ, hi, fun h => ho (Finset.mem_filter.mpr ⟨hΔ, (hs p h).2⟩)⟩

theorem maximal_B_dvd {g : Grid ℤ} {S : Finset ℕ} (hs : Eligible g S) :
    B g (maximalEligible g) ∣ B g S := by
  unfold B selectedPart
  apply DeterminantCredit.combine_primes _
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  exact fun _ hp => Finset.dvd_prod_of_mem _ (maximal_primes_subset hs hp)

theorem maximal_Q_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S) :
    afterInert g (maximalEligible g) ∣ afterInert g S := by
  apply (dvd_iff hg (maximal_eligible g) _).mpr
  exact (maximal_B_dvd hs).trans ((dvd_iff hg hs _).mp dvd_rfl)

theorem B_transpose (g : Grid ℤ) (S : Finset ℕ) :
    B (SixGaps.transpose g) S = B g S := by
  have delta : SixGaps.gapProduct (SixGaps.transpose g) = SixGaps.gapProduct g := mul_comm _ _
  unfold B primes
  rw [delta]

theorem maximal_transpose (g : Grid ℤ) :
    maximalEligible (SixGaps.transpose g) = maximalEligible g := by
  classical
  have delta : SixGaps.gapProduct (SixGaps.transpose g) = SixGaps.gapProduct g := mul_comm _ _
  unfold maximalEligible
  rw [delta]
  ext p
  simp only [Finset.mem_filter]
  change (_ ∧ _ ∧ (_ ∨ WholeSquareTwoAgreements.RowPattern g p)) ↔ _
  tauto

/-- A nonzero multiplier pays at least the square of the exact cofactor. -/
theorem square_le_of_multiplier {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) {A : ℤ} (nz : A ≠ 0) (h : B g S ∣ determinantProduct g * A) :
    (afterInert g S)^2 ≤ A^2 :=
  Int.le_of_dvd (sq_pos_of_ne_zero nz)
    (pow_dvd_pow_of_dvd ((dvd_iff hg hs A).mpr h) 2)

theorem exists_bounded_multiplier_iff {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) (C : ℤ) :
    (∃ A : ℤ, A ≠ 0 ∧ B g S ∣ determinantProduct g * A ∧ A^2 ≤ C * (g 2 2)^7) ↔
      (afterInert g S)^2 ≤ C * (g 2 2)^7 := by
  constructor
  · rintro ⟨A, nz, h, cap⟩
    exact (square_le_of_multiplier hg hs nz h).trans cap
  · intro cap
    exact ⟨afterInert g S, (Q_pos hg S).ne', (dvd_iff hg hs _).mp dvd_rfl, cap⟩

theorem cap_iff_B {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) (C : ℤ) :
    (afterInert g S)^2 ≤ C * (g 2 2)^7 ↔
      (B g S)^2 ≤ C * (g 2 2)^7 * (Int.gcd (B g S) (determinantProduct g) : ℤ)^2 := by
  let G : ℤ := Int.gcd (B g S) (determinantProduct g)
  have gp : 0 < G := by
    change 0 < (Int.gcd (B g S) (determinantProduct g) : ℤ)
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (determinantProduct g) (B_pos g S).ne'
  have fac : afterInert g S * G = B g S := by
    rw [Q_eq hg hs]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have b2 : (B g S)^2 = (afterInert g S)^2 * G^2 := by rw [← fac, mul_pow]
  rw [b2]
  exact (mul_le_mul_iff_left₀ (pow_pos gp 2)).symm

#print axioms B_depth
#print axioms residual_depth
#print axioms cofactor_depth_noninert
#print axioms after_inert_depth_noninert
#print axioms Q_depth
#print axioms Q_depth_axes
#print axioms Q_eq
#print axioms dvd_iff
#print axioms maximal_eligible
#print axioms maximal_Q_dvd
#print axioms B_transpose
#print axioms maximal_transpose
#print axioms exists_bounded_multiplier_iff
#print axioms cap_iff_B

end OMA.SemiMagicCubes.WholeSquareUncreditedGap
