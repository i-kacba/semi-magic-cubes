import WholeSquarePhasePartitionLocal

/-! One positive integer for split primes whose colliding row pair may vary. -/
namespace OMA.SemiMagicCubes.WholeSquarePhasePartition

open ResearchClaims WholeSquareRowProduct
open WholeSquareSplitPhase (ratio selectedPart)
open scoped BigOperators

def F (g : Grid ℤ) : ℕ := N0 g * N2 g * Ball g * Int.gcd (Aall g : ℤ) (J g)

def quotient (g : Grid ℤ) (DK : ℤ) : ℕ := F g / Int.gcd (F g : ℤ) DK

theorem quotient_cast (g : Grid ℤ) (DK : ℤ) :
    (quotient g DK : ℤ) = (F g : ℤ) / (Int.gcd (F g : ℤ) DK : ℤ) := by
  unfold quotient
  norm_cast

/-- Content left after cancelling the determinant product. A zero product
takes the whole gcd and leaves no exponent. -/
def remainingExponent (g : Grid ℤ) (DK : ℤ) (p : ℕ) : ℕ :=
  if DK = 0 then 0 else e g p - padicValInt p DK

def P_S (g : Grid ℤ) (DK : ℤ) (S : Finset ℕ) : ℤ :=
  ∏ p ∈ S, (p:ℤ)^remainingExponent g DK p

theorem F_dvd_vertical {g : Grid ℤ} (hg : SortedRootGrid g) :
    (F g : ℤ) ∣ ∏ i, SixGaps.gap g i := by
  have hd : F g ∣ (∏ i, SixGaps.gap g i).natAbs := by
    rw [vertical_eq_factors hg, F, Int_gcd_eq]
    rw [mul_right_comm (N0 g * N2 g) (Aall g) (Ball g)]
    exact mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)
  have nonneg : 0 ≤ ∏ i, SixGaps.gap g i :=
    Finset.prod_nonneg fun i _ => (ResidualGapProduct.gap_pos hg i).1.le
  rw [← Int.natAbs_of_nonneg nonneg]
  exact_mod_cast hd

theorem F_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < F g := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h := F_dvd_vertical hg
  rw [hz, Nat.cast_zero, zero_dvd_iff] at h
  exact (Finset.prod_pos fun i _ => (ResidualGapProduct.gap_pos hg i).1).ne' h

variable {p : ℕ} [prime : Fact p.Prime]

omit prime in
private theorem factorization_prod_three {f : Fin 3 → ℕ} (h : ∀ i, f i ≠ 0) :
    (∏ i, f i).factorization p = ∑ i, (f i).factorization p := by
  rw [Fin.prod_univ_three, Fin.sum_univ_three, Nat.factorization_mul (mul_ne_zero (h 0) (h 1)) (h 2),
    Nat.factorization_mul (h 0) (h 1), Finsupp.add_apply, Finsupp.add_apply]

omit prime in
private theorem factorization_at_pair {f : Fin 3 → ℕ} (hn : ∀ i, f i ≠ 0) {i : Fin 3}
    (ho : ∀ j, j ≠ i → (f j).factorization p = 0) :
    (∏ j, f j).factorization p = (f i).factorization p := by
  rw [factorization_prod_three hn]
  exact Finset.sum_eq_single i (fun j _ hj => ho j hj) (by simp)

private theorem off_pair {g : Grid ℤ} (hg : SortedRootGrid g) {i k : Fin 3}
    (h : SingleCollision g p i) (hk : k ≠ i) :
    (n g k).factorization p = 0 ∧ (c g k).factorization p = 0 ∧
      (A g k).factorization p = 0 ∧ (B g k).factorization p = 0 := by
  obtain ⟨hn,hc,ha,hb⟩ := pair_factors_ne_zero hg k
  have ht := congrArg (fun m : ℕ => m.factorization p) (gap_eq_factors hg k)
  rw [factorization_natAbs, padicValInt.eq_zero_of_not_dvd (h.rowUnits k hk),
    Nat.factorization_mul (mul_ne_zero (mul_ne_zero hn hc) ha) hb,
    Nat.factorization_mul (mul_ne_zero hn hc) ha, Nat.factorization_mul hn hc] at ht
  simp only [Finsupp.add_apply] at ht
  omega

/-- No other row pair contributes at this prime. Each of the four factors
therefore has exactly the valuation of its factor on the colliding pair. -/
theorem aggregate_supports {g : Grid ℤ} (hg : SortedRootGrid g) {i : Fin 3}
    (h : SingleCollision g p i) :
    (N0 g).factorization p = (if agreementCount g p i = 0 then e g p else 0) ∧
    (N2 g).factorization p = (if agreementCount g p i = 2 then e g p else 0) ∧
    (Aall g).factorization p =
      (if agreementCount g p i = 1 ∧ Function.Injective (ratio p g i) then e g p else 0) ∧
    (Ball g).factorization p =
      (if agreementCount g p i = 1 ∧ ¬ Function.Injective (ratio p g i) then e g p else 0) := by
  have nz := pair_factors_ne_zero hg
  have off (j : Fin 3) (hj : j ≠ i) := off_pair hg h hj
  have base := pair_base_depths hg h
  have split := pair_split_depths hg h
  exact ⟨(factorization_at_pair (fun j => (nz j).1) (fun j hj => (off j hj).1)).trans base.2.1,
    (factorization_at_pair (fun j => (nz j).2.1) (fun j hj => (off j hj).2.1)).trans base.2.2.1,
    (factorization_at_pair (fun j => (nz j).2.2.1) (fun j hj => (off j hj).2.2.1)).trans split.1,
    (factorization_at_pair (fun j => (nz j).2.2.2) (fun j hj => (off j hj).2.2.2)).trans split.2⟩

/-- The gcd with the row-product determinant retains the full exponent
on the three-distinct phase class. -/
theorem F_depth {g : Grid ℤ} (hg : SortedRootGrid g) {i : Fin 3}
    (h : SingleCollision g p i) :
    padicValInt p (F g : ℤ) = e g p := by
  classical
  have nz := pair_factors_ne_zero hg
  have n0 : N0 g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (nz j).1
  have n2 : N2 g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (nz j).2.1
  have na : Aall g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (nz j).2.2.1
  have nb : Ball g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (nz j).2.2.2
  have ng : Int.gcd (Aall g:ℤ) (J g) ≠ 0 := by
    rw [Int_gcd_eq]
    simp [Nat.gcd_eq_zero_iff, na]
  obtain ⟨hn,hc,ha,hb⟩ := aggregate_supports hg h
  have whole : (Int.gcd (Aall g : ℤ) (J g)).factorization p = (Aall g).factorization p := by
    apply factorization_gcd_int_of_depth na
    rw [ha]
    split_ifs with hdistinct
    · rw [← single_gap_depth hg h]
      exact WholeSquareRowProduct.gap_power_dvd_J (by have := h.split; omega)
        hg h.units i h.collides hdistinct.2
    · simp
  rw [padicValInt.of_nat, ← Nat.factorization_def _ prime.out, F,
    Nat.factorization_mul (mul_ne_zero (mul_ne_zero n0 n2) nb) ng,
    Nat.factorization_mul (mul_ne_zero n0 n2) nb, Nat.factorization_mul n0 n2]
  simp only [Finsupp.add_apply, whole, hn, hc, ha, hb]
  have count := (pair_base_depths hg h).1
  interval_cases agreementCount g p i <;> simp
  by_cases hi : Function.Injective (ratio p g i) <;> simp [hi]

theorem quotient_depth_of_F_depth {g : Grid ℤ} (hg : SortedRootGrid g) (DK : ℤ)
    (depth : padicValInt p (F g : ℤ) = e g p) :
    padicValInt p (quotient g DK : ℤ) = remainingExponent g DK p := by
  have nz := (F_pos hg).ne'
  have hv : (F g).factorization p = e g p := by
    rw [Nat.factorization_def _ prime.out, ← padicValInt.of_nat, depth]
  unfold quotient remainingExponent
  rw [Int_gcd_eq, padicValInt.of_nat, ← Nat.factorization_def _ prime.out,
    Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply]
  by_cases h : DK = 0
  · simp [h]
  · rw [if_neg h, Nat.factorization_gcd nz (Int.natAbs_ne_zero.mpr h), Finsupp.inf_apply,
      factorization_natAbs, hv]
    omega

theorem quotient_depth_mul_of_F_depth {g : Grid ℤ} (hg : SortedRootGrid g)
    {D K : ℤ} (hD : D ≠ 0) (hK : K ≠ 0)
    (depth : padicValInt p (F g : ℤ) = e g p) :
    padicValInt p (quotient g (D*K) : ℤ) = e g p - padicValInt p D - padicValInt p K := by
  rw [quotient_depth_of_F_depth hg _ depth, remainingExponent, if_neg (mul_ne_zero hD hK),
    padicValInt.mul hD hK, Nat.sub_add_eq]

theorem P_S_dvd_of_F_depth {g : Grid ℤ} (hg : SortedRootGrid g) (DK : ℤ) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime)
    (depth : ∀ p ∈ S, padicValInt p (F g : ℤ) = e g p) :
    P_S g DK S ∣ (quotient g DK : ℤ) := by
  unfold P_S
  apply DeterminantCredit.combine_primes _ hp
  intro p' h
  let : Fact p'.Prime := ⟨hp p' h⟩
  rw [← quotient_depth_of_F_depth hg DK (depth p' h)]
  exact padicValInt_dvd _

/-- The selected primes may have different colliding pairs. -/
def Selected (g : Grid ℤ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, ∃ (hp : p.Prime) (i : Fin 3), @SingleCollision g p ⟨hp⟩ i

def determinantProduct (g : Grid ℤ) : ℤ := (Matrix.of g).det * WholeSquareMixedMinor.minor g

private theorem determinantProduct_ne_zero {g : Grid ℤ} (hg : SortedRootGrid g) :
    determinantProduct g ≠ 0 :=
  mul_ne_zero (RootDeterminant.det_pos_int hg).ne'
    (WholeSquareMixedMinor.minor_pos_int hg).ne'

theorem quotient_depth {g : Grid ℤ} (hg : SortedRootGrid g) {i : Fin 3}
    (h : SingleCollision g p i) :
    padicValInt p (quotient g (determinantProduct g) : ℤ) =
      e g p - padicValInt p (Matrix.of g).det - padicValInt p (WholeSquareMixedMinor.minor g) :=
  quotient_depth_mul_of_F_depth hg (RootDeterminant.det_pos_int hg).ne'
    (WholeSquareMixedMinor.minor_pos_int hg).ne' (F_depth hg h)

theorem P_S_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hS : Selected g S) :
    P_S g (determinantProduct g) S ∣ (quotient g (determinantProduct g) : ℤ) := by
  apply P_S_dvd_of_F_depth hg _ _ (fun p hp => (hS p hp).choose)
  intro p hp
  obtain ⟨prime, i, hi⟩ := hS p hp
  let : Fact p.Prime := ⟨prime⟩
  exact F_depth hg hi

/-- The actual powers in the global cofactor on these primes divide the same
integer, even if the global cofactor has received further credits. -/
theorem selected_cofactor_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset ℕ)
    {S : Finset ℕ} (hS : Selected g S) :
    selectedPart (WholeSquareTwoAgreementResidual.cofactor g T) S ∣
      (quotient g (determinantProduct g) : ℤ) := by
  unfold selectedPart
  apply DeterminantCredit.combine_primes _ (fun p hp => (hS p hp).choose)
  intro p hp
  obtain ⟨prime, i, hi⟩ := hS p hp
  let : Fact p.Prime := ⟨prime⟩
  have bound := WholeSquareRowProduct.cofactor_val_le (p := p) hg T
  have exp := quotient_depth_of_F_depth hg (determinantProduct g) (F_depth hg hi)
  rw [remainingExponent, if_neg (determinantProduct_ne_zero hg)] at exp
  exact (pow_dvd_pow _ (bound.trans_eq exp.symm)).trans (padicValInt_dvd _)

#print axioms F_dvd_vertical
#print axioms F_pos
#print axioms quotient_cast
#print axioms aggregate_supports
#print axioms quotient_depth_of_F_depth
#print axioms quotient_depth_mul_of_F_depth
#print axioms P_S_dvd_of_F_depth
#print axioms F_depth
#print axioms quotient_depth
#print axioms P_S_dvd
#print axioms selected_cofactor_dvd

end OMA.SemiMagicCubes.WholeSquarePhasePartition
