import WholeSquareSplitQuarticCofactor
import WholeSquareCofactorStepPhase

/-! The exact split cofactor left after extracting the fixed-center part. -/
namespace OMA.SemiMagicCubes.WholeSquareSplitCofactorPhase

open ResearchClaims WholeSquareRamifiedCofactor WholeSquareTwoAgreementResidual
open WholeSquareDoubleLineCofactorAspect (afterInert)
open WholeSquareGapRemainder (remainder complementary_dvd)
open WholeSquareSplitPhase (selectedPart)
open WholeSquareUncreditedGap (selectedPart_depth)
open WholeSquarePhasePartition (factorization_natAbs)
open WholeSquareCofactorStepPhase (phase centerSum center_power center_bound)
open scoped BigOperators

private theorem selected_pos {T : Finset ℕ} (a : ℤ) (hp : ∀ p ∈ T, p.Prime) :
    0<selectedPart a T := by
  unfold selectedPart
  exact Finset.prod_pos fun p pm => pow_pos (Int.natCast_pos.mpr (hp p pm).pos) _

private theorem eq_of_depth {a b : ℤ} (ap : 0<a) (bp : 0<b)
    (depth : ∀ p : ℕ, p.Prime → padicValInt p a=padicValInt p b) : a=b := by
  have f : a.natAbs.factorization=b.natAbs.factorization := by
    ext p
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      rw [factorization_natAbs,factorization_natAbs,depth p hp]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have an := Int.natAbs_ne_zero.mpr ap.ne'
  have bn := Int.natAbs_ne_zero.mpr bp.ne'
  have d : a.natAbs∣b.natAbs := (Nat.factorization_le_iff_dvd an bn).mp f.le
  have e : b.natAbs∣a.natAbs := (Nat.factorization_le_iff_dvd bn an).mp f.ge
  exact le_antisymm (Int.le_of_dvd bp (Int.natAbs_dvd_natAbs.mp d))
    (Int.le_of_dvd ap (Int.natAbs_dvd_natAbs.mp e))

/-- The selected prime powers and the complementary prime powers
multiply to the original positive integer. -/
theorem selected_factor {q : ℤ} (qp : 0<q) (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) :
    selectedPart q T * selectedPart q (q.natAbs.primeFactors \ T)=q := by
  have prime (p : ℕ) (mem : p ∈ q.natAbs.primeFactors \ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp mem).1
  have pp := selected_pos q hp
  have rp := selected_pos q prime
  apply eq_of_depth (mul_pos pp rp) qp
  intro p h
  let : Fact p.Prime := ⟨h⟩
  rw [padicValInt.mul pp.ne' rp.ne',selectedPart_depth q T hp,selectedPart_depth q _ prime]
  by_cases mem : p∈T
  · simp [mem]
  by_cases fq : p∈q.natAbs.primeFactors
  · simp [mem,fq]
  have nz : padicValInt p q=0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro d
    apply fq
    exact Nat.mem_primeFactors.mpr ⟨h,by simpa using Int.natAbs_dvd_natAbs.mpr d,
      Int.natAbs_ne_zero.mpr qp.ne'⟩
  simp [mem,fq,nz]

private theorem selected_quotient {q : ℤ} (qp : 0<q) (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) :
    remainder q (selectedPart q T)=selectedPart q (q.natAbs.primeFactors \ T) := by
  let P := selectedPart q T
  let R := selectedPart q (q.natAbs.primeFactors \ T)
  have p := selected_pos q hp
  have e : P*R=q := selected_factor qp T hp
  have pd : P∣q := ⟨R,e.symm⟩
  have g : (Int.gcd q P:ℤ)=P := le_antisymm (Int.le_of_dvd p (Int.gcd_dvd_right _ _))
    (Int.le_of_dvd (Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ qp.ne'))
      (Int.dvd_coe_gcd pd (dvd_refl _)))
  change remainder q P=R
  apply mul_right_cancel₀ p.ne'
  have f : remainder q P*(Int.gcd q P:ℤ)=q := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  calc
    remainder q P*P = q := by simpa only [g] using f
    _ = R*P := by rw [mul_comm R P,e]

theorem packet_unchanged {g : Grid ℤ} (hg : SortedRootGrid g) (S T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ p≠3) :
    selectedPart (splitCofactor g S) T=selectedPart (afterInert g S) T := by
  unfold selectedPart
  apply Finset.prod_congr rfl
  intro p pm
  obtain ⟨h,away⟩ := hp p pm
  let : Fact p.Prime := ⟨h⟩
  have pp := Nat.prime_iff_prime_int.mp h
  have no : ¬ (p:ℤ)∣ramifiedPart g S := by
    intro d
    have t : (p:ℤ)∣3 := pp.dvd_of_dvd_pow d
    exact away ((Nat.prime_dvd_prime_iff_eq h Nat.prime_three).mp (by exact_mod_cast t))
  have nz : ramifiedPart g S≠0 := pow_ne_zero _ (by decide : (3:ℤ)≠0)
  have w := congrArg (padicValInt p) (split_factor g S)
  rw [padicValInt.mul (split_pos hg S).ne' nz,
    padicValInt.eq_zero_of_not_dvd no,add_zero] at w
  rw [w]

/-- The gcd quotient by the phase packet is exactly the product of
the other prime powers of the split cofactor. -/
theorem exact_remainder {g : Grid ℤ} (hg : SortedRootGrid g) (S T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ p≠3) :
    remainder (splitCofactor g S) (selectedPart (afterInert g S) T)=
      selectedPart (splitCofactor g S) ((splitCofactor g S).natAbs.primeFactors \ T) := by
  rw [←packet_unchanged hg S T hp]
  exact selected_quotient (split_pos hg S) T (fun p pm => (hp p pm).1)

/-- The actual prime powers of the split cofactor at the indicated phase
divide the cube of the same integer marker, even when other primes remain. -/
theorem packet_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (S T : Finset ℕ)
    (s : ℕ → ℕ) (w : ℕ → ℤ)
    (hp : ∀ p ∈ T, p.Prime ∧ p≠3 ∧ 0<s p ∧ ¬ (p:ℤ)∣g 0 0)
    (hw : ∀ p ∈ T, (p:ℤ)^(s p)∣(w p)^2+w p+1)
    (entries : ∀ p ∈ T, ∀ i j, (p:ℤ)^(s p)∣g i j-phase (w p) i j*g 0 0)
    (depth : ∀ p ∈ T, padicValInt p (splitCofactor g S)≤6*s p) :
    selectedPart (splitCofactor g S) T∣(centerSum g)^3 := by
  unfold selectedPart
  apply DeterminantCredit.combine_primes _ (fun p pm => (hp p pm).1)
  intro p pm
  obtain ⟨pr,away,sp,unit⟩ := hp p pm
  have d := center_power hg pr away sp unit (hw p pm) (entries p pm)
  have e := pow_dvd_pow_of_dvd d 3
  rw [←pow_mul,show (2*s p)*3=6*s p by omega] at e
  exact (pow_dvd_pow _ (depth p pm)).trans e

/-- Removing the overlap with the whole marker cube can only decrease the
complement. Both complements still have a lower bound increasing with height. -/
theorem marker_remainder {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime)
    (packet : selectedPart (splitCofactor g S) T∣(centerSum g)^3) :
    remainder (splitCofactor g S) ((centerSum g)^3)∣
        selectedPart (splitCofactor g S) ((splitCofactor g S).natAbs.primeFactors \ T) ∧
      4*g 2 2<(3:ℤ)^9*729*remainder (splitCofactor g S) ((centerSum g)^3) := by
  have e := selected_factor (split_pos hg S) T hp
  have d := mul_dvd_mul packet
    (dvd_refl (selectedPart (splitCofactor g S) ((splitCofactor g S).natAbs.primeFactors \ T)))
  rw [e] at d
  obtain ⟨lp,lu⟩ := center_bound hg
  have cap := pow_le_pow_left₀ lp.le lu 3
  have size : (centerSum g)^3≤729*g 2 2^3 := cap.trans_eq (by ring)
  exact ⟨complementary_dvd (split_pos hg S) d,
    WholeSquareSplitQuarticCofactor.cubic_remainder hg prim hs (pow_pos lp 3) size⟩

#print axioms selected_factor
#print axioms packet_unchanged
#print axioms exact_remainder
#print axioms packet_dvd
#print axioms marker_remainder

end OMA.SemiMagicCubes.WholeSquareSplitCofactorPhase
