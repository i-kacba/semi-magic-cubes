import WholeSquareUnramifiedWidthCover
import WholeSquareCofactorCenterMoment
import WholeSquareOrdinaryTransversals
import SplitGapDeterminant

/-! Exact prime budgets and a sparse binary phase obstruction to moment carriers. -/
namespace OMA.SemiMagicCubes.WholeSquareMomentNumerator

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight
open WholeSquareQuarticNumerator (numerator weight)
open WholeSquareQuarticNumeratorWidth (uncovered)
open WholeSquareCofactorCenterMoment (defect squareTotal)
open WholeSquareCofactorCenterCRT (total)
open WholeSquareOrdinaryTransversals (even odd ordinary)
open WholeSquarePhasePartition (factorization_natAbs)
open WholeSquareBlackboard (padicValInt_pow)

private theorem depth_div_gcd {p : ℕ} [pr : Fact p.Prime] {a b : ℤ} (ha : 0 < a) (hb : b ≠ 0) :
    padicValInt p (WholeSquareGapRemainder.remainder a b) = padicValInt p a - padicValInt p b := by
  have lift : a / (Int.gcd a b : ℤ) = ((a.natAbs / a.natAbs.gcd b.natAbs : ℕ) : ℤ) := by
    change a / (a.natAbs.gcd b.natAbs : ℤ) = _
    rw [← Int.natAbs_of_nonneg ha.le]
    norm_cast
  unfold WholeSquareGapRemainder.remainder
  rw [lift, padicValInt.of_nat, ← Nat.factorization_def _ pr.out,
    Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd (Int.natAbs_ne_zero.mpr ha.ne') (Int.natAbs_ne_zero.mpr hb),
    Finsupp.inf_apply, factorization_natAbs, factorization_natAbs]
  omega

/-- The valuation identity also applies to modular approximants. -/
theorem numerator_depth {p : ℕ} [Fact p.Prime] {g : Grid ℤ}
    (hd : SixGaps.gapProduct g ≠ 0) (hk : minor g ≠ 0) (hm : (Matrix.of g).det ≠ 0)
    (hj : rootSteps g ≠ 0) :
    padicValInt p (numerator g 1) = 2 * padicValInt p (SixGaps.gapProduct g) -
      (2 * (padicValInt p (minor g) + padicValInt p (Matrix.of g).det) + padicValInt p (rootSteps g)) := by
  have kp := mul_ne_zero hk hm
  have wp := pow_ne_zero 2 kp
  unfold numerator weight
  rw [one_mul, depth_div_gcd (sq_pos_of_ne_zero hd) (mul_ne_zero wp hj), padicValInt_pow hd,
    padicValInt.mul wp hj, padicValInt_pow kp, padicValInt.mul hk hm]

theorem uncovered_depth {p : ℕ} [Fact p.Prime] {g : Grid ℤ} {V : ℤ}
    (hn : 0 < numerator g 1) (hv : V ≠ 0) :
    padicValInt p (uncovered g V) = padicValInt p (numerator g 1) - 2 * padicValInt p V := by
  unfold uncovered
  rw [depth_div_gcd hn (pow_ne_zero 2 hv), padicValInt_pow hv]

/-- On genuine grids this prime is entirely covered as soon as the carrier
contains three copies of the common depth of the six gaps. -/
theorem covered_at {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    {V : ℤ} (hv : V ≠ 0) {s : ℕ}
    (hΔ : padicValInt p (SixGaps.gapProduct g) ≤ 6*s)
    (hJ : 6*s ≤ padicValInt p (rootSteps g)) (hV : 3*s ≤ padicValInt p V) :
    padicValInt p (uncovered g V) = 0 := by
  have floor := WholeSquareQuarticNumerator.numerator_floor hg (by decide : (0:ℤ)<1)
  have hn : 0 < numerator g 1 := (sq_nonneg _).trans_lt (by simpa only [one_mul] using floor)
  rw [uncovered_depth hn hv, WholeSquareQuarticNumerator.numerator_depth hg p (by decide : (0:ℤ)<1)]
  simp only [padicValInt.one, zero_add]
  omega

abbrev Cell := Fin 3 × Fin 3

def phase : Fin 3 → Fin 3 → ℕ := ![![1,1,0], ![1,0,0], ![0,0,1]]

def seed : Grid ℤ := fun i j => 3 * 3^(phase i j)

def energy (L : Fin 3 → ℤ) (r : ℤ) : ℤ := ∑ i, (L i-r)^2

/-- The factor 124 comes from conjugating the moment of five roots of
phase a and four roots of phase a*w. This calculation is uniform in the
residue characteristic. -/
theorem sparse_phase_moment_norm {R : Type} [CommRing R] {w a r : R}
    (hw : w^2+w+1=0) (hr : 3*r=a*(5+4*w)) :
    (3*(3*r^2-a^2*(5+4*w^2)))*(2+12*w^2)=372*a^2 := by
  have C : 3*(3*r^2-a^2*(5+4*w^2))=3*a^2*(2+12*w) := by
    linear_combination (3*r+a*(5+4*w))*hr + 4*a^2*hw
  have norm : (2+12*w)*(2+12*w^2)=124 := by
    linear_combination (144*(w-1)+24)*hw
  rw [C,mul_assoc,norm]
  ring

private theorem seed_tests :
    ((minor seed : ℤ) : ZMod 13) ≠ 0 ∧
    (((Matrix.of seed).det : ℤ) : ZMod 13) ≠ 0 ∧
    ((defect seed 17 : ℤ) : ZMod 13) ≠ 0 ∧
    (∀ i j, ((17-seed i j : ℤ) : ZMod 13) ≠ 0) ∧
    ((energy (even seed) 17 : ℤ) : ZMod 13) ≠ 0 ∧
    ((energy (odd seed) 17 : ℤ) : ZMod 13) ≠ 0 ∧
    (∀ i, ((even seed i - 17 : ℤ) : ZMod 13) ≠ 0 ∧
      ((odd seed i - 17 : ℤ) : ZMod 13) ≠ 0) := by
  simp only [minor,m,Matrix.det_fin_three,Matrix.of_apply]
  decide +kernel

/-- The sparse phase has unit determinants, empty center mask, and avoids
both parity energies and every individual centered transversal. -/
theorem sparse_readouts {g : Grid ℤ} {r : ℤ}
    (red : ∀ i j, (g i j : ZMod 13) = (seed i j : ZMod 13))
    (hr : total g = 3*r) :
    ¬ (13:ℤ) ∣ minor g ∧ ¬ (13:ℤ) ∣ (Matrix.of g).det ∧
    ¬ (13:ℤ) ∣ defect g r ∧ (∀ i j, ¬ (13:ℤ) ∣ r-g i j) ∧
    ¬ (13:ℤ) ∣ energy (even g) r ∧ ¬ (13:ℤ) ∣ energy (odd g) r ∧
    (∀ i, ¬ (13:ℤ) ∣ even g i-r ∧ ¬ (13:ℤ) ∣ odd g i-r) := by
  have sum : (total g : ZMod 13) = (total seed : ZMod 13) := by
    simp only [total,Int.cast_sum,red]
  have sr : total seed = 3*17 := by decide +kernel
  rw [hr,sr] at sum
  push_cast at sum
  have rr : (r : ZMod 13) = 17 := mul_left_cancel₀ (by decide : (3:ZMod 13) ≠ 0) sum
  obtain ⟨hk,hd,hq,hc,he,ho,ht⟩ := seed_tests
  have ok (x : ℤ) (h : (x : ZMod 13) ≠ 0) : ¬ (13:ℤ) ∣ x :=
    fun d => h ((ZMod.intCast_zmod_eq_zero_iff_dvd x 13).mpr d)
  have es (i : Fin 3) : (even g i : ZMod 13) = (even seed i : ZMod 13) := by
    fin_cases i <;> simp [even,ordinary,Matrix.cons_val_two,red]
  have os (i : Fin 3) : (odd g i : ZMod 13) = (odd seed i : ZMod 13) := by
    fin_cases i <;> simp [odd,ordinary,Matrix.cons_val_two,red]
  refine ⟨ok _ ?_,ok _ ?_,ok _ ?_,fun i j => ok _ ?_,ok _ ?_,ok _ ?_,fun i => ⟨ok _ ?_,ok _ ?_⟩⟩
  · simpa only [minor,m,Int.cast_add,Int.cast_mul,Int.cast_sub,red] using hk
  · simpa only [Matrix.det_fin_three,Matrix.of_apply,Int.cast_add,Int.cast_mul,Int.cast_sub,red] using hd
  · simpa only [defect,squareTotal,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,
      Int.cast_sum,red,rr,Int.cast_ofNat] using hq
  · simpa only [Int.cast_sub,red,rr,Int.cast_ofNat] using hc i j
  · simpa only [energy,Int.cast_sum,Int.cast_sub,Int.cast_pow,es,rr,Int.cast_ofNat] using he
  · simpa only [energy,Int.cast_sum,Int.cast_sub,Int.cast_pow,os,rr,Int.cast_ofNat] using ho
  · simpa only [Int.cast_sub,es,rr,Int.cast_ofNat] using (ht i).1
  · simpa only [Int.cast_sub,os,rr,Int.cast_ofNat] using (ht i).2

#print axioms numerator_depth
#print axioms uncovered_depth
#print axioms covered_at
#print axioms sparse_phase_moment_norm
#print axioms sparse_readouts

end OMA.SemiMagicCubes.WholeSquareMomentNumerator
