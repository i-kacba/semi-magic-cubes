import WholeSquareSplitCofactorPhase

/-! The fixed-center marker absorbs only bounded binary-phase overlap. -/
namespace OMA.SemiMagicCubes.WholeSquareSplitCofactorBinary

open ResearchClaims WholeSquareRamifiedCofactor
open WholeSquareSplitCofactorPhase (selected_factor)
open WholeSquareSplitPhase (selectedPart)
open WholeSquareCofactorStepPhase (centerSum center_bound)
open WholeSquareUncreditedGap (selectedPart_depth)
open WholeSquarePhasePartition (factorization_natAbs)
open WholeSquareGapRemainder (remainder complementary_dvd)
open scoped BigOperators

structure BinaryPrecision (g : Grid ℤ) (p s : ℕ) (w : ℤ) (b : Grid Bool) : Prop where
  anchor : b 0 0 = false
  unit : ¬ (p:ℤ)∣g 0 0
  cyclotomic : (p:ℤ)^s∣w^2+w+1
  entries : ∀ i j, (p:ℤ)^s∣g i j-(if b i j then w else 1)*g 0 0

private theorem count_norm (k : ℤ) (lo : 0≤k) (hi : k≤8) :
    (6-k)^2-(6-k)*k+k^2∣(4788:ℤ) := by
  interval_cases k <;> decide

/-- Every digit common to the binary phase precision and the marker
divides the same numerical norm bound, regardless of the binary mask. -/
theorem marker_digit {g : Grid ℤ} {p s d : ℕ} {w : ℤ} {b : Grid Bool}
    (hp : p.Prime) (h : BinaryPrecision g p s w b) (ds : d ≤ s)
    (digit : (p:ℤ)^d∣centerSum g) : (p:ℤ)^d∣4788 := by
  let c : Grid ℤ := fun i j => if b i j then 1 else 0
  let k := ∑ i, ∑ j, c i j
  let a := g 0 0
  have size (i j : Fin 3) : 0≤c i j ∧ c i j≤1 := by cases e : b i j <;> simp [c,e]
  have lo : 0≤k := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (size i j).1
  have hi : k≤8 := by
    have zero : c 0 0=0 := by simp [c,h.anchor]
    have one : (∑ j, c 0 j)≤2 := by
      rw [Fin.sum_univ_three,zero]
      linarith only [(size 0 1).2,(size 0 2).2]
    have all (i : Fin 3) : (∑ j, c i j)≤3 := by
      rw [Fin.sum_univ_three]
      linarith only [(size i 0).2,(size i 1).2,(size i 2).2]
    dsimp only [k]
    rw [Fin.sum_univ_three]
    linarith only [one,all 1,all 2]
  have entry (i j : Fin 3) : (p:ℤ)^d∣g i j-(1+(w-1)*c i j)*a := by
    have e : 1+(w-1)*c i j=(if b i j then w else 1) := by
      cases v : b i j <;> simp [c,v]
    rw [e]
    exact (pow_dvd_pow _ ds).trans (h.entries i j)
  have sum : (p:ℤ)^d∣centerSum g-((6-k)+k*w)*a := by
    have div : (p:ℤ)^d∣∑ i, ∑ j, (g i j-(1+(w-1)*c i j)*a) :=
      Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => entry i j
    convert div using 1
    simp only [centerSum,k,a,Fin.sum_univ_three]
    ring
  have ra : (p:ℤ)^d∣((6-k)+k*w)*a := by
    have t := dvd_sub digit sum
    rwa [show centerSum g-(centerSum g-((6-k)+k*w)*a)=((6-k)+k*w)*a by ring] at t
  have cop : IsCoprime ((p:ℤ)^d) a :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h.unit).pow_left
  have r : (p:ℤ)^d∣(6-k)+k*w := cop.dvd_of_dvd_mul_right ra
  have cy : (p:ℤ)^d∣w^2+w+1 := (pow_dvd_pow _ ds).trans h.cyclotomic
  have n := dvd_add (r.mul_right ((6-k)-k-k*w)) (cy.mul_left (k^2))
  rw [show ((6-k)+k*w)*((6-k)-k-k*w)+k^2*(w^2+w+1)=(6-k)^2-(6-k)*k+k^2 by ring] at n
  exact n.trans (count_norm k lo hi)

private theorem thirtysix_unit {p : ℕ} (hp : p.Prime) (split : p%3=1) :
    ¬ (p:ℤ)∣36 := by
  have pr := Nat.prime_iff_prime_int.mp hp
  have two : ¬ (p:ℤ)∣2 := by
    intro d
    have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast d)
    omega
  have three : ¬ (p:ℤ)∣3 := by
    intro d
    have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast d)
    omega
  rw [show (36:ℤ)=2^2*3^2 by decide]
  exact pr.not_dvd_mul (fun d => two (pr.dvd_of_dvd_pow d)) (fun d => three (pr.dvd_of_dvd_pow d))

/-- Away from the two exceptional split primes, the marker is a unit.
The gap depths can be unequal in this assertion. -/
theorem marker_unit {g : Grid ℤ} {p s : ℕ} {w : ℤ} {b : Grid Bool}
    (hp : p.Prime) (split : p%3=1) (away : ¬ (p:ℤ)∣133) (sp : 0<s)
    (h : BinaryPrecision g p s w b) : ¬ (p:ℤ)∣centerSum g := by
  intro d
  have e := marker_digit hp h (d:=1) sp (by simpa only [pow_one] using d)
  rw [pow_one,show (4788:ℤ)=36*133 by decide] at e
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_mul (thirtysix_unit hp split) away e

/-- A selected binary-phase contribution can meet the marker cube only
in the two split primes in the list of norms. The masks may vary by prime. -/
theorem overlap_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (S T : Finset ℕ) (s : ℕ → ℕ)
    (hp : ∀ p ∈ T, p.Prime)
    (pattern : ∀ p ∈ T, ∃ w b, BinaryPrecision g p (s p) w b)
    (depth : ∀ p ∈ T, padicValInt p (splitCofactor g S)≤6*s p) :
    (Int.gcd (selectedPart (splitCofactor g S) T) ((centerSum g)^3):ℤ)∣(133:ℤ)^6 := by
  let Q := splitCofactor g S
  let B := selectedPart Q T
  let L := centerSum g
  have bp : 0<B := by
    unfold B selectedPart
    exact Finset.prod_pos fun p pm => pow_pos (Int.natCast_pos.mpr (hp p pm).pos) _
  have lp : 0<L := (center_bound hg).1
  have gz : Int.gcd B (L^3) ≠ 0 := (Int.gcd_pos_of_ne_zero_left _ bp.ne').ne'
  apply Int.natAbs_dvd_natAbs.mp
  simp only [Int.natAbs_natCast]
  apply (Nat.factorization_le_iff_dvd gz (by decide : ((133:ℤ)^6).natAbs≠0)).mp
  intro p
  by_cases pr : p.Prime
  · let : Fact p.Prime := ⟨pr⟩
    rw [Int.gcd_def,Nat.factorization_gcd (Int.natAbs_ne_zero.mpr bp.ne')
      (Int.natAbs_ne_zero.mpr (pow_ne_zero _ lp.ne')),Finsupp.inf_apply]
    change min (B.natAbs.factorization p) ((L^3).natAbs.factorization p)≤_
    rw [factorization_natAbs,factorization_natAbs,factorization_natAbs,
      show B=selectedPart Q T by rfl,selectedPart_depth Q T hp,
      WholeSquareBlackboard.padicValInt_pow lp.ne',
      WholeSquareBlackboard.padicValInt_pow (by decide : (133:ℤ)≠0)]
    by_cases pm : p∈T
    · rw [if_pos pm]
      by_cases qd : (p:ℤ)∣Q
      · obtain ⟨w,b,binary⟩ := pattern p pm
        let d := min (s p) (padicValInt p L)
        have div : (p:ℤ)^d∣L := (pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd _)
        have e := marker_digit pr binary (min_le_left _ _) div
        have v : min (s p) (padicValInt p L) ≤ padicValInt p (4788:ℤ) :=
          ((padicValInt_dvd_iff (p:=p) _ _).mp e).resolve_left (by decide)
        have qsplit := split_support hg S pr qd
        rw [show (4788:ℤ)=36*133 by decide,
          padicValInt.mul (by decide : (36:ℤ)≠0) (by decide : (133:ℤ)≠0),
          padicValInt.eq_zero_of_not_dvd (thirtysix_unit pr qsplit),zero_add] at v
        have h : padicValInt p Q≤6*s p := depth p pm
        omega
      · simp [padicValInt.eq_zero_of_not_dvd qd]
    · simp [pm]
  · simp [Nat.factorization_eq_zero_of_not_prime _ pr]

/-- The complete binary-phase part survives fixed-center cancellation
apart from the bounded overlap, on grids with arbitrary other phases. -/
theorem binary_survives {g : Grid ℤ} (hg : SortedRootGrid g) (S T : Finset ℕ) (s : ℕ → ℕ)
    (hp : ∀ p ∈ T, p.Prime)
    (pattern : ∀ p ∈ T, ∃ w b, BinaryPrecision g p (s p) w b)
    (depth : ∀ p ∈ T, padicValInt p (splitCofactor g S)≤6*s p) :
    selectedPart (splitCofactor g S) T∣
      (133:ℤ)^6*remainder (splitCofactor g S) ((centerSum g)^3) := by
  let Q := splitCofactor g S
  let B := selectedPart Q T
  let V := (centerSum g)^3
  let R := remainder Q V
  have bp : 0<B := by
    unfold B selectedPart
    exact Finset.prod_pos fun p pm => pow_pos (Int.natCast_pos.mpr (hp p pm).pos) _
  have bq : B∣Q := ⟨_,(selected_factor (split_pos hg S) T hp).symm⟩
  have qv : Q∣V*R := by
    have e : R*(Int.gcd Q V:ℤ)=Q := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
    rw [←e,mul_comm V R]
    exact mul_dvd_mul (dvd_refl R) (Int.gcd_dvd_right _ _)
  have r : remainder B V∣R := complementary_dvd bp (bq.trans qv)
  have g : (Int.gcd B V:ℤ)∣(133:ℤ)^6 := overlap_dvd hg S T s hp pattern depth
  have t := mul_dvd_mul g r
  rwa [mul_comm (Int.gcd B V:ℤ),remainder,Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)] at t

#print axioms marker_digit
#print axioms marker_unit
#print axioms overlap_dvd
#print axioms binary_survives

end OMA.SemiMagicCubes.WholeSquareSplitCofactorBinary
