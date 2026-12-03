import ExclusiveDiagonal3926TranslationFive
import FourthLabelClasses
import ResidualMultiplierThree

/-! Simultaneous restrictions on the primitive denominator, residual multiplier and
prime divisors of the fourth denominator at the two marked gaps. -/

namespace OMA.SemiMagicCubes.FiveTwistDenominators

open RowLabelDenominators ExclusiveDiagonal3926TranslationFive

abbrev twist (r : Row) : ℕ × ℕ × ℕ :=
  (r.differences.twist 0, r.differences.twist 1, r.differences.twist 2)

/-- The same coefficient triple must pass at every listed prime. -/
def choices (three : Bool) (primes : List ℕ) :=
  (ResidualMultiplierThree.atThree three).filter fun t =>
    five.contains t.2 && primes.all (fun p => (FourthLabelRatio.candidates p).contains t.2)

theorem row_choices (r : Row) (hH : r.H=152551) (hK : r.K=8727992)
    (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p ∧ p ∣ r.rootDen 3) :
    ∃ e : ℕ, e ∣ 399 ∧ 3*r.differences.h = e*(r.w/∏ i : Fin 4,r.rootDen i)^3 ∧
      (e, twist r) ∈ choices (decide (3∣r.w)) ps := by
  obtain ⟨e, ed, eq, hm⟩ := ResidualMultiplierThree.row_cases r hH hK
  have hits : ps.all (fun p => (FourthLabelRatio.candidates p).contains (twist r)) = true :=
    List.all_eq_true.mpr fun p mem => List.contains_iff_mem.mpr
      (FourthLabelRatio.mem_candidates r hH hK (hp p mem).1 (hp p mem).2)
  have keep : five.contains (twist r) = true := List.contains_iff_mem.mpr (row_five r hH hK)
  refine ⟨e, ed, eq, List.mem_filter.mpr ⟨hm, ?_⟩⟩
  change (five.contains (twist r) && ps.all (fun p => (FourthLabelRatio.candidates p).contains (twist r))) = true
  simp only [keep, hits, Bool.true_and]

theorem no_prime_table :
    choices true [] = [(7,1,7,8),(133,1147,64477,65624)] ∧
    choices false [] = [(21,1,7,8),(3,31,151,182),(3,37,1,38),
      (3,4921,1,8),(399,1147,64477,65624)] := by decide +kernel

/-- Each row gives the permissible pairs (multiplier, twist), first when
3 divides the primitive denominator, then when it does not. -/
theorem one_prime_table :
    ([7,19,67,109,127] : List ℕ).map (fun p => (choices true [p], choices false [p])) =
      [([],[(3,37,1,38)]),
       ([(7,1,7,8)],[(21,1,7,8),(3,31,151,182)]),
       ([(133,1147,64477,65624)],[(3,37,1,38),(399,1147,64477,65624)]),
       ([(133,1147,64477,65624)],[(3,31,151,182),(3,4921,1,8),(399,1147,64477,65624)]),
       ([],[(3,4921,1,8)])] := by decide +kernel

/-- The factor 7 in either residual multiplier forces a common factor of the
three root differences when 3 divides the primitive denominator. -/
theorem seven_dvd_content (r : Row) (hH : r.H=152551) (hK : r.K=8727992) (hw : 3 ∣ r.w) :
    7 ∣ r.differences.h := by
  obtain ⟨e, _, eq, mem⟩ := row_choices r hH hK [] (by simp)
  simp only [hw, decide_true, no_prime_table.1, List.mem_cons, List.not_mem_nil, or_false] at mem
  have he : 7 ∣ e := by
    rcases mem with a | b
    · have h := congrArg Prod.fst a
      change e = 7 at h
      rw [h]
    · have h := congrArg Prod.fst b
      change e = 133 at h
      rw [h]
      decide
  have hh : 7 ∣ 3*r.differences.h := by
    rw [eq]
    exact dvd_mul_of_dvd_left he _
  exact ((Nat.Prime.dvd_mul (by decide : Nat.Prime 7)).mp hh).resolve_left (by decide)

/-- If 3 divides the primitive denominator, 7 cannot occur in any of the four
exclusive factors of that denominator. -/
theorem no_exclusive_seven (r : Row) (hH : r.H=152551) (hK : r.K=8727992)
    (hw : 3 ∣ r.w) (i : Fin 4) : ¬7 ∣ r.rootDen i := by
  intro hd
  have prod := hd.trans (Finset.dvd_prod_of_mem r.rootDen (Finset.mem_univ i))
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨7, by decide, seven_dvd_content r hH hK hw, prod⟩)
      (ResidualRowDenominator.coprime_product r r.differences)

/-- In the denominator branch 3 ∣ w, the 7-adic valuation of
the common root difference is determined even when 7 divides w. -/
theorem content_order_seven (r : Row) (hH : r.H=152551) (hK : r.K=8727992) (hw : 3 ∣ r.w) :
    r.differences.h.factorization 7 = 1 + 3*r.w.factorization 7 := by
  let D := ∏ i : Fin 4, r.rootDen i
  have nd : ¬7 ∣ D := fun hd => (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨7,by decide,seven_dvd_content r hH hK hw,hd⟩) (ResidualRowDenominator.coprime_product r _)
  have rem : (r.w/D).factorization 7 = r.w.factorization 7 := by
    rw [Nat.factorization_div r.product_dvd,Finsupp.tsub_apply,Nat.factorization_eq_zero_of_not_dvd nd,Nat.sub_zero]
  have dp : 0 < D := Finset.prod_pos fun i _ => r.rootDen_pos i
  have rp : r.w/D ≠ 0 := (Nat.div_pos (Nat.le_of_dvd r.hw r.product_dvd) dp).ne'
  obtain ⟨e,ed,eq,mem⟩ := row_choices r hH hK [] (by simp)
  have e0 : e ≠ 0 := ne_zero_of_dvd_ne_zero (by decide : (399:ℕ) ≠ 0) ed
  simp only [hw, decide_true, no_prime_table.1, List.mem_cons, List.not_mem_nil, or_false] at mem
  have ev : e.factorization 7 = 1 := by
    rcases mem with a|b
    · have h : e=7 := congrArg Prod.fst a
      rw [h]
      decide +kernel
    · have h : e=133 := congrArg Prod.fst b
      rw [h]
      decide +kernel
  change 3*r.differences.h = e*(r.w/D)^3 at eq
  have v := congrArg (fun n : ℕ => n.factorization 7) eq
  change (3*r.differences.h).factorization 7 = (e*(r.w/D)^3).factorization 7 at v
  rw [Nat.factorization_mul (by decide : (3:ℕ)≠0) r.differences.hp.ne',
    Nat.factorization_mul e0 (pow_ne_zero 3 rp),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,rem,ev,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(7:ℕ)∣3)] at v
  omega


/-- Among 7, 19, 67, 109, 127 these are exactly the unordered pairs of
distinct primes that share no allowable twist in either denominator branch. -/
def smallPrimes : List ℕ := [7,19,67,109,127]

theorem pair_table :
    ((smallPrimes.flatMap fun p => smallPrimes.map fun q => (p,q)).filter fun (p,q) =>
      decide (p<q) && (choices true [p,q]).isEmpty && (choices false [p,q]).isEmpty) =
    [(7,19),(7,109),(7,127),(19,67),(19,127),(67,127)] := by decide +kernel

theorem incompatible (r : Row) (hH : r.H=152551) (hK : r.K=8727992) {p q : ℕ}
    (mem : (p,q) ∈ ([(7,19),(7,109),(7,127),(19,67),(19,127),(67,127)] : List (ℕ × ℕ))) :
    ¬ (p ∣ r.rootDen 3 ∧ q ∣ r.rootDen 3) := by
  have small := mem
  rw [←pair_table, List.mem_filter] at mem
  have ps : p.Prime ∧ q.Prime := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at small
    rcases small with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  intro ⟨hp,hq⟩
  obtain ⟨_,_,_,hm⟩ := row_choices r hH hK [p,q] (by
    intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl
    · exact ⟨ps.1,hp⟩
    · exact ⟨ps.2,hq⟩)
  have both := mem.2
  simp only [Bool.and_eq_true, List.isEmpty_iff] at both
  cases h : decide (3 ∣ r.w) <;> simp [h, both.1.2, both.2] at hm

#print axioms row_choices
#print axioms no_prime_table
#print axioms one_prime_table
#print axioms seven_dvd_content
#print axioms no_exclusive_seven
#print axioms content_order_seven
#print axioms pair_table
#print axioms incompatible
end OMA.SemiMagicCubes.FiveTwistDenominators
