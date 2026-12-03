import RowLabelDenominatorsLocal

/-! Exact reduced denominators of the four rational labels of an ordered cube row. -/

namespace OMA.SemiMagicCubes.RowLabelDenominators.Row

/-- Keep the full exponent of each split prime marking exactly the omitted form. -/
noncomputable def exponents (r : Row) (i : Fin 4) : ℕ →₀ ℕ := by
  classical
  exact r.w.factorization.filter (fun p => p%3=1 ∧ r.Only p i)

/-- The product of the selected full prime powers in the common root denominator. -/
noncomputable def rootDen (r : Row) (i : Fin 4) := (r.exponents i).prod (· ^ ·)

instance (r : Row) (p : ℕ) (i : Fin 4) : Decidable (r.Only p i) := by unfold Only; infer_instance

theorem rootDen_eq_prod (r : Row) (i : Fin 4) :
    r.rootDen i = ∏ p ∈ r.w.primeFactors.filter (fun p => p%3=1 ∧ r.Only p i), p^r.w.factorization p := by
  classical
  rw [rootDen,exponents,Finsupp.prod_filter_index,Finsupp.support_filter]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp [Nat.support_factorization]

private theorem exp_le (r : Row) (i : Fin 4) : r.exponents i≤r.w.factorization := by
  classical
  intro p
  simp only [exponents,Finsupp.filter_apply]
  split <;> simp

theorem rootDen_dvd (r : Row) (i : Fin 4) : r.rootDen i∣r.w :=
  Nat.prod_pow_dvd_of_le_factorization (r.exp_le i)

theorem rootDen_pos (r : Row) (i : Fin 4) : 0<r.rootDen i :=
  Nat.pos_of_dvd_of_pos (r.rootDen_dvd i) r.hw

theorem rootDen_factorization (r : Row) (i : Fin 4) (p : ℕ) :
    (r.rootDen i).factorization p = (r.exponents i) p :=
  congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_prod_pow_eq_self_of_le_factorization (r.exp_le i))

private theorem exclusive_unit (r : Row) {p : ℕ} (hp : p.Prime) {i : Fin 4}
    (sp : p%3=1) (only : r.Only p i) : ¬p∣3*r.other i := by
  intro h
  rcases hp.dvd_mul.mp h with d|d
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp d
    omega
  · obtain ⟨j,ne,div⟩ := (r.dvd_other_iff hp i).mp d
    exact only.2 j ne div

private theorem complementary_power (r : Row) {p : ℕ} (hp : p.Prime) (pw : p∣r.w)
    (i : Fin 4) (notOnly : ¬(p%3=1 ∧ r.Only p i)) : (p^r.w.factorization p)^3∣3*r.other i := by
  by_cases sp : p%3=1
  · have div : p∣r.other i := by
      by_contra no
      have none (j : Fin 4) (ne : j≠i) : ¬p∣r.L j := fun d => no (d.trans (r.form_dvd_other ne))
      obtain ⟨j,d⟩ := r.marks_split hp pw sp
      have s : p∣r.L j := ((dvd_pow_self p (hp.factorization_pos_of_dvd r.hw.ne' pw).ne').trans
        (dvd_pow_self _ (by decide : 3≠0))).trans d
      have e : j=i := by by_contra ne; exact none j ne s
      exact notOnly ⟨sp,e ▸ s,none⟩
    obtain ⟨j,ne,d⟩ := (r.dvd_other_iff hp i).mp div
    exact dvd_mul_of_dvd_right ((r.lift_form hp pw sp d).trans (r.form_dvd_other ne)) _
  · exact r.nonsplit_clears hp sp i

private theorem den_val (r : Row) (i : Fin 4) (p : ℕ) :
    (r.label i).den.factorization p = (r.w^3).factorization p-(3*r.other i).factorization p := by
  have n0 : 3*r.other i≠0 := (mul_pos (by decide) (r.other_pos i)).ne'
  have w0 := pow_ne_zero 3 r.hw.ne'
  rw [label,Rat.den_mkRat,if_neg w0,Int.natAbs_natCast,Nat.factorization_div (Nat.gcd_dvd_left ..),
    Finsupp.tsub_apply,Nat.factorization_gcd w0 n0,Finsupp.inf_apply]
  omega

/-- Exact valuation with the exponent at every prime in the common denominator.
A shared mark, a nonsplit prime, or an unmarked prime contributes zero. -/
theorem label_valuation (r : Row) (i : Fin 4) (p : ℕ) :
    (r.label i).den.factorization p = 3*(r.exponents i) p := by
  classical
  rw [r.den_val,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,exponents,Finsupp.filter_apply]
  by_cases z : r.w.factorization p=0
  · simp [z]
  have hp : p.Prime := by by_contra q; exact z (Nat.factorization_eq_zero_of_not_prime _ q)
  have pw : p∣r.w := by by_contra q; exact z (Nat.factorization_eq_zero_of_not_dvd q)
  split_ifs with only
  · rw [Nat.factorization_eq_zero_of_not_dvd (r.exclusive_unit hp only.1 only.2),Nat.sub_zero]
  · have d := r.complementary_power hp pw i only
    rw [←pow_mul] at d
    have le := (hp.pow_dvd_iff_le_factorization (mul_pos (by decide) (r.other_pos i)).ne').mp d
    omega

/-- Each reduced denominator is a perfect cube of the exclusive prime-power part. -/
theorem label_den (r : Row) (i : Fin 4) : (r.label i).den=(r.rootDen i)^3 := by
  apply Nat.eq_of_factorization_eq (r.label i).den_ne_zero (pow_ne_zero _ (r.rootDen_pos i).ne')
  intro p
  rw [r.label_valuation,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,r.rootDen_factorization]

theorem label_den_dvd (r : Row) (i : Fin 4) : (r.label i).den∣r.w^3 := by
  rw [r.label_den]; exact pow_dvd_pow_of_dvd (r.rootDen_dvd i) 3

theorem prime_dvd_rootDen_iff (r : Row) {p : ℕ} (hp : p.Prime) (i : Fin 4) :
    p∣r.rootDen i ↔ p∣r.w ∧ p%3=1 ∧ r.Only p i := by
  classical
  constructor
  · intro d
    have e := hp.factorization_pos_of_dvd (r.rootDen_pos i).ne' d
    rw [r.rootDen_factorization,exponents,Finsupp.filter_apply] at e
    split_ifs at e with own
    · exact ⟨d.trans (r.rootDen_dvd i),own⟩
    · omega
  · rintro ⟨pw,sp,own⟩
    by_contra no
    have e := Nat.factorization_eq_zero_of_not_dvd no
    rw [r.rootDen_factorization,exponents,Finsupp.filter_apply,if_pos ⟨sp,own⟩] at e
    exact (hp.factorization_pos_of_dvd r.hw.ne' pw).ne' e

theorem prime_dvd_label_den_iff (r : Row) {p : ℕ} (hp : p.Prime) (i : Fin 4) :
    p∣(r.label i).den ↔ p∣r.w ∧ p%3=1 ∧ r.Only p i := by
  rw [r.label_den,←r.prime_dvd_rootDen_iff hp]
  exact ⟨hp.dvd_of_dvd_pow,fun d => d.trans (dvd_pow_self _ (by decide : 3≠0))⟩

theorem rootDen_coprime (r : Row) {i j : Fin 4} (ne : i≠j) : (r.rootDen i).Coprime (r.rootDen j) := by
  by_contra no
  obtain ⟨p,hp,di,dj⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
  have oi := ((r.prime_dvd_rootDen_iff hp i).mp di).2.2
  have oj := ((r.prime_dvd_rootDen_iff hp j).mp dj).2.2
  exact oi.2 j ne.symm oj.1

theorem den_coprime (r : Row) {i j : Fin 4} (ne : i≠j) : (r.label i).den.Coprime (r.label j).den := by
  rw [r.label_den,r.label_den]
  exact ((r.rootDen_coprime ne).pow_left _).pow_right _

theorem product_dvd (r : Row) : (∏ i : Fin 4, r.rootDen i)∣r.w := by
  exact Fintype.prod_dvd_of_isRelPrime (fun _ _ ne => Nat.coprime_iff_isRelPrime.mp (r.rootDen_coprime ne))
    r.rootDen_dvd

/-- Residue patterns in index order: only a=b, only b=c, only a=c, or all distinct modulo p. -/
def Pattern (r : Row) (p : ℕ) : Fin 4 → Prop :=
  ![p∣r.L 0 ∧ ¬p∣r.L 1, p∣r.L 1 ∧ ¬p∣r.L 0, p∣r.L 2 ∧ ¬p∣r.L 0,
    ¬p∣r.L 0 ∧ ¬p∣r.L 1 ∧ ¬p∣r.L 2]

theorem only_iff_pattern (r : Row) {p : ℕ} (hp : p.Prime) (pw : p∣r.w) (sp : p%3=1) (i : Fin 4) :
    r.Only p i ↔ r.Pattern p i := by
  have sum := r.sum_iff_distinct hp pw sp
  have add : r.L 2=r.L 0+r.L 1 := by
    have := r.ab; have := r.bc; dsimp [L,RowThreeSplitLines.form]; omega
  have d01 (x : p∣r.L 0) : p∣r.L 2 ↔ p∣r.L 1 := by rw [add]; exact Nat.dvd_add_right x
  have d10 (x : p∣r.L 1) : p∣r.L 2 ↔ p∣r.L 0 := by rw [add]; exact Nat.dvd_add_left x
  fin_cases i <;> simp [Only,Pattern,Fin.forall_fin_succ] <;> tauto

/-- Four nonintegral labels require four different split primes with the indicated
residue patterns, without any restriction on the remaining primes of w. -/
theorem four_primes (r : Row) (all : ∀ i, (r.label i).den≠1) :
    ∃ p : Fin 4 → ℕ, Function.Injective p ∧ ∀ i, (p i).Prime ∧ p i∣r.w ∧ p i%3=1 ∧ r.Pattern (p i) i := by
  classical
  choose p hp dvd using fun i => Nat.exists_prime_and_dvd (all i)
  have marks (i) := (r.prime_dvd_label_den_iff (hp i) i).mp (dvd i)
  refine ⟨p,?_,fun i => ⟨hp i,(marks i).1,(marks i).2.1,(r.only_iff_pattern (hp i) (marks i).1
    (marks i).2.1 i).mp (marks i).2.2⟩⟩
  intro i j e
  by_contra ne
  exact (marks i).2.2.2 j (Ne.symm ne) (e ▸ (marks j).2.2.1)

#print axioms rootDen_eq_prod
#print axioms label_valuation
#print axioms label_den
#print axioms label_den_dvd
#print axioms prime_dvd_label_den_iff
#print axioms den_coprime
#print axioms product_dvd
#print axioms only_iff_pattern
#print axioms four_primes

end OMA.SemiMagicCubes.RowLabelDenominators.Row
