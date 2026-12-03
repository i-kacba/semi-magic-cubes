import DifferencePrimeCharacters

/-! The denominator left after removing the four exclusive factors controls
the common factor of the two consecutive root differences at every prime. -/

namespace OMA.SemiMagicCubes.ResidualRowDenominator

open RowLabelDenominators Row.Differences

private theorem nonsplit_power (r : Row) (s : r.Differences) {p : ℕ} (hp : p.Prime)
    (ns : p%3≠1) : (p^r.w.factorization p)^3 ∣ 3*s.h := by
  let P := p^r.w.factorization p
  have inert (q : ℕ) (hq : q.Prime) (d : q∣P) : q%3≠1 := by
    rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow d)]
  have ds := (RowTwoSplitBound.row_marks (Nat.ordProj_dvd r.w p) inert
    r.cop r.ab r.bc r.hb r.hc).2
  have scale : OneGapDenominator.cN P∣3 := by unfold OneGapDenominator.cN; split <;> decide
  have first := (ds (r.b-r.a) (by simp)).trans (Nat.mul_dvd_mul scale (dvd_refl _))
  have second := (ds (r.c-r.b) (by simp)).trans (Nat.mul_dvd_mul scale (dvd_refl _))
  rw [s.b_eq,Nat.add_sub_cancel_left] at first
  rw [s.c_eq,Nat.add_sub_cancel_left] at second
  simpa only [Nat.gcd_mul_left,Nat.gcd_mul_right,s.cop.gcd_eq_one,one_mul] using Nat.dvd_gcd first second

theorem cube_dvd (r : Row) (s : r.Differences) :
    r.w^3 ∣ 3*s.h*(∏ i : Fin 4, r.rootDen i)^3 := by
  classical
  let D := ∏ i : Fin 4, r.rootDen i
  have pos : 0 < 3*s.h*D^3 :=
    Nat.mul_pos (Nat.mul_pos (by decide) s.hp) (pow_pos (Finset.prod_pos fun i _ => r.rootDen_pos i) _)
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ r.hw.ne') pos.ne').mp
  intro p hp
  apply (hp.pow_dvd_iff_le_factorization pos.ne').mp
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.mul_comm 3,pow_mul]
  by_cases pw : p∣r.w
  · by_cases use : ∃ i, p ∣ r.rootDen i
    · obtain ⟨i,hi⟩ := use
      obtain ⟨_,split,only⟩ := (r.prime_dvd_rootDen_iff hp i).mp hi
      have powi : p^r.w.factorization p ∣ r.rootDen i := by
        rw [r.rootDen_eq_prod]
        apply Finset.dvd_prod_of_mem (fun q => q^r.w.factorization q)
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,pw,r.hw.ne'⟩,split,only⟩
      have powD := powi.trans (Finset.dvd_prod_of_mem r.rootDen (Finset.mem_univ i))
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd powD 3) _
    · have unmarked (i : Fin 4) : ¬p ∣ r.rootDen i := fun hi => use ⟨i,hi⟩
      by_cases split : p%3=1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (DifferencePrimeCharacters.unmarked_power r s hp pw split unmarked) 3) _
      · exact dvd_mul_of_dvd_left (nonsplit_power r s hp split) _
  · simp [Nat.factorization_eq_zero_of_not_dvd pw]

theorem residual_cube_dvd (r : Row) (s : r.Differences) :
    (r.w / ∏ i : Fin 4, r.rootDen i)^3 ∣ 3*s.h := by
  let D := ∏ i : Fin 4, r.rootDen i
  have pos : 0<D := Finset.prod_pos fun i _ => r.rootDen_pos i
  apply (Nat.mul_dvd_mul_iff_right (pow_pos pos 3)).mp
  change (r.w/D)^3*D^3 ∣ 3*s.h*D^3
  rw [←mul_pow,Nat.div_mul_cancel r.product_dvd]
  exact cube_dvd r s

#print axioms cube_dvd
#print axioms residual_cube_dvd

/-- No exclusive prime can divide both adjacent root differences. -/
theorem coprime_product (r : Row) (s : r.Differences) :
    s.h.Coprime (∏ i : Fin 4, r.rootDen i) := by
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro i
  by_contra no
  obtain ⟨p,hp,ph,pi⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
  have only := ((r.prime_dvd_rootDen_iff hp i).mp pi).2.2
  have first : p ∣ r.L 0 := by
    change p ∣ r.b-r.a
    rw [s.b_eq,Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_right ph _
  have second : p ∣ r.L 1 := by
    change p ∣ r.c-r.b
    rw [s.c_eq,Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_right ph _
  by_cases eq : i=0
  · subst i; exact only.2 1 (by decide) second
  · exact only.2 0 (Ne.symm eq) first

/-- The two original gaps bound the multiplier of the residual cube. -/
theorem common_dvd (r : Row) (s : r.Differences) :
    s.h ∣ r.H.gcd r.K * (r.w / ∏ i : Fin 4, r.rootDen i)^3 := by
  let D := ∏ i : Fin 4, r.rootDen i
  have gap {g z t : ℕ} (e : z^3 = r.a^3+g*r.w^3) (z' : z=r.a+t*s.h) :
      s.h ∣ g*r.w^3 := by
    refine ⟨t*(z^2+z*r.a+r.a^2),?_⟩
    rw [z'] at e ⊢
    nlinarith only [e]
  have both := Nat.dvd_gcd (gap r.hb s.b_eq) (gap r.hc s.c_eq_a)
  rw [Nat.gcd_mul_right] at both
  apply ((coprime_product r s).pow_right 3).dvd_of_dvd_mul_right
  change s.h ∣ (r.H.gcd r.K * (r.w/D)^3) * D^3
  rwa [mul_assoc,←mul_pow,Nat.div_mul_cancel r.product_dvd]

/-- A single positive divisor of 3 gcd(H,K) gives the exact common factor. -/
theorem residual_multiplier (r : Row) (s : r.Differences) :
    ∃ e : ℕ, e ∣ 3*r.H.gcd r.K ∧
      3*s.h = e*(r.w / ∏ i : Fin 4, r.rootDen i)^3 := by
  let R := r.w / ∏ i : Fin 4, r.rootDen i
  have pos : 0 < R := Nat.div_pos (Nat.le_of_dvd r.hw r.product_dvd)
    (Finset.prod_pos fun i _ => r.rootDen_pos i)
  obtain ⟨e,he⟩ := residual_cube_dvd r s
  change 3*s.h = R^3*e at he
  refine ⟨e,?_,he.trans (mul_comm ..)⟩
  apply (Nat.mul_dvd_mul_iff_right (pow_pos pos 3)).mp
  rw [mul_comm e,←he,mul_assoc]
  exact Nat.mul_dvd_mul (dvd_refl 3) (common_dvd r s)

#print axioms coprime_product
#print axioms common_dvd
#print axioms residual_multiplier

end OMA.SemiMagicCubes.ResidualRowDenominator
