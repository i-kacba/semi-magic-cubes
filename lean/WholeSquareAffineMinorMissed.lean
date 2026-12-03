import WholeSquareAffineMinorResidual

/-! The exact prime valuations omitted by the captured factor. -/
namespace OMA.SemiMagicCubes.WholeSquareAffineMinorMissed

open ResearchClaims CompatibleGap WholeSquareAffineMinorFactors WholeSquareAffineMinorBlocks
open WholeSquareAffineMinorExact (rootSpacings)
open WholeSquareAffineMinorResidual Finset

theorem captured_valuation {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [hp : Fact p.Prime] :
    padicValInt p (capturedFactor g)=exponent p g := by
  classical
  let Δ := SixGaps.gapProduct g
  let S := Δ.natAbs.primeFactors
  let N := ∏ q ∈ S, q^exponent q g
  have e : capturedFactor g=(N:ℤ) := by
    simp only [capturedFactor,N,S,Δ,Nat.cast_prod,Nat.cast_pow]
  rw [e,padicValInt.of_nat,←Nat.factorization_def _ hp.out]
  have prime (q : ℕ) (hq : q∈S) := Nat.prime_of_mem_primeFactors hq
  unfold N
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (prime q hq).ne_zero)]
  have away (q : ℕ) (hq : q∈S) (ne : q≠p) : (q^exponent q g).factorization p=0 := by
    have v : q.factorization p=0 := by
      by_contra nf
      exact ne ((prime q hq).eq_of_factorization_pos nf)
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,v,mul_zero]
  by_cases mem : p∈S
  · rw [Finset.sum_eq_single_of_mem p mem (fun q hq ne => away q hq ne),
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hp.out.factorization_self,mul_one]
  · have no : ¬ (p:ℤ) ∣ Δ := fun h =>
      mem (Nat.mem_primeFactors.mpr ⟨hp.out,Int.ofNat_dvd_left.mp h,
        Int.natAbs_ne_zero.mpr (ResidualGapProduct.gapProduct_pos hg).ne'⟩)
    have n : exponent p g=0 := by
      by_contra nz
      apply no
      exact (dvd_pow_self _ nz).trans ((local_dvd hp.out hg).trans (Int.gcd_dvd_left _ _))
    rw [Finset.sum_eq_zero (fun q hq => away q hq (fun eq => mem (eq ▸ hq))),n]

theorem remaining_valuation {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime] :
    padicValInt p (remainingFactor g) =
      padicValInt p (SixGaps.gapProduct g)-exponent p g := by
  have h := congrArg (padicValInt p) (factorization hg)
  rw [padicValInt.mul (factor_pos g).ne' (remaining_pos hg).ne',captured_valuation hg] at h
  omega

theorem nonunit_remaining {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime]
    (nonunit : ∃ i j, (p:ℤ) ∣ g i j) :
    padicValInt p (remainingFactor g)=padicValInt p (SixGaps.gapProduct g) := by
  classical
  obtain ⟨i,j,d⟩ := nonunit
  have no : ¬ ∀ i j, ¬ (p:ℤ) ∣ g i j := fun h => h i j d
  rw [remaining_valuation hg,exponent,if_neg no,Nat.sub_zero]

theorem inert_unit_remaining {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [hp : Fact p.Prime]
    (inert : p%3=2) (unit : ∀ i j, ¬ (p:ℤ) ∣ g i j) :
    padicValInt p (remainingFactor g)=0 := by
  classical
  have ne : p≠3 := by omega
  rw [remaining_valuation hg,exponent,if_pos unit,if_neg ne,if_pos inert,Nat.sub_self]

private noncomputable def axisMiss {T : Type} (p : ℕ) (A : Fin 3 → ℤ) (z : Fin 3 → T) : ℕ := by
  classical
  exact (if z 1=z 0 then 0 else padicValInt p (A 1-A 0)) +
    (if z 2=z 0 then 0 else padicValInt p (A 2-A 0)) +
    (if z 2=z 1 then 0 else padicValInt p (A 2-A 1))

private theorem axis_account {T : Type} (p : ℕ) (A : Fin 3 → ℤ) (z : Fin 3 → T) :
    axisCredit p A z + axisMiss p A z =
      padicValInt p (A 1-A 0) + padicValInt p (A 2-A 0) + padicValInt p (A 2-A 1) := by
  classical
  unfold axisCredit axisMiss
  split_ifs <;> omega

noncomputable def missedPairs (p : ℕ) (g : Grid ℤ) : ℕ :=
  axisMiss p (fun i => g i 0^3) (fun i j => (g i j:ZMod p)) +
    axisMiss p (fun j => g 0 j^3) (fun j i => (g i j:ZMod p))

/-- In the split unit case exactly the gap powers on conflicting pairs
remain in this quotient. -/
theorem split_unit_remaining {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime]
    (split : p%3=1) (unit : ∀ i j, ¬ (p:ℤ) ∣ g i j) :
    padicValInt p (remainingFactor g)=missedPairs p g := by
  classical
  have ne : p≠3 := by omega
  have no : p%3≠2 := by omega
  rw [remaining_valuation hg,exponent,if_pos unit,if_neg ne,if_neg no,
    ResidualGapProduct.val_gapProduct hg,ResidualGapProduct.rows_sum,ResidualGapProduct.cols_sum]
  have r := axis_account p (fun i => g i 0^3) (fun i j => (g i j:ZMod p))
  have c := axis_account p (fun j => g 0 j^3) (fun j i => (g i j:ZMod p))
  simp only [gridCredit,missedPairs,Matrix.of_apply,Matrix.transpose_apply]
  omega

theorem val_vdm_three (a : Fin 3 → ℤ) (inj : Function.Injective a)
    (units : ∀ i, ¬ (3:ℤ) ∣ a i) :
    vdm a≠0 ∧ padicValInt 3 (vdm a)=
      (padicValInt 3 (a 1^3-a 0^3)-1) + (padicValInt 3 (a 2^3-a 0^3)-1) +
        (padicValInt 3 (a 2^3-a 1^3)-1) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have n {i j : Fin 3} (ne : i≠j) : a i-a j≠0 := sub_ne_zero.mpr (inj.ne ne)
  have n10 := n (by decide : (1:Fin 3)≠0)
  have n20 := n (by decide : (2:Fin 3)≠0)
  have n21 := n (by decide : (2:Fin 3)≠1)
  refine ⟨mul_ne_zero (mul_ne_zero n10 n20) n21,?_⟩
  unfold vdm
  rw [padicValInt.mul (mul_ne_zero n10 n20) n21, padicValInt.mul n10 n20,
    ThreeGapDeterminant.edge_exponent (units 1) (units 0),
    ThreeGapDeterminant.edge_exponent (units 2) (units 0),
    ThreeGapDeterminant.edge_exponent (units 2) (units 1)]

theorem three_unit_remaining_exact {g : Grid ℤ} (hg : SortedRootGrid g)
    (unit : ∀ i j, ¬ (3:ℤ) ∣ g i j) :
    padicValInt 3 (remainingFactor g) =
      WholeSquareThreeMixed.collisions (fun i => g i 0) + WholeSquareThreeMixed.collisions (g 0) := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hunit : ∀ i j, ¬ ((3:ℕ):ℤ) ∣ g i j := unit
  rw [remaining_valuation hg,exponent,if_pos hunit,if_pos rfl]
  have r := val_vdm_three (fun i => g i 0) (hg.2.2.2.1 0).injective (fun i => unit i 0)
  have c := val_vdm_three (g 0) (hg.2.2.1 0).injective (unit 0)
  have e : padicValInt 3 (rootSpacings g)=AllGapDeterminant.threeCredit g := by
    rw [rootSpacings,padicValInt.mul r.1 c.1,r.2,c.2]
    simp only [AllGapDeterminant.threeCredit,if_pos unit,Fin.sum_univ_three,SixGaps.gap,
      SixGaps.transpose,indexPair,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons]
  have acct := WholeSquareThreeMixed.valuation_account hg unit
  rw [e]
  omega

theorem three_unit_remaining {g : Grid ℤ} (hg : SortedRootGrid g)
    (unit : ∀ i j, ¬ (3:ℤ) ∣ g i j) :
    padicValInt 3 (remainingFactor g) ≤ 6 := by
  classical
  rw [three_unit_remaining_exact hg unit]
  unfold WholeSquareThreeMixed.collisions
  split_ifs <;> decide

private theorem away_three_of_large {E : ℤ} (big : 729 < E) (hv : padicValInt 3 E ≤ 6) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ) ∣ E ∧ p≠3 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let M := (3:ℤ)^padicValInt 3 E
  let U := E/M
  have e : M*U=E := Int.mul_ediv_cancel' (by
    simpa only [Nat.cast_ofNat] using (padicValInt_dvd (p:=3) E))
  have mp : 0 < M := by positivity
  have m : M ≤ 729 := (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) hv).trans (by decide)
  have up : 1 < U := by
    by_contra! h
    have q := mul_le_mul_of_nonneg_left h mp.le
    rw [e,mul_one] at q
    exact big.not_ge (q.trans m)
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show U.toNat≠1 by omega)
  have pU : (p:ℤ) ∣ U := by
    rw [← Int.toNat_of_nonneg (by omega : 0≤U)]
    exact_mod_cast pd
  have ne : p≠3 := by
    intro eq
    subst p
    have h : (3:ℤ)^(padicValInt 3 E+1) ∣ M*U := by
      rw [pow_succ]
      exact mul_dvd_mul_left M (by simpa only [Nat.cast_ofNat] using pU)
    rw [e] at h
    have h' : ((3:ℕ):ℤ)^(padicValInt 3 E+1) ∣ E := by
      simpa only [Nat.cast_ofNat] using h
    have hn : E≠0 := by omega
    have := ((padicValInt_dvd_iff (p:=3) _ _).mp h').resolve_left hn
    omega
  have d : (p:ℤ) ∣ E := by
    rw [←e]
    exact dvd_mul_of_dvd_right pU _
  exact ⟨p,hp,d,ne⟩

/-- Every grid has a missing prime where some root is a nonunit or a
split unit branch disagrees on a colliding pair. The small unit loss at
three cannot account for the remainder. -/
theorem missed_prime_exists {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ) ∣ remainingFactor g ∧
      ((∃ i j, (p:ℤ) ∣ g i j) ∨ (p%3=1 ∧ 0 < missedPairs p g)) := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let E := remainingFactor g
  have z : 3 ≤ g 2 2 := by
    have a := hg.2.1 2 0
    have b := hg.2.2.1 2 (by decide : (0:Fin 3)<1)
    have c := hg.2.2.1 2 (by decide : (1:Fin 3)<2)
    omega
  have big : 729 < E := by
    apply lt_of_pow_lt_pow_left₀ 3 (remaining_pos hg).le
    calc
      _ < (3:ℤ)^34 := by decide
      _ ≤ (g 2 2)^34 := pow_le_pow_left₀ (by decide) z 34
      _ < _ := remaining_height hg
  have take (p : ℕ) (hp : p.Prime) (pd : (p:ℤ) ∣ E) (ne : p≠3) :
      (∃ i j, (p:ℤ) ∣ g i j) ∨ (p%3=1 ∧ 0 < missedPairs p g) := by
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases h : ∀ i j, ¬ (p:ℤ) ∣ g i j
    · right
      have vv : 1 ≤ padicValInt p E :=
        ((padicValInt_dvd_iff (p:=p) 1 E).mp (by simpa only [pow_one] using pd)).resolve_left
          (remaining_pos hg).ne'
      have bad : p%3≠2 := by
        intro e
        have w := inert_unit_remaining hg p e h
        change padicValInt p E=0 at w
        omega
      have a := CompatibleGap.pow_mod_three hp ne 1
      rw [pow_one] at a
      have e : p%3=1 := by omega
      rw [show padicValInt p E=missedPairs p g from split_unit_remaining hg p e h] at vv
      exact ⟨e,by omega⟩
    · left
      push Not at h
      exact h
  by_cases unit : ∀ i j, ¬ (3:ℤ) ∣ g i j
  · obtain ⟨p,hp,d,ne⟩ := away_three_of_large big (three_unit_remaining hg unit)
    exact ⟨p,hp,d,take p hp d ne⟩
  · by_cases d : (3:ℤ) ∣ E
    · push Not at unit
      exact ⟨3,Nat.prime_three,by simpa only [Nat.cast_ofNat] using d,.inl (by
        simpa only [Nat.cast_ofNat] using unit)⟩
    · have h : padicValInt 3 E=0 := padicValInt.eq_zero_of_not_dvd (by
        simpa only [Nat.cast_ofNat] using d)
      obtain ⟨p,hp,d,ne⟩ := away_three_of_large big (by omega)
      exact ⟨p,hp,d,take p hp d ne⟩

#print axioms captured_valuation
#print axioms remaining_valuation
#print axioms nonunit_remaining
#print axioms inert_unit_remaining
#print axioms split_unit_remaining
#print axioms val_vdm_three
#print axioms three_unit_remaining_exact
#print axioms three_unit_remaining
#print axioms missed_prime_exists

end OMA.SemiMagicCubes.WholeSquareAffineMinorMissed
