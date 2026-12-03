import WholeSquareSplitBranchCredit
import WholeSquareMixedResidualHeight

/-! The remaining prime support of the six-gap residual. -/
namespace OMA.SemiMagicCubes.WholeSquareSplitBranchCredit

open Finset ResearchClaims WholeSquareMixedVandermonde WholeSquareMixedMinor

def Covered (g : Grid ℤ) (p : ℕ) : Prop :=
  (∀ i j, ¬ (p:ℤ) ∣ g i j) ∧
  (p%3=2 ∨ p%3=1 ∧ RowCompatible p g ∧ RowCompatible p (SixGaps.transpose g))

/-- The gap product with fully credited inert and split prime powers removed. -/
noncomputable def branchUncoveredProduct (g : Grid ℤ) : ℤ := by
  classical
  exact ∏ p ∈ (SixGaps.gapProduct g).natAbs.primeFactors.filter (fun p => ¬ Covered g p),
    (p:ℤ)^padicValInt p (SixGaps.gapProduct g)

private theorem full {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime)
    (h : Covered g p) : (p:ℤ)^padicValInt p (SixGaps.gapProduct g) ∣ captured g := by
  apply Int.dvd_coe_gcd (padicValInt_dvd _)
  obtain ⟨unit,hi | ⟨hs,row,col⟩⟩ := h
  · exact inert_unit_credit hp hi hg.2.2.2.2 unit
  · exact (axial_credit hp (by omega) hg.2.2.2.2 unit row col).1

theorem excluded {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime)
    (h : Covered g p) : ¬ (p:ℤ) ∣ residual g := by
  intro hd
  let _ : Fact p.Prime := ⟨hp⟩
  let v := padicValInt p (SixGaps.gapProduct g)
  have impossible : (p:ℤ)^(v+1) ∣ SixGaps.gapProduct g := by
    rw [pow_succ,residual_factor]
    exact mul_dvd_mul (full hg hp h) hd
  have bad := ((padicValInt_dvd_iff (p:=p) _ _).mp impossible).resolve_left
    (ResidualGapProduct.gapProduct_pos hg).ne'
  exact (Nat.not_succ_le_self v) bad

/-- Every actual residual prime is ramified, hits a root, or has a split
branch mismatch witnessed by two cells on a common row or column. -/
theorem residual_prime {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime)
    (pd : (p:ℤ) ∣ residual g) :
    p=3 ∨ (∃ i j, (p:ℤ) ∣ g i j) ∨
      p%3=1 ∧ (RowConflict p g ∨ RowConflict p (SixGaps.transpose g)) := by
  classical
  by_contra! h
  have units : ∀ i j, ¬ (p:ℤ) ∣ g i j := h.2.1
  apply excluded hg hp _ pd
  refine ⟨units,?_⟩
  by_cases h2 : p%3=2
  · exact .inl h2
  · have h0 := CompatibleGap.pow_mod_three hp h.1 1
    rw [pow_one] at h0
    have h1 : p%3=1 := by omega
    obtain ⟨hr,hc⟩ := h.2.2 h1
    exact .inr ⟨h1, by simpa [RowConflict,RowCompatible] using hr,
      by simpa [RowConflict,RowCompatible] using hc⟩

/-- The measured residual divides the product on the refined support. -/
theorem residual_dvd_branchUncovered {g : Grid ℤ} (hg : SortedRootGrid g) :
    residual g ∣ branchUncoveredProduct g := by
  classical
  let Δ := SixGaps.gapProduct g
  let S := Δ.natAbs.primeFactors
  let c := ∏ p ∈ S.filter (Covered g), (p:ℤ)^padicValInt p Δ
  have cpos : 0 < c := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos) _
  have dc : c ∣ captured g := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hne
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
        (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mpr hne).isCoprime.pow
    · intro p hp
      exact full hg (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have part : Δ = c * branchUncoveredProduct g := by
    dsimp only [c,branchUncoveredProduct,S,Δ]
    rw [Finset.prod_filter_mul_prod_filter_not]
    have pos := ResidualGapProduct.gapProduct_pos hg
    have e := congrArg (fun m : ℕ => (m:ℤ))
      (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr pos.ne'))
    simp only [Nat.cast_prod,Nat.cast_pow,Int.natAbs_of_nonneg pos.le] at e
    exact e.trans (Finset.prod_congr rfl fun p hp =>
      congrArg ((p:ℤ)^ ·) (Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)))
  obtain ⟨k,hk⟩ := dc
  have fac : Δ = captured g * residual g := residual_factor g
  rw [part,hk] at fac
  exact ⟨k,mul_left_cancel₀ cpos.ne' (by linear_combination fac)⟩

theorem branchUncovered_dvd_old (g : Grid ℤ) : branchUncoveredProduct g ∣ uncoveredProduct g := by
  classical
  unfold branchUncoveredProduct uncoveredProduct
  apply Finset.prod_dvd_prod_of_subset
  intro p h
  obtain ⟨hp,hn⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hp,fun ⟨hi,hu⟩ => hn ⟨hu,.inl hi⟩⟩

/-- A uniform fifth-power cap on the refined product still gives an explicit height bound. -/
theorem height_of_branch_cap {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (cap : branchUncoveredProduct g ≤ C*(WholeSquareMixedResidualHeight.minGap g)^5) :
    2^22*972*(g 2 2-1)^4 < C^9 := by
  classical
  have pos : 0 < branchUncoveredProduct g := by
    unfold branchUncoveredProduct
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos) _
  exact WholeSquareMixedResidualHeight.height_of_residual_cap hg
    ((Int.le_of_dvd pos (residual_dvd_branchUncovered hg)).trans cap)


/-- If only vertical branch conflicts are possible, the valuation of the actual
residual is bounded by the vertical Vandermonde valuation. -/
theorem one_axis_loss {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hu : ∀ i j, ¬ (p:ℤ) ∣ g i j) (rows : RowCompatible p g) :
    padicValInt p (residual g) ≤ padicValInt p (∏ s, SixGaps.gap g s) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let H := ∏ s, SixGaps.gap (SixGaps.transpose g) s
  let V := ∏ s, SixGaps.gap g s
  have hpH : 0 < H := Finset.prod_pos fun s _ => (ResidualGapProduct.gap_pos hg s).2
  have hpV : 0 < V := Finset.prod_pos fun s _ => (ResidualGapProduct.gap_pos hg s).1
  have eq : CompatibleGap.vdm (fun j => g 0 j ^ 3) = H := by
    simp [H,CompatibleGap.vdm,SixGaps.gap,SixGaps.transpose,Fin.prod_univ_three,indexPair]
  have credit := (one_axis_credit hp hp3 hg.2.2.2.2 hu rows).1
  rw [eq] at credit
  have hdiv : (p:ℤ)^padicValInt p H ∣ captured g :=
    Int.dvd_coe_gcd (dvd_mul_of_dvd_right (padicValInt_dvd H) V) credit
  have d0 : captured g ≠ 0 := by
    intro z
    have e := residual_factor g
    rw [z,zero_mul] at e
    exact (ResidualGapProduct.gapProduct_pos hg).ne' e
  have le := ((padicValInt_dvd_iff (p:=p) _ _).mp hdiv).resolve_left d0
  have fac : V*H = captured g*residual g := residual_factor g
  have sum := congrArg (padicValInt p) fac
  rw [padicValInt.mul hpV.ne' hpH.ne',padicValInt.mul d0 (residual_pos hg).ne'] at sum
  change padicValInt p (residual g) ≤ padicValInt p V
  omega

#print axioms one_axis_loss

#print axioms residual_prime
#print axioms residual_dvd_branchUncovered
#print axioms branchUncovered_dvd_old
#print axioms height_of_branch_cap

end OMA.SemiMagicCubes.WholeSquareSplitBranchCredit
