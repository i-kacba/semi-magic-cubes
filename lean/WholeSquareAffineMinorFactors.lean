import WholeSquareAffineMinorBlocks

/-! Aggregate the exact local exponents into a divisor of the six gaps
and the mixed minor, keeping its overlap with common ordinary steps. -/
namespace OMA.SemiMagicCubes.WholeSquareAffineMinorFactors

open ResearchClaims WholeSquareMixedMinor WholeSquareMixedVandermonde WholeSquarePrimitiveFiniteness
open WholeSquareAffineMinorExact (rootSpacings root_spacings_dvd_gap_product common_dvd_root_spacings)
open WholeSquareAffineMinorBlocks Finset

noncomputable def exponent (p : ℕ) (g : Grid ℤ) : ℕ := by
  classical
  exact if ∀ i j, ¬ (p:ℤ) ∣ g i j then
    if p=3 then padicValInt p (rootSpacings g) else
    if p%3=2 then padicValInt p (SixGaps.gapProduct g) else gridCredit p g
    else 0

theorem local_dvd {p : ℕ} (hp : p.Prime) {g : Grid ℤ} (hg : SortedRootGrid g) :
    (p:ℤ)^exponent p g ∣ captured g := by
  classical
  unfold exponent
  split_ifs with units three inert
  · subst p
    have d : (3:ℤ)^padicValInt 3 (rootSpacings g) ∣ rootSpacings g := by
      simpa only [Nat.cast_ofNat] using (padicValInt_dvd (p := 3) (rootSpacings g))
    have h : (3:ℤ)^padicValInt 3 (rootSpacings g) ∣ captured g :=
      Int.dvd_coe_gcd (d.trans (root_spacings_dvd_gap_product g))
        (WholeSquareAffineMinorExact.three_root_spacings hg units d)
    simpa only [Nat.cast_ofNat] using h
  · exact Int.dvd_coe_gcd (padicValInt_dvd _) (inert_unit_credit hp inert hg.2.2.2.2 units)
  · have large : 3<p := by have := hp.two_le; omega
    exact Int.dvd_coe_gcd (credit_dvd_gap_product p g)
      (block_credit hp large hg.2.2.2.2 units)
  · simp

/-- The retained part of the six-gap product using individual aligned pairs. -/
noncomputable def capturedFactor (g : Grid ℤ) : ℤ :=
  ∏ p ∈ (SixGaps.gapProduct g).natAbs.primeFactors, (p:ℤ)^exponent p g

theorem factor_dvd_captured {g : Grid ℤ} (hg : SortedRootGrid g) :
    capturedFactor g ∣ captured g := by
  classical
  unfold capturedFactor
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq neq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr neq).isCoprime.pow
  · intro p hp
    exact local_dvd (Nat.prime_of_mem_primeFactors hp) hg

private theorem rootSpacings_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < rootSpacings g := by
  have pos (f : Fin 3 → ℤ) (hf : StrictMono f) : 0 < CompatibleGap.vdm f := by
    unfold CompatibleGap.vdm
    exact mul_pos (mul_pos (sub_pos.mpr (hf (by decide : (0:Fin 3)<1)))
      (sub_pos.mpr (hf (by decide : (0:Fin 3)<2)))) (sub_pos.mpr (hf (by decide : (1:Fin 3)<2)))
  exact mul_pos (pos _ (hg.2.2.2.1 0)) (pos _ (hg.2.2.1 0))

/-- The local credit includes the entire common-step power and can
also use valuations at primes outside the common step. -/
theorem common_dvd_factor {g : Grid ℤ} (hg : g ∈ candidates) {D r : ℤ}
    (common : ∀ i j, D ∣ g i j-r) : D^6 ∣ capturedFactor g := by
  classical
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p n hp h
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hn : n=0
  · simp [hn]
  have hD : (p:ℤ)^n ∣ D^6 := Int.natAbs_dvd_natAbs.mp (by simpa using h)
  have pD : (p:ℤ) ∣ D := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
    ((dvd_pow_self _ hn).trans hD)
  have same (i j : Fin 3) : (p:ℤ) ∣ g i j-r := pD.trans (common i j)
  have units (i j : Fin 3) : ¬ (p:ℤ) ∣ g i j := by
    intro pp
    have pr : (p:ℤ) ∣ r := by simpa only [sub_sub_cancel] using dvd_sub pp (same i j)
    exact hg.2 p hp fun k l => by simpa only [sub_add_cancel] using dvd_add (same k l) pr
  have pH := hD.trans (common_dvd_root_spacings common)
  have pΔ := pH.trans (root_spacings_dvd_gap_product g)
  have Δpos := ResidualGapProduct.gapProduct_pos hg.1
  have pΔ' := (dvd_pow_self (p:ℤ) hn).trans pΔ
  have mem : p ∈ (SixGaps.gapProduct g).natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, Int.ofNat_dvd_left.mp pΔ',Int.natAbs_ne_zero.mpr Δpos.ne'⟩
  have depth : n ≤ exponent p g := by
    unfold exponent
    simp only [if_pos units]
    split_ifs with hp3 inert
    · exact ((padicValInt_dvd_iff _ _).mp pH).resolve_left (rootSpacings_pos hg.1).ne'
    · exact ((padicValInt_dvd_iff _ _).mp pΔ).resolve_left Δpos.ne'
    · have eq (i j k l : Fin 3) : (g i j:ZMod p)=(g k l:ZMod p) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr
          (by simpa only [sub_sub_sub_cancel_right] using dvd_sub (same k l) (same i j))
      have er (i k : Fin 3) : (fun j => (g i j:ZMod p))=(fun j => (g k j:ZMod p)) :=
        funext fun j => eq i j k j
      have ec (j l : Fin 3) : (fun i => (g i j:ZMod p))=(fun i => (g i l:ZMod p)) :=
        funext fun i => eq i j i l
      have all : gridCredit p g = padicValInt p (SixGaps.gapProduct g) := by
        rw [ResidualGapProduct.val_gapProduct hg.1, ResidualGapProduct.rows_sum, ResidualGapProduct.cols_sum]
        simp only [gridCredit,axisCredit,if_pos (er 1 0),if_pos (er 2 0),if_pos (er 2 1),
          if_pos (ec 1 0),if_pos (ec 2 0),if_pos (ec 2 1),Matrix.of_apply,Matrix.transpose_apply]
      rw [all]
      exact ((padicValInt_dvd_iff _ _).mp pΔ).resolve_left Δpos.ne'
  have d : (p:ℤ)^n ∣ capturedFactor g :=
    (pow_dvd_pow _ depth).trans (Finset.dvd_prod_of_mem _ mem)
  simpa using Int.natAbs_dvd_natAbs.mpr d

#print axioms local_dvd
#print axioms factor_dvd_captured
#print axioms common_dvd_factor

end OMA.SemiMagicCubes.WholeSquareAffineMinorFactors
