import WholeSquareSaturatedLatticeBasis

/-! The fixed divisor of the determinant after saturation of the nine forms. -/

namespace OMA.SemiMagicCubes.WholeSquareSaturatedLattice

open WholeSquareMixedLattice WholeSquareMixedDivisors
open scoped BigOperators

noncomputable def gcdOf (s : Set ℤ) : ℤ := |Submodule.IsPrincipal.generator (Ideal.span s)|

theorem gcdOf_dvd_iff (s : Set ℤ) (a : ℤ) : a ∣ gcdOf s ↔ ∀ x ∈ s, a ∣ x := by
  rw [gcdOf, dvd_abs]
  exact Submodule.IsPrincipal.dvd_generator_span_iff

noncomputable def fixed (n : Table) (f : Vec → ℤ) : ℤ :=
  gcdOf (f '' {v | Admissible n v})

theorem fixed_dvd_iff (n : Table) (f : Vec → ℤ) (a : ℤ) :
    a ∣ fixed n f ↔ ∀ v, Admissible n v → a ∣ f v := by
  rw [fixed, gcdOf_dvd_iff]
  constructor
  · exact fun h v hv => h _ ⟨v,hv,rfl⟩
  · rintro h _ ⟨v,hv,rfl⟩
    exact h v hv

noncomputable def saturated (n : Table) : Table := fun i j => fixed n (form (i,j))

theorem admissible_saturated_iff (n : Table) (v : Vec) :
    Admissible (saturated n) v ↔ Admissible n v := by
  constructor
  · intro h i j
    apply ((fixed_dvd_iff n (form (i,j)) (n i j)).mpr ?_).trans (h i j)
    intro w hw
    simpa [form_eq] using hw i j
  · intro h i j
    simpa [saturated, form_eq] using
      (fixed_dvd_iff n (form (i,j)) (fixed n (form (i,j)))).mp dvd_rfl v h

private def Locally (p : ℕ) (e : Idx → ℕ) (v : Vec) : Prop :=
  ∀ a, (p : ℤ)^e a ∣ form a v

private theorem form_add (a : Idx) (v w : Vec) : form a (v+w) = form a v + form a w := by
  simp [form, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem form_smul (a : Idx) (c : ℤ) (v : Vec) : form a (c • v) = c * form a v := by
  simp [form, Pi.smul_apply, Finset.mul_sum, mul_left_comm]

private theorem q_smul (c : ℤ) (v : Vec) : Q (c • v) = c^2 * Q v := by
  simp [Q, Pi.smul_apply]
  ring

private theorem polar_smul (c d : ℤ) (v w : Vec) :
    polar (c • v) (d • w) = c*d*polar v w := by
  simp [polar, Q, Pi.smul_apply, Pi.add_apply]
  ring

private theorem local_iff {p : ℕ} {e : Idx → ℕ} {B : Rows} (hB : Good B)
    (weight : ∀ a i, coordinate B a i ≠ 0 → e a ≤ e (B i)) (v : Vec) :
    Locally p e v ↔ ∀ i, (p : ℤ)^e (B i) ∣ form (B i) v := by
  refine ⟨fun h i => h (B i), fun h a => ?_⟩
  rw [form_combo hB a v]
  apply Finset.dvd_sum
  intro i _
  by_cases hz : coordinate B a i = 0
  · simp [hz]
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (weight a i hz)).trans (h i)) _

private def exponent (p : ℕ) (n : Table) (a : Idx) : ℕ := (n a.1 a.2).natAbs.factorization p

private def complement (p : ℕ) (n : Table) (a : Idx) : ℕ := ordCompl[p] (n a.1 a.2).natAbs

private theorem split_modulus {n : Table} (hn : ∀ i j, 0 < n i j) (p : ℕ) (a : Idx) :
    n a.1 a.2 = (p : ℤ)^exponent p n a * (complement p n a : ℤ) := by
  calc
    n a.1 a.2 = ((n a.1 a.2).natAbs : ℤ) := (Int.natAbs_of_nonneg (hn _ _).le).symm
    _ = ((p ^ exponent p n a * complement p n a : ℕ) : ℤ) :=
      congrArg (fun z : ℕ => (z : ℤ)) (Nat.ordProj_mul_ordCompl_eq_self (n a.1 a.2).natAbs p).symm
    _ = _ := by norm_cast

private theorem local_of_global {n : Table} (hn : ∀ i j, 0 < n i j) (p : ℕ) {v : Vec}
    (hv : Admissible n v) : Locally p (exponent p n) v := by
  intro a
  have h := hv a.1 a.2
  rw [← form_eq a v, split_modulus hn p a] at h
  exact (dvd_mul_right _ _).trans h

/-- Multiplication by the product of the prime-to-p modulus parts supplies global points. -/
private theorem local_Q {n : Table} (hn : ∀ i j, 0 < n i j) {p k : ℕ} (hp : p.Prime)
    (hQ : ∀ v, Admissible n v → (p : ℤ)^k ∣ Q v) (v : Vec)
    (hv : Locally p (exponent p n) v) : (p : ℤ)^k ∣ Q v := by
  let T : ℕ := ∏ a : Idx, complement p n a
  have hg : Admissible n ((T : ℤ) • v) := by
    intro i j
    let a : Idx := (i,j)
    change n a.1 a.2 ∣ rectangles ((T : ℤ) • v) a.1 a.2
    rw [← form_eq, form_smul, split_modulus hn p a, mul_comm ((T : ℤ))]
    apply mul_dvd_mul (hv a)
    exact_mod_cast Finset.dvd_prod_of_mem (complement p n) (Finset.mem_univ a)
  have copNat : Nat.Coprime p T := Nat.coprime_prod_right_iff.mpr fun a _ =>
    Nat.coprime_ordCompl hp (by simpa using (hn a.1 a.2).ne')
  have cop : IsCoprime (p : ℤ) (T : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact copNat
  apply (cop.pow_left.pow_right : IsCoprime ((p : ℤ)^k) ((T : ℤ)^2)).dvd_of_dvd_mul_left
  rw [← q_smul]
  exact hQ _ hg

private theorem charge_weight (batch : Batches) {p k : ℕ} (hp : p.Prime) {e : Idx → ℕ} {B : Rows}
    (hB : Good B) (weight : ∀ a i, coordinate B a i ≠ 0 → e a ≤ e (B i))
    (hQ : ∀ v, Locally p e v → (p : ℤ)^k ∣ Q v) {i j : Fin 4} (hij : i ≤ j)
    (hc : charge B i j ≠ 0) : k ≤ e (B i) + e (B j) := by
  let v (i : Fin 4) : Vec := ((p : ℤ)^e (B i)) • dual B i
  have vmem (i : Fin 4) : Locally p e (v i) := by
    apply (local_iff hB weight _).mpr
    intro j
    change (p : ℤ)^e (B j) ∣ form (B j) (((p : ℤ)^e (B i)) • dual B i)
    rw [form_smul, form_dual hB]
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  have vsum : Locally p e (v i + v j) := fun a => by
    rw [form_add]
    exact dvd_add (vmem i a) (vmem j a)
  have dv : (p : ℤ)^k ∣ (p : ℤ)^(e (B i) + e (B j)) * charge B i j := by
    by_cases h : i = j
    · subst j
      have hv := hQ (v i) (vmem i)
      change (p : ℤ)^k ∣ Q (((p : ℤ)^e (B i)) • dual B i) at hv
      rw [q_smul] at hv
      simpa only [charge, if_pos rfl, if_true, pow_add, pow_two] using hv
    · have hpol : (p : ℤ)^k ∣ polar (v i) (v j) :=
        dvd_sub (dvd_sub (hQ _ vsum) (hQ _ (vmem i))) (hQ _ (vmem j))
      change (p : ℤ)^k ∣ polar (((p : ℤ)^e (B i)) • dual B i)
        (((p : ℤ)^e (B j)) • dual B j) at hpol
      rw [polar_smul] at hpol
      simpa only [charge, if_neg h, pow_add] using hpol
  have pp : (p : ℤ)^k ∣ (p : ℤ)^(e (B i) + e (B j)) := by
    rcases (good_charges batch hB).1 i j hij with h | h | h
    · exact (hc h).elim
    · simpa [h] using dv
    · simpa [h] using dv
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (by exact_mod_cast pp)

private theorem exponent_dvd_saturated {n : Table} {p : ℕ} (hn : ∀ i j, 0 < n i j)
    {B : Rows} (good : Good B)
    (sorted : ∀ i j : Fin 4, i ≤ j → exponent p n (B j) ≤ exponent p n (B i))
    (a : Idx) : (p : ℤ)^exponent p n (B (tailIndex B a)) ∣ saturated n a.1 a.2 := by
  apply (fixed_dvd_iff _ _ _).mpr
  intro v hv
  rw [form_combo good a v]
  apply Finset.dvd_sum
  intro i _
  by_cases h : coordinate B a i = 0
  · simp [h]
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (sorted i _ (le_tailIndex h))).trans
      (local_of_global hn p hv (B i))) _

private theorem pair_index (i j : Fin 3) (h : i < j) : ∃ t, indexPair t = (i,j) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩

private theorem prime_power_dvd_combined (batch : Batches) {n : Table} (hn : ∀ i j, 0 < n i j)
    {p k : ℕ} (hp : p.Prime) (hQ : ∀ v, Admissible n v → (p : ℤ)^k ∣ Q v) :
    (p : ℤ)^k ∣ combined (saturated n) := by
  let e := exponent p n
  obtain ⟨B, good, sorted, exchange⟩ := weighted_basis batch e
  have hb (a b : Idx) (hd : Dominated B a b) :
      (p : ℤ)^k ∣ saturated n a.1 a.2 * saturated n b.1 b.2 := by
    obtain ⟨i,j,hij,nz,ha,hb⟩ := hd
    have le := charge_weight batch hp good exchange (local_Q hn hp hQ) hij nz
    have hsum : k ≤ e (B (tailIndex B a)) + e (B (tailIndex B b)) := by
      rcases le_total (tailIndex B a) (tailIndex B b) with h | h
      · have h1 := sorted _ _ (by simpa [min_eq_left h] using ha)
        have h2 := sorted _ _ (by simpa [max_eq_right h] using hb)
        omega
      · have h1 := sorted _ _ (by simpa [min_eq_right h] using ha)
        have h2 := sorted _ _ (by simpa [max_eq_left h] using hb)
        omega
    refine (pow_dvd_pow _ hsum).trans ?_
    rw [pow_add]
    exact mul_dvd_mul (exponent_dvd_saturated hn good sorted a)
      (exponent_dvd_saturated hn good sorted b)
  obtain ⟨i,i',j,l,hik,hjl,hpos,hneg⟩ := (good_charges batch good).2
  obtain ⟨r, hr⟩ := pair_index i i' hik
  obtain ⟨s, hs⟩ := pair_index j l hjl
  have hminor : (p : ℤ)^k ∣ minorDivisor (saturated n) r s := by
    simp only [minorDivisor, hr, hs]
    exact Int.dvd_coe_gcd (hb (i,j) (i',l) hpos) (hb (i,l) (i',j) hneg)
  exact hminor.trans ((Finset.dvd_lcm (Finset.mem_univ s)).trans (Finset.dvd_lcm (Finset.mem_univ r)))

private theorem original_divisor_dvd_fixed (n : Table) : combined (saturated n) ∣ fixed n Q := by
  apply (fixed_dvd_iff n Q _).mpr
  intro v hv
  have h := (admissible_saturated_iff n v).mpr hv
  apply Finset.lcm_dvd; intro i _
  apply Finset.lcm_dvd; intro j _
  have dv : minorDivisor (saturated n) i j ∣ subdet (rectangles v) i j := by
    unfold minorDivisor subdet
    exact dvd_sub ((Int.gcd_dvd_left _ _).trans (mul_dvd_mul (h _ _) (h _ _)))
      ((Int.gcd_dvd_right _ _).trans (mul_dvd_mul (h _ _) (h _ _)))
  rcases subdet_eq v i j with eq | eq
  · rwa [eq] at dv
  · simpa [eq] using dv

/-- Saturating all nine forms makes the original minor LCM exact for all positive moduli. -/
theorem saturated_exact_of_batches (batch : Batches) (n : Table) (hn : ∀ i j, 0 < n i j) : fixed n Q = combined (saturated n) := by
  have hd : fixed n Q ∣ combined (saturated n) := by
    rw [← Int.natAbs_dvd_natAbs, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp h
    have d : (p : ℤ)^k ∣ fixed n Q := by
      exact Int.natCast_dvd.mpr (by simpa using h)
    have dv := prime_power_dvd_combined batch hn hp ((fixed_dvd_iff n Q _).mp d)
    exact (Int.natCast_dvd.mp (by exact_mod_cast dv : ((p^k : ℕ) : ℤ) ∣ combined (saturated n)))
  have hl : 0 ≤ combined (saturated n) := by
    unfold combined
    rw [← Finset.normalize_lcm, ← Int.abs_eq_normalize]
    exact abs_nonneg _
  have hr : 0 ≤ fixed n Q := abs_nonneg _
  have eq := Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hd)
    (Int.natAbs_dvd_natAbs.mpr (original_divisor_dvd_fixed n))
  simpa only [Int.natAbs_of_nonneg hr, Int.natAbs_of_nonneg hl] using
    congrArg (fun z : ℕ => (z : ℤ)) eq

#print axioms fixed_dvd_iff
#print axioms admissible_saturated_iff
#print axioms saturated_exact_of_batches

end OMA.SemiMagicCubes.WholeSquareSaturatedLattice
