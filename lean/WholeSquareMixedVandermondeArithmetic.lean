import WholeSquareMixedVandermonde
import ResidualGapProduct

/-! Prime-power transfer to the mixed minor and its uncaptured gap product. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedVandermonde

open ResearchClaims WholeSquareMixedMinor CompatibleGap Finset

private theorem product_coordinates (g : Grid ℤ) :
    delta (fun i => (g i 0)^3) * delta (fun j => (g 0 j)^3-(g 0 0)^3) =
      SixGaps.gapProduct g := by
  simp only [SixGaps.gapProduct,SixGaps.gap,SixGaps.transpose,Fin.prod_univ_three,
    indexPair,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,delta]
  ring

private theorem minor_cast (N : ℕ) (g : Grid ℤ) :
    ((minor g : ℤ) : ZMod N) = minor (fun i j => (g i j : ZMod N)) := by
  simp only [minor,m,Int.cast_add,Int.cast_sub,Int.cast_mul]

/-- At modulus N, polynomial congruence transfers the complete factor
of the product of spacings that is divisible by N. -/
theorem credit_of_polynomial {N : ℕ} (f : Polynomial ℤ) (A B : Fin 3 → ℤ) (g : Grid ℤ)
    (divides : (N : ℤ) ∣ delta A * delta B)
    (congruent : ∀ i j, (g i j : ZMod N) = ((f.eval (A i+B j) : ℤ) : ZMod N)) :
    (N : ℤ) ∣ minor g := by
  let F : Grid ℤ := fun i j => f.eval (A i+B j)
  have dv : (N : ℤ) ∣ minor F := divides.trans (polynomial_minor_dvd f A B)
  have e : (fun i j => (g i j : ZMod N)) = fun i j => (F i j : ZMod N) := by
    funext i j
    exact congruent i j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
  rw [minor_cast,e,← minor_cast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr dv

private theorem inverse_exponent {p n : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) (hn : 0 < n) :
    ∃ E k : ℕ, 3 * E = 1 + Nat.totient (p^n)*k := by
  apply exists_inv_three
  rw [Nat.totient_prime_pow hp (by omega)]
  intro h3
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp (Nat.dvd_of_mod_eq_zero h3) with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  · have := hp.two_le
    omega

private theorem cube_power {p n E k : ℕ} (hp : p.Prime)
    (inverse : 3*E = 1 + Nat.totient (p^n)*k) (x : ℤ) (hu : ¬ (p : ℤ) ∣ x) :
    (x : ZMod (p^n)) = ((x : ZMod (p^n))^3)^E := by
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨a,b,hab⟩ := (((Prime.coprime_iff_not_dvd pp).mpr hu).pow_left (m := n)).symm
  have zero : ((p : ℤ)^n : ZMod (p^n)) = 0 := by
    exact_mod_cast ZMod.natCast_self (p^n)
  have unit : IsUnit (x : ZMod (p^n)) := by
    refine IsUnit.of_mul_eq_one (a : ZMod (p^n)) ?_
    have e := congrArg (Int.cast : ℤ → ZMod (p^n)) hab
    push_cast at e zero
    rw [zero,mul_zero,add_zero,mul_comm] at e
    exact e
  obtain ⟨u,eu⟩ := unit
  have e : (u : ZMod (p^n)) ^ Nat.totient (p^n) = 1 := by
    rw [← Units.val_pow_eq_pow_val,ZMod.pow_totient,Units.val_one]
  rw [← eu,← pow_mul,inverse,pow_add,pow_one,pow_mul,e,one_pow,mul_one]

/-- At an inert prime where all roots are units, every gap valuation is
credited, with no restriction on the residue collision pattern. -/
theorem inert_unit_credit {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    {g : Grid ℤ} (hg : SixGaps.AdditiveCubes g)
    (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j) :
    (p : ℤ) ^ padicValInt p (SixGaps.gapProduct g) ∣ minor g := by
  let n := padicValInt p (SixGaps.gapProduct g)
  change (p : ℤ)^n ∣ minor g
  by_cases hn : n=0
  · simp [hn]
  obtain ⟨E,k,hE⟩ := inverse_exponent hp hp3 (Nat.pos_of_ne_zero hn)
  let A (i : Fin 3) : ℤ := (g i 0)^3
  let B (j : Fin 3) : ℤ := (g 0 j)^3-(g 0 0)^3
  have coords (i j : Fin 3) : A i+B j=(g i j)^3 := by
    dsimp [A,B]
    linarith only [hg i j]
  have dvd : ((p^n : ℕ) : ℤ) ∣ delta A * delta B := by
    rw [product_coordinates]
    exact_mod_cast (padicValInt_dvd (p := p) (SixGaps.gapProduct g))
  have move := credit_of_polynomial (N := p^n) (Polynomial.X^E) A B g dvd (by
    intro i j
    simp only [Polynomial.eval_pow,Polynomial.eval_X,coords,Int.cast_pow]
    exact cube_power hp hE (g i j) (hu i j))
  exact_mod_cast move

def captured (g : Grid ℤ) : ℤ := Int.gcd (SixGaps.gapProduct g) (minor g)

def residual (g : Grid ℤ) : ℤ := SixGaps.gapProduct g / captured g

theorem residual_factor (g : Grid ℤ) :
    SixGaps.gapProduct g = captured g * residual g := by
  rw [residual,mul_comm (captured g)]
  exact (Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)).symm

private theorem captured_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < captured g := by
  unfold captured
  exact_mod_cast Int.gcd_pos_of_ne_zero_left (minor g) (ResidualGapProduct.gapProduct_pos hg).ne'

theorem residual_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < residual g := by
  by_contra! h
  have hneg := mul_nonpos_of_nonneg_of_nonpos (captured_pos hg).le h
  rw [← residual_factor] at hneg
  exact (ResidualGapProduct.gapProduct_pos hg).not_ge hneg

/-- The measured loss of gap product to the mixed minor is strictly bigger
than 243/5 times the sixteenth power of the nearest root. -/
theorem residual_lower {g : Grid ℤ} (hg : SortedRootGrid g) :
    243*(g 0 0)^16 < 5*residual g := by
  have d : captured g ≤ minor g :=
    Int.le_of_dvd (minor_pos_int hg) (Int.gcd_dvd_right _ _)
  have lower := (mul_le_mul_of_nonneg_left d
    (by positivity : 0 ≤ 243*(g 0 0)^16)).trans_lt (magnitude_int hg).1
  rw [residual_factor g] at lower
  by_contra! h
  have upper := mul_le_mul_of_nonneg_right h (captured_pos hg).le
  nlinarith only [lower,upper]

theorem inert_unit_not_dvd_residual {p : ℕ} (hp : p.Prime) (hp3 : p % 3=2)
    {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j) :
    ¬ (p : ℤ) ∣ residual g := by
  intro d
  let v := padicValInt p (SixGaps.gapProduct g)
  have both : (p : ℤ)^v ∣ captured g := Int.dvd_coe_gcd
    (padicValInt_dvd _) (inert_unit_credit hp hp3 hg.2.2.2.2 hu)
  have out : (p : ℤ)^(v+1) ∣ SixGaps.gapProduct g := by
    rw [pow_succ,residual_factor]
    exact mul_dvd_mul both d
  let _ : Fact p.Prime := ⟨hp⟩
  have impossible := ((padicValInt_dvd_iff (p := p) _ _).mp out).resolve_left
    (ResidualGapProduct.gapProduct_pos hg).ne'
  change v+1 ≤ v at impossible
  omega

/-- Some prime power of the gap product must escape the mixed minor. -/
theorem exists_uncovered_residual_prime {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ residual g ∧
      (p % 3 ≠ 2 ∨ ∃ i j, (p : ℤ) ∣ g i j) := by
  have a : (1 : ℤ) ≤ g 0 0 := by have := hg.2.1 0 0; omega
  have a16 : 1 ≤ (g 0 0)^16 := by
    simpa using pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 1) a 16
  have more : 1 < residual g := by have h := residual_lower hg; omega
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show (residual g).toNat ≠ 1 by omega)
  have pd' : (p : ℤ) ∣ residual g := by
    have e := Int.toNat_of_nonneg (residual_pos hg).le
    rw [← e]
    exact_mod_cast pd
  refine ⟨p,hp,pd',?_⟩
  by_contra! covered
  exact inert_unit_not_dvd_residual hp covered.1 hg covered.2 pd'

private def covered (g : Grid ℤ) (p : ℕ) : Prop :=
  p % 3 = 2 ∧ ∀ i j, ¬ (p : ℤ) ∣ g i j

private noncomputable def coveredProduct (g : Grid ℤ) : ℤ := by
  classical
  exact ∏ p ∈ (SixGaps.gapProduct g).natAbs.primeFactors.filter (covered g),
    (p : ℤ)^padicValInt p (SixGaps.gapProduct g)

/-- Full gap-product factors at the split primes, at 3 and at any inert
prime dividing a root. The actual residual may use smaller exponents. -/
noncomputable def uncoveredProduct (g : Grid ℤ) : ℤ := by
  classical
  exact ∏ p ∈ (SixGaps.gapProduct g).natAbs.primeFactors.filter (fun p => ¬ covered g p),
    (p : ℤ)^padicValInt p (SixGaps.gapProduct g)

private theorem product_partition {g : Grid ℤ} (hg : SortedRootGrid g) :
    SixGaps.gapProduct g = coveredProduct g * uncoveredProduct g := by
  classical
  let Δ := SixGaps.gapProduct g
  have pos : 0 < Δ := ResidualGapProduct.gapProduct_pos hg
  unfold coveredProduct uncoveredProduct
  rw [Finset.prod_filter_mul_prod_filter_not]
  have fac := congrArg (fun m : ℕ => (m : ℤ))
    (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr pos.ne'))
  simp only [Nat.cast_prod,Nat.cast_pow,Int.natAbs_of_nonneg pos.le] at fac
  refine fac.trans (Finset.prod_congr rfl fun p hp => ?_)
  exact congrArg ((p : ℤ)^ ·) (Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp))

private theorem covered_divides {g : Grid ℤ} (hg : SortedRootGrid g) :
    coveredProduct g ∣ captured g := by
  classical
  unfold coveredProduct
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq ne
    have p' := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have q' := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    exact ((Nat.coprime_primes p' q').mpr ne).isCoprime.pow
  · intro p hp
    have p' := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    obtain ⟨mod,units⟩ := (mem_filter.mp hp).2
    exact Int.dvd_coe_gcd (padicValInt_dvd _) (inert_unit_credit p' mod hg.2.2.2.2 units)

theorem residual_dvd_uncovered {g : Grid ℤ} (hg : SortedRootGrid g) :
    residual g ∣ uncoveredProduct g := by
  classical
  obtain ⟨k,eq⟩ := covered_divides hg
  have pos : 0 < coveredProduct g := by
    unfold coveredProduct
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos) _
  have e := residual_factor g
  rw [product_partition hg,eq] at e
  refine ⟨k,mul_left_cancel₀ pos.ne' ?_⟩
  linear_combination e

/-- The product on the remaining prime support must itself be large. -/
theorem uncovered_lower {g : Grid ℤ} (hg : SortedRootGrid g) :
    243*(g 0 0)^16 < 5*uncoveredProduct g := by
  classical
  have pos : 0 < uncoveredProduct g := by
    unfold uncoveredProduct
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos) _
  have le := Int.le_of_dvd pos (residual_dvd_uncovered hg)
  have lt := residual_lower hg
  omega

#print axioms credit_of_polynomial
#print axioms inert_unit_credit
#print axioms residual_factor
#print axioms residual_pos
#print axioms residual_lower
#print axioms inert_unit_not_dvd_residual
#print axioms exists_uncovered_residual_prime
#print axioms residual_dvd_uncovered
#print axioms uncovered_lower

end OMA.SemiMagicCubes.WholeSquareMixedVandermonde
