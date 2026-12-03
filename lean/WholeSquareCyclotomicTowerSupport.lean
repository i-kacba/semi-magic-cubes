import WholeSquareCyclotomicCube
import Mathlib.Data.Nat.Factorization.Basic

/-! Fresh nonzero cubic digits at every layer on a fixed grid. -/
namespace OMA.SemiMagicCubes.WholeSquareCyclotomicTowerSupport

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareAnyRectangleProduct (Chart omitted value)
open WholeSquareCornerComplementProduct (level)
open WholeSquareCyclotomicRectangleProduct (phi form homogeneous positive integerValue integer_support)
open WholeSquareCyclotomicCube (grid_non_cube)

/-- Every nonzero cubic digit of the reduced integer form is supported on `S`. -/
def supported (S : Finset ℕ) (k : ℕ) (q : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ S → 3 ∣ (integerValue k q).natAbs.factorization p

theorem integer_positive (k : ℕ) (q : ℚ) : 0 < integerValue k q := by
  have dn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have e := homogeneous k (q.num : ℚ) (q.den : ℚ) dn
  rw [Rat.num_div_den] at e
  have hp : 0 < phi k q * (((q.den : ℚ)^(3^k))^4)^3 :=
    mul_pos (positive ((q^(3^k))^2))
      (pow_pos (pow_pos (pow_pos (by exact_mod_cast q.den_pos) _) _) _)
  have h : (0 : ℚ) < (integerValue k q : ℚ) := by
    rw [← e] at hp
    simpa [integerValue, form] using hp
  exact_mod_cast h

/-- The cyclotomic factor is the exact step between consecutive diagonal sums. -/
theorem tower_step {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    ((a^(3^k))^6+(b^(3^k))^6)*form k a b =
      (a^(3^(k+1)))^6+(b^(3^(k+1)))^6 := by
  simp only [pow_succ (a := (3 : ℕ)) (n := k), pow_mul, form]
  ring

theorem later_form_ne_zero {K : Type*} [Field K] {a b : K} (bn : b ≠ 0)
    (three : (3 : K) ≠ 0) {k j : ℕ} (h : k < j) (hz : form k a b = 0) :
    form j a b ≠ 0 := by
  let x (i : ℕ) := (a^(3^i))^6
  let y (i : ℕ) := (b^(3^i))^6
  have step (i : ℕ) : x (i+1)+y (i+1) = (x i+y i)*form i a b :=
    (tower_step i a b).symm
  have later (i : ℕ) : x (k+1+i)+y (k+1+i) = 0 := by
    induction i with
    | zero => rw [Nat.add_zero, step, hz, mul_zero]
    | succ i ih => rw [show k+1+(i+1) = (k+1+i)+1 from rfl, step, ih, zero_mul]
  have ev := later (j-(k+1))
  rw [show k+1+(j-(k+1)) = j by omega] at ev
  have he : x j = -y j := eq_neg_of_add_eq_zero_left ev
  have norm : form j a b = (x j)^2-x j*y j+(y j)^2 := by
    simp only [form, x, y, ← pow_mul, Nat.mul_assoc]
  have eq : form j a b = 3*(y j)^2 := by rw [norm, he]; ring
  rw [eq]
  exact mul_ne_zero three (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ bn)))

private theorem nat_cube {a : ℕ} (ha : a ≠ 0) (h : ∀ p, 3 ∣ a.factorization p) :
    ∃ c : ℕ, a = c^3 := by
  let f := a.factorization.mapRange (· / 3) (Nat.zero_div 3)
  refine ⟨f.prod (· ^ ·), ?_⟩
  have hf : ∀ p ∈ f.support, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  apply Nat.eq_of_factorization_eq ha (by simp [f])
  intro p
  rw [Nat.factorization_pow, Nat.prod_pow_factorization_eq_self hf]
  simp [f, Nat.mul_div_cancel' (h p)]

/-- A noncube reduced form has a nonzero cubic digit at a primitive prime. -/
theorem digit_of_not_cube {k : ℕ} {q : ℚ}
    (hn : ¬∃ w : ℤ, integerValue k q = w^3) :
    ∃ p : ℕ, p.Prime ∧ (4*3^(k+2) ∣ p-1) ∧
      ¬ 3 ∣ (integerValue k q).natAbs.factorization p := by
  classical
  by_contra! h
  have ha := integer_positive k q
  have digits (p : ℕ) : 3 ∣ (integerValue k q).natAbs.factorization p := by
    by_cases pp : p.Prime
    · by_cases pd : p ∣ (integerValue k q).natAbs
      · let : Fact p.Prime := ⟨pp⟩
        exact h p pp (integer_support k q (Int.natCast_dvd.mpr pd))
      · rw [Nat.factorization_eq_zero_of_not_dvd pd]
        exact dvd_zero _
    · rw [Nat.factorization_eq_zero_of_not_prime _ pp]
      exact dvd_zero _
  obtain ⟨c, hc⟩ := nat_cube (Int.natAbs_ne_zero.mpr ha.ne') digits
  have cast : ((integerValue k q).natAbs : ℤ) = (c : ℤ)^3 := by exact_mod_cast hc
  exact hn ⟨c, (Int.natAbs_of_nonneg ha.le).symm.trans cast⟩

/-- The splitting index supplies a uniform lower bound on each witnessing prime. -/
theorem grid_fresh_digit {g : Grid ℤ} (hg : g ∈ candidates) (o p : Chart) (k : ℕ) :
    ∃ r : ℕ, r.Prime ∧ (4*3^(k+2) ∣ r-1) ∧
      ¬ 3 ∣ (integerValue k (level (value g o) (value g p))).natAbs.factorization r :=
  digit_of_not_cube (grid_non_cube k hg o p)

/-- At a supported layer the finite exceptional prime set contains a prime
strictly larger than the splitting index. -/
theorem support_cutoff {g : Grid ℤ} (hg : g ∈ candidates) (o p : Chart)
    {k : ℕ} {S : Finset ℕ} (h : supported S k (level (value g o) (value g p))) :
    4*3^(k+2) < S.sup id := by
  obtain ⟨r, rp, hd, hn⟩ := grid_fresh_digit hg o p k
  have hr : r ∈ S := by
    by_contra hs
    exact hn (h r rp hs)
  have r2 := rp.two_le
  have hle := Nat.le_of_dvd (show 0 < r-1 by omega) hd
  exact (show 4*3^(k+2) < r by omega).trans_le (Finset.le_sup (f := id) hr)

/-- Each layer may use its own pair and the prime set may depend on the grid. -/
theorem finite_grid_layers {g : Grid ℤ} (hg : g ∈ candidates) (S : Finset ℕ) :
    {k : ℕ | ∃ o p : Chart, omitted o ≠ omitted p ∧
      supported S k (level (value g o) (value g p))}.Finite := by
  apply (Set.finite_Iio (S.sup id)).subset
  rintro k ⟨o, p, _, hs⟩
  have cutoff := support_cutoff hg o p hs
  have big : k+2 < 3^(k+2) := Nat.lt_pow_self (by decide)
  exact show k < S.sup id by omega

/-- A fixed nonzero integer invariant of the grid can supply the prime set
regardless of its size. Unboundedly many supported layers contradict finiteness. -/
theorem no_unbounded_invariant_support {g : Grid ℤ} (hg : g ∈ candidates) {I : ℤ} (hI : I ≠ 0)
    (h : ∀ B : ℕ, ∃ k ≥ B, ∃ o p : Chart, omitted o ≠ omitted p ∧
      ∀ r : ℕ, r.Prime → ¬ (r : ℤ) ∣ I →
        3 ∣ (integerValue k (level (value g o) (value g p))).natAbs.factorization r) : False := by
  let S := I.natAbs.primeFactors
  have fin := finite_grid_layers hg S
  let B := fin.toFinset.sup id
  obtain ⟨k, hk, o, p, hn, hs⟩ := h (B+1)
  have hm : k ∈ fin.toFinset := by
    apply fin.mem_toFinset.mpr
    refine ⟨o, p, hn, fun r rp hr => hs r rp ?_⟩
    intro hd
    apply hr
    exact (Nat.mem_primeFactors_of_ne_zero (Int.natAbs_ne_zero.mpr hI)).mpr
      ⟨rp, Int.natCast_dvd.mp hd⟩
  have hle : k ≤ B := Finset.le_sup (f := id) hm
  omega

end OMA.SemiMagicCubes.WholeSquareCyclotomicTowerSupport

#print axioms OMA.SemiMagicCubes.WholeSquareCyclotomicTowerSupport.integer_positive
#print axioms OMA.SemiMagicCubes.WholeSquareCyclotomicTowerSupport.tower_step
#print axioms OMA.SemiMagicCubes.WholeSquareCyclotomicTowerSupport.later_form_ne_zero
#print axioms OMA.SemiMagicCubes.WholeSquareCyclotomicTowerSupport.digit_of_not_cube
#print axioms OMA.SemiMagicCubes.WholeSquareCyclotomicTowerSupport.grid_fresh_digit
#print axioms OMA.SemiMagicCubes.WholeSquareCyclotomicTowerSupport.support_cutoff
#print axioms OMA.SemiMagicCubes.WholeSquareCyclotomicTowerSupport.finite_grid_layers
#print axioms OMA.SemiMagicCubes.WholeSquareCyclotomicTowerSupport.no_unbounded_invariant_support
