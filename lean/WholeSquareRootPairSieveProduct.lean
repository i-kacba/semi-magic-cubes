import DeterminantCredit

/-! The exact finite pair-collision budget behind an ordinary larger sieve. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPairSieve

open scoped BigOperators

def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun a => a.1<a.2)

theorem pairs_card_nine : (pairs 9).card = 36 := by decide +kernel

def separation {n : ℕ} (x : Fin n → ℤ) (a : Fin n × Fin n) : ℤ :=
  |x a.1-x a.2|

def vandermonde {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∏ a ∈ pairs n, separation x a

/-- Number of unordered pairs of different labels agreeing modulo the
specified power. The indicator sum is the larger-sieve pair count. -/
def count {n : ℕ} (x : Fin n → ℤ) (p d : ℕ) : ℕ :=
  ∑ a ∈ pairs n, if (p : ℤ)^d ∣ separation x a then 1 else 0

private theorem pair_ne_zero {n : ℕ} {x : Fin n → ℤ} (hx : Function.Injective x)
    {a : Fin n × Fin n} (ha : a ∈ pairs n) : separation x a ≠ 0 :=
  abs_ne_zero.mpr (sub_ne_zero.mpr (hx.ne (Finset.mem_filter.mp ha).2.ne))

theorem vandermonde_pos {n : ℕ} {x : Fin n → ℤ} (hx : Function.Injective x) :
    0 < vandermonde x :=
  Finset.prod_pos fun _ ha =>
    lt_of_le_of_ne (abs_nonneg _) (Ne.symm (pair_ne_zero hx ha))

theorem value_valuation {p n : ℕ} [Fact p.Prime] {x : Fin n → ℤ}
    (hx : Function.Injective x) :
    padicValInt p (vandermonde x) = ∑ a ∈ pairs n, padicValInt p (separation x a) := by
  have f (T : Finset (Fin n × Fin n)) (ht : T ⊆ pairs n) :
      padicValInt p (∏ a ∈ T, separation x a) = ∑ a ∈ T, padicValInt p (separation x a) := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      have hT : T ⊆ pairs n := fun b hb => ht (Finset.mem_insert_of_mem hb)
      rw [Finset.prod_insert ha,Finset.sum_insert ha,
        padicValInt.mul (pair_ne_zero hx (ht (Finset.mem_insert_self _ _)))
          (Finset.prod_ne_zero_iff.mpr fun b hb => pair_ne_zero hx (hT hb)),ih hT]
  exact f _ (Finset.Subset.rfl)

/-- At every truncation depth, the exact prime charge is the sum of the
truncated pair valuations. This uses all powers, without any density estimate. -/
theorem truncated_exact {p n : ℕ} [Fact p.Prime] {x : Fin n → ℤ}
    (hx : Function.Injective x) (m : ℕ) :
    ∑ d ∈ Finset.range m, count x p (d+1) =
      ∑ a ∈ pairs n, min m (padicValInt p (separation x a)) := by
  unfold count
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  let e := padicValInt p (separation x a)
  have nz := pair_ne_zero hx ha
  have d (k : ℕ) : ((p : ℤ)^(k+1) ∣ separation x a) ↔ k<e := by
    rw [padicValInt_dvd_iff,or_iff_right nz]
    exact Nat.succ_le_iff
  simp_rw [d]
  rw [← Finset.sum_filter]
  have f : (Finset.range m).filter (fun k => k<e) = Finset.range (min m e) := by
    ext k
    simp
  rw [f]
  simp [e]

theorem count_product_dvd {n : ℕ} {x : Fin n → ℤ} (hx : Function.Injective x)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (m : ℕ → ℕ) :
    (∏ p ∈ S, (p : ℤ)^(∑ d ∈ Finset.range (m p), count x p (d+1))) ∣
      vandermonde x := by
  apply DeterminantCredit.combine_primes _ hp
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  apply (padicValInt_dvd_iff _ _).mpr
  right
  rw [truncated_exact hx,value_valuation hx]
  exact Finset.sum_le_sum (fun _ _ => min_le_right _ _)

theorem vandermonde_bound {n : ℕ} {x : Fin n → ℤ} {B : ℤ}
    (h : ∀ i j, |x i-x j| ≤ B) :
    vandermonde x ≤ B^(pairs n).card := by
  calc
    _ ≤ ∏ _a ∈ pairs n, B :=
      Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun a _ => h a.1 a.2)
    _ = _ := Finset.prod_const _

/-- For nine distinct roots, combining all ordinary congruence counts can
spend at most the 36th power of their diameter. -/
theorem count_product_nine {x : Fin 9 → ℤ} (hx : Function.Injective x)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (m : ℕ → ℕ) {B : ℤ}
    (h : ∀ i j, |x i-x j| ≤ B) :
    (∏ p ∈ S, (p : ℤ)^(∑ d ∈ Finset.range (m p), count x p (d+1))) ≤ B^36 := by
  have d := Int.le_of_dvd (vandermonde_pos hx) (count_product_dvd hx S hp m)
  exact d.trans (by simpa only [pairs_card_nine] using vandermonde_bound h)

/-- No ordinary count at a level whose modulus exceeds the diameter.
This applies on actual integral grids regardless of their cube gaps. -/
theorem count_zero_above_diameter {n p d : ℕ} {x : Fin n → ℤ} (hx : Function.Injective x)
    (h : ∀ i j, |x i-x j| < (p : ℤ)^d) : count x p d = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  have pos : 0 < separation x a :=
    lt_of_le_of_ne (abs_nonneg _) (Ne.symm (pair_ne_zero hx ha))
  have nd : ¬ (p : ℤ)^d ∣ separation x a := by
    intro dv
    exact (not_le_of_gt (h a.1 a.2)) (Int.le_of_dvd pos dv)
  exact if_neg nd

#print axioms truncated_exact
#print axioms count_product_dvd
#print axioms count_product_nine
#print axioms count_zero_above_diameter

end OMA.SemiMagicCubes.WholeSquareRootPairSieve
