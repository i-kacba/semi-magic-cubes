import WholeSquarePairContentHeight

/-! A budget for all inert primes supported in one column of a chosen row pair.
Transposition gives the same budget on the other axis. -/
namespace OMA.SemiMagicCubes.WholeSquarePairContentHeight

open ResearchClaims WholeSquareLineContentHeight
open WholeSquareMixedResidualHeight (minGap)
open scoped BigOperators

/-- In the two rows indexed by `r`, the prime divides both entries of column
`j`, and the four other entries are units. -/
def pairPrimes (g : Grid ℤ) (r j : Fin 3) : Finset ℕ :=
  let i := (indexPair r).1
  let k := (indexPair r).2
  (g i j).natAbs.primeFactors.filter fun p =>
    p % 3 = 2 ∧ (p : ℤ) ∣ g i j ∧ (p : ℤ) ∣ g k j ∧
      ∀ l, l ≠ j → (¬ (p : ℤ) ∣ g i l) ∧ (¬ (p : ℤ) ∣ g k l)

theorem mem_pairPrimes {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) (p : ℕ) :
    p ∈ pairPrimes g r j ↔ p.Prime ∧ p % 3 = 2 ∧
      (p : ℤ) ∣ g (indexPair r).1 j ∧ (p : ℤ) ∣ g (indexPair r).2 j ∧
      ∀ l, l ≠ j → (¬ (p : ℤ) ∣ g (indexPair r).1 l) ∧
        (¬ (p : ℤ) ∣ g (indexPair r).2 l) := by
  constructor
  · intro hm
    obtain ⟨hp, hpair⟩ := Finset.mem_filter.mp hm
    exact ⟨Nat.prime_of_mem_primeFactors hp, hpair⟩
  · rintro ⟨hp, hinert, hi, hk, hout⟩
    have hd : p ∣ (g (indexPair r).1 j).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hi
    have hn : (g (indexPair r).1 j).natAbs ≠ 0 := by
      simpa using (hg.2.1 (indexPair r).1 j).ne'
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩, hinert, hi, hk, hout⟩

theorem pair_column_unique {g : Grid ℤ} (hg : SortedRootGrid g) {r j l : Fin 3} {p : ℕ}
    (hj : p ∈ pairPrimes g r j) (hl : p ∈ pairPrimes g r l) : j = l := by
  by_contra h
  have nonunit := ((mem_pairPrimes hg r j p).mp hj).2.2.1
  have unit := (((mem_pairPrimes hg r l p).mp hl).2.2.2.2 j h).1
  exact unit nonunit

def incidenceDepth (g : Grid ℤ) (r j : Fin 3) (p : ℕ) : ℕ :=
  pairDepth g j p (indexPair r).1 (indexPair r).2

/-- One factor for each qualifying prime in a fixed pair of rows. -/
def pairContent (g : Grid ℤ) (r : Fin 3) : ℤ :=
  ∏ j, ∏ p ∈ pairPrimes g r j, (p : ℤ) ^ (2 * incidenceDepth g r j p)

/-- Multiply over the three pairs on each axis. A prime appearing at different
pairs contributes once for each of those pairs. -/
def incidenceProduct (g : Grid ℤ) : ℤ :=
  (∏ r, pairContent g r) * ∏ r, pairContent (SixGaps.transpose g) r

theorem incidence_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {r j : Fin 3} {p : ℕ}
    (hp : p ∈ pairPrimes g r j) :
    (p : ℤ)^(7 * incidenceDepth g r j p) ∣ pairRootSteps g r := by
  obtain ⟨prime, inert, _, _, units⟩ := (mem_pairPrimes hg r j p).mp hp
  let i := (indexPair r).1
  let k := (indexPair r).2
  let m := incidenceDepth g r j p
  have hi : (p : ℤ)^m ∣ g i j :=
    (pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd _)
  have hk : (p : ℤ)^m ∣ g k j :=
    (pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd _)
  have prime_eq (q : ℕ) (hq : q.Prime) (hqd : (q : ℤ) ∣ (p : ℤ)^(3*m)) : q = p := by
    have hqp : (q : ℤ) ∣ (p : ℤ) :=
      (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hqd
    exact (Nat.prime_dvd_prime_iff_eq hq prime).mp (by exact_mod_cast hqp)
  have cubeGap (l : Fin 3) : (p : ℤ)^(3*m) ∣ g k l^3 - g i l^3 := by
    have eq : g k l^3 - g i l^3 = g k j^3 - g i j^3 := by
      linarith only [AxialSearch.rectangle hg i k j l]
    rw [eq, Nat.mul_comm 3 m, pow_mul]
    exact dvd_sub (pow_dvd_pow_of_dvd hk 3) (pow_dvd_pow_of_dvd hi 3)
  let e (l : Fin 3) := if l = j then m else 3*m
  have sum : ∑ l, e l = 7*m := by
    fin_cases j <;> simp [e, Fin.sum_univ_three] <;> omega
  change (p : ℤ)^(7*m) ∣ ∏ l, (g k l - g i l)
  rw [← sum, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_dvd_prod_of_dvd
  intro l _
  by_cases eq : l = j
  · subst l
    simpa [e] using dvd_sub hk hi
  · rw [show e l = 3*m from if_neg eq]
    exact WholeSquareInertSpacing.root_dvd_of_cube_dvd
      (fun q hq hqd => prime_eq q hq hqd ▸ inert)
      (fun q hq hqd => prime_eq q hq hqd ▸ (units l eq).2)
      (fun q hq hqd => prime_eq q hq hqd ▸ (units l eq).1)
      (cubeGap l)

theorem pairContent_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    (pairContent g r)^7 ∣ (pairRootSteps g r)^2 := by
  simp only [pairContent, ← Finset.prod_pow, ← pow_mul]
  rw [Finset.prod_sigma']
  apply Finset.prod_dvd_of_coprime
  · rintro ⟨j, p⟩ hj ⟨l, q⟩ hl hne
    have hjp := (Finset.mem_sigma.mp hj).2
    have hlq := (Finset.mem_sigma.mp hl).2
    have hpq : p ≠ q := by
      rintro rfl
      have he : j = l := pair_column_unique hg hjp hlq
      subst l
      exact hne rfl
    exact ((Nat.coprime_primes ((mem_pairPrimes hg r j p).mp hjp).1
      ((mem_pairPrimes hg r l q).mp hlq).1).mpr hpq).isCoprime.pow
  · rintro ⟨j, p⟩ hj
    have dv := pow_dvd_pow_of_dvd (incidence_dvd hg (Finset.mem_sigma.mp hj).2) 2
    rw [← pow_mul] at dv
    change (p : ℤ)^(2 * incidenceDepth g r j p * 7) ∣ (pairRootSteps g r)^2
    rw [show 2 * incidenceDepth g r j p * 7 = 7 * incidenceDepth g r j p * 2 by omega]
    exact dv

theorem incidenceProduct_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    (incidenceProduct g)^7 ∣ (rootSteps g)^2 := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) :
      (∏ r, pairContent f r)^7 ∣ (allRootSteps f)^2 := by
    have eq : (∏ r, pairRootSteps f r) = allRootSteps f := Fin.prod_univ_three _
    rw [← eq, ← Finset.prod_pow, ← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun r _ => pairContent_dvd hf r
  rw [incidenceProduct, rootSteps, mul_pow, mul_pow]
  exact mul_dvd_mul (axis hg) (axis (f := SixGaps.transpose g)
    (AxialSearch.transpose_grid hg))

/-- Every full-line prime is counted at each of the three pairs on its axis. -/
theorem columnPrimes_subset_pairPrimes {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    columnPrimes g j ⊆ pairPrimes g r j := by
  intro p hp
  obtain ⟨prime, inert, inside, outside⟩ := (mem_columnPrimes hg j p).mp hp
  exact (mem_pairPrimes hg r j p).mpr ⟨prime, inert, inside _, inside _,
    fun l hl => ⟨outside _ l hl, outside _ l hl⟩⟩

theorem lineProduct_dvd_incidenceProduct {g : Grid ℤ} (hg : SortedRootGrid g) :
    lineProduct g doubledDepth ∣ incidenceProduct g := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) :
      columnProduct f (doubledDepth f) ∣ ∏ r, pairContent f r := by
    let factor (r j : Fin 3) (p : ℕ) := (p : ℤ)^(2 * incidenceDepth f r j p)
    have eq : (∏ r, ∏ j, ∏ p ∈ columnPrimes f j, factor r j p) =
        columnProduct f (doubledDepth f) := by
      rw [Finset.prod_comm, columnProduct]
      apply Finset.prod_congr rfl
      intro j _
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro p _
      rw [Fin.prod_univ_three, doubledDepth, ← sum_pairDepth]
      simp only [Nat.mul_add, pow_add]
      rfl
    rw [← eq]
    apply Finset.prod_dvd_prod_of_dvd
    intro r _
    apply Finset.prod_dvd_prod_of_dvd
    intro j _
    exact Finset.prod_dvd_prod_of_subset _ _ (factor r j) (columnPrimes_subset_pairPrimes hf r j)
  unfold lineProduct incidenceProduct
  exact mul_dvd_mul (axis hg) (axis (f := SixGaps.transpose g) (AxialSearch.transpose_grid hg))

private theorem incidence_nonneg (g : Grid ℤ) : 0 ≤ incidenceProduct g := by
  have nonneg (f : Grid ℤ) : 0 ≤ ∏ r, pairContent f r :=
    Finset.prod_nonneg fun r _ => Finset.prod_nonneg fun j _ =>
      Finset.prod_nonneg fun p _ => by positivity
  exact mul_nonneg (nonneg g) (nonneg _)

theorem incidence_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    (incidenceProduct g)^14 < (minGap g)^49 :=
  height_of_dvd hg (incidence_nonneg g) (incidenceProduct_dvd hg)

theorem incidence_height_sharp {g : Grid ℤ} (hg : SortedRootGrid g) :
    (incidenceProduct g)^42 < (minGap g)^143 :=
  height_sharp_of_dvd hg (incidence_nonneg g) (incidenceProduct_dvd hg)

#print axioms mem_pairPrimes
#print axioms pair_column_unique
#print axioms incidence_dvd
#print axioms pairContent_dvd
#print axioms incidenceProduct_dvd
#print axioms columnPrimes_subset_pairPrimes
#print axioms lineProduct_dvd_incidenceProduct
#print axioms incidence_height
#print axioms incidence_height_sharp

end OMA.SemiMagicCubes.WholeSquarePairContentHeight
