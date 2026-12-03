import WholeSquareInertSpacing
import WholeSquareMixedResidualHeight

/-! Height bounds for the inert prime powers supported on exactly one full line. -/
namespace OMA.SemiMagicCubes.WholeSquareLineContentHeight

open ResearchClaims
open scoped BigOperators

/-- Inert primes dividing every root of column `j` and none outside it.
Applying the same definition to the transpose selects the row primes. -/
def columnPrimes (g : Grid ℤ) (j : Fin 3) : Finset ℕ :=
  (g 0 j).natAbs.primeFactors.filter fun p =>
    p % 3 = 2 ∧ (∀ i, (p : ℤ) ∣ g i j) ∧ ∀ i l, l ≠ j → ¬ (p : ℤ) ∣ g i l

theorem mem_columnPrimes {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) (p : ℕ) :
    p ∈ columnPrimes g j ↔ p.Prime ∧ p % 3 = 2 ∧
      (∀ i, (p : ℤ) ∣ g i j) ∧ ∀ i l, l ≠ j → ¬ (p : ℤ) ∣ g i l := by
  constructor
  · intro h
    obtain ⟨hp, hline⟩ := Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors hp, hline⟩
  · rintro ⟨hp, hi, hline, hout⟩
    have hd : p ∣ (g 0 j).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr (hline 0)
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, by simpa using (hg.2.1 0 j).ne'⟩, hi, hline, hout⟩

/-- The prime sets on the two axes are disjoint. -/
theorem column_row_disjoint {g : Grid ℤ} (hg : SortedRootGrid g) (j i : Fin 3) :
    Disjoint (columnPrimes g j) (columnPrimes (SixGaps.transpose g) i) := by
  rw [Finset.disjoint_left]
  intro p hcol hrow
  obtain ⟨_, _, _, outside⟩ := (mem_columnPrimes hg j p).mp hcol
  obtain ⟨_, _, inside, _⟩ := (mem_columnPrimes (AxialSearch.transpose_grid hg) i p).mp hrow
  obtain ⟨l, hl⟩ := exists_ne j
  exact outside i l hl (inside l)

def pairDepth (g : Grid ℤ) (j : Fin 3) (p : ℕ) (i k : Fin 3) : ℕ :=
  min (padicValInt p (g i j)) (padicValInt p (g k j))

def leastDepth (g : Grid ℤ) (j : Fin 3) (p : ℕ) : ℕ :=
  min (padicValInt p (g 0 j)) (pairDepth g j p 1 2)

/-- The median is the greatest of the three pairwise minima. -/
def middleDepth (g : Grid ℤ) (j : Fin 3) (p : ℕ) : ℕ :=
  max (pairDepth g j p 0 1) (max (pairDepth g j p 0 2) (pairDepth g j p 1 2))

theorem sum_pairDepth (g : Grid ℤ) (j : Fin 3) (p : ℕ) :
    pairDepth g j p 0 1 + pairDepth g j p 0 2 + pairDepth g j p 1 2 =
      2 * leastDepth g j p + middleDepth g j p := by
  unfold leastDepth middleDepth pairDepth
  omega

def columnProduct (g : Grid ℤ) (depth : Fin 3 → ℕ → ℕ) : ℤ :=
  ∏ j, ∏ p ∈ columnPrimes g j, (p : ℤ) ^ depth j p

/-- Multiply over all columns and all rows using the same exponent rule. -/
def lineProduct (g : Grid ℤ) (depth : Grid ℤ → Fin 3 → ℕ → ℕ) : ℤ :=
  columnProduct g (depth g) *
    columnProduct (SixGaps.transpose g) (depth (SixGaps.transpose g))

def rootStepProduct (g : Grid ℤ) (i k : Fin 3) : ℤ :=
  ∏ l, (g k l - g i l)

def allRootSteps (g : Grid ℤ) : ℤ :=
  rootStepProduct g 0 1 * rootStepProduct g 0 2 * rootStepProduct g 1 2

/-- A pair of roots in the nonunit column supplies one copy of its common depth.
Additivity and cancellation of the inert norm supply three copies in each unit column. -/
theorem prime_pair_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {j : Fin 3} {p m : ℕ}
    (hp : p ∈ columnPrimes g j) (i k : Fin 3)
    (hi : (p : ℤ)^m ∣ g i j) (hk : (p : ℤ)^m ∣ g k j) :
    (p : ℤ)^(7*m) ∣ rootStepProduct g i k := by
  obtain ⟨prime, inert, _, units⟩ := (mem_columnPrimes hg j p).mp hp
  have prime_eq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (p : ℤ)^(3*m) → q = p := by
    intro q hq hqd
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
  rw [← sum, ← Finset.prod_pow_eq_pow_sum, rootStepProduct]
  apply Finset.prod_dvd_prod_of_dvd
  intro l _
  by_cases eq : l = j
  · subst l
    simpa [e] using dvd_sub hk hi
  · rw [show e l = 3*m from if_neg eq]
    exact WholeSquareInertSpacing.root_dvd_of_cube_dvd
      (fun q hq hqd => prime_eq q hq hqd ▸ inert)
      (fun q hq hqd => prime_eq q hq hqd ▸ units k l eq)
      (fun q hq hqd => prime_eq q hq hqd ▸ units i l eq)
      (cubeGap l)

private theorem product_dvd {g : Grid ℤ} (hg : SortedRootGrid g)
    {depth : Fin 3 → ℕ → ℕ} {D : ℤ}
    (hd : ∀ j p, p ∈ columnPrimes g j → (p : ℤ)^depth j p ∣ D) :
    columnProduct g depth ∣ D := by
  rw [columnProduct, Finset.prod_sigma']
  apply Finset.prod_dvd_of_coprime
  · rintro ⟨j, p⟩ hj ⟨l, q⟩ hl hne
    have hjp := (mem_columnPrimes hg j p).mp (Finset.mem_sigma.mp hj).2
    have hlq := (mem_columnPrimes hg l q).mp (Finset.mem_sigma.mp hl).2
    have hpq : p ≠ q := by
      rintro rfl
      have eq : l = j := by
        by_contra hl
        exact (hjp.2.2.2 0 l hl) (hlq.2.2.1 0)
      subst l
      exact hne rfl
    exact ((Nat.coprime_primes hjp.1 hlq.1).mpr hpq).isCoprime.pow
  · rintro ⟨j, p⟩ h
    exact hd j p (Finset.mem_sigma.mp h).2

private theorem columnProduct_pow (g : Grid ℤ) (d : Fin 3 → ℕ → ℕ) (n : ℕ) :
    (columnProduct g d)^n = columnProduct g (fun j p => d j p * n) := by
  simp only [columnProduct, Finset.prod_pow, pow_mul]

private theorem columnProduct_pos (g : Grid ℤ) (d : Fin 3 → ℕ → ℕ) :
    0 < columnProduct g d := by
  apply Finset.prod_pos
  intro j _
  apply Finset.prod_pos
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact pow_pos (by exact_mod_cast prime.pos) _

private theorem leastDepth_le (g : Grid ℤ) (j : Fin 3) (p : ℕ) (i : Fin 3) :
    leastDepth g j p ≤ padicValInt p (g i j) := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem column_least_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (i k : Fin 3) :
    (columnProduct g (leastDepth g))^7 ∣ rootStepProduct g i k := by
  rw [columnProduct_pow]
  apply product_dvd hg
  intro j p hp
  rw [Nat.mul_comm]
  exact prime_pair_dvd hg hp i k
    ((pow_dvd_pow _ (leastDepth_le g j p i)).trans (padicValInt_dvd _))
    ((pow_dvd_pow _ (leastDepth_le g j p k)).trans (padicValInt_dvd _))

private theorem prime_all_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {j : Fin 3} {p : ℕ}
    (hp : p ∈ columnPrimes g j) :
    (p : ℤ)^(7 * (2 * leastDepth g j p + middleDepth g j p)) ∣ allRootSteps g := by
  have h (i k : Fin 3) : (p : ℤ)^(7 * pairDepth g j p i k) ∣ rootStepProduct g i k :=
    prime_pair_dvd hg hp i k
      ((pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd _))
      ((pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd _))
  rw [← sum_pairDepth]
  simp only [Nat.mul_add, pow_add, allRootSteps]
  exact mul_dvd_mul (mul_dvd_mul (h 0 1) (h 0 2)) (h 1 2)

theorem column_all_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    (columnProduct g (fun j p => 2 * leastDepth g j p + middleDepth g j p))^7 ∣
      allRootSteps g := by
  rw [columnProduct_pow]
  apply product_dvd hg
  intro j p hp
  rw [Nat.mul_comm]
  exact prime_all_dvd hg hp

private theorem rootStepProduct_pos {g : Grid ℤ} (hg : SortedRootGrid g) {i k : Fin 3}
    (hik : i < k) : 0 < rootStepProduct g i k :=
  Finset.prod_pos fun l _ => sub_pos.mpr (hg.2.2.2.1 l hik)

private theorem rootStepProduct_lt {g : Grid ℤ} (hg : SortedRootGrid g) {i k : Fin 3}
    (hik : i < k) : rootStepProduct g i k < (g 2 2)^3 := by
  calc
    rootStepProduct g i k < ∏ _l : Fin 3, g 2 2 := by
      apply Finset.prod_lt_prod_of_nonempty _ _ Finset.univ_nonempty
      · exact fun l _ => sub_pos.mpr (hg.2.2.2.1 l hik)
      · intro l _
        have hle : g k l ≤ g 2 2 :=
          ((hg.2.2.1 k).monotone (show l ≤ 2 by omega)).trans
            ((hg.2.2.2.1 2).monotone (show k ≤ 2 by omega))
        exact (sub_lt_self _ (hg.2.1 i l)).trans_le hle
    _ = _ := by rw [Fin.prod_univ_three]; ring

private theorem allRootSteps_lt {g : Grid ℤ} (hg : SortedRootGrid g) :
    allRootSteps g < (g 2 2)^9 := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have p01 := rootStepProduct_pos hg h01
  have p02 := rootStepProduct_pos hg h02
  have p12 := rootStepProduct_pos hg h12
  have a := rootStepProduct_lt hg h01
  have b := rootStepProduct_lt hg h02
  have c := rootStepProduct_lt hg h12
  calc
    allRootSteps g < (g 2 2)^3 * (g 2 2)^3 * (g 2 2)^3 :=
      mul_lt_mul'' (mul_lt_mul'' a b p01.le p02.le) c (mul_nonneg p01.le p02.le) p12.le
    _ = _ := by ring

private theorem both_axes {g : Grid ℤ} (hg : SortedRootGrid g)
    {d : Grid ℤ → Fin 3 → ℕ → ℕ} {n : ℕ}
    (h : ∀ f : Grid ℤ, SortedRootGrid f → (columnProduct f (d f))^7 < (f 2 2)^n) :
    (lineProduct g d)^7 < (g 2 2)^(2*n) := by
  have hc := h g hg
  have hr : (columnProduct (SixGaps.transpose g) (d (SixGaps.transpose g)))^7 < (g 2 2)^n :=
    h _ (AxialSearch.transpose_grid hg)
  rw [lineProduct, mul_pow, Nat.mul_comm 2 n, pow_mul, pow_two]
  exact mul_lt_mul'' hc hr (pow_pos (columnProduct_pos _ _) 7).le
    (pow_pos (columnProduct_pos _ _) 7).le

private theorem fourth_lt_min_gap {g : Grid ℤ} (hg : SortedRootGrid g) :
    (g 2 2)^4 < (WholeSquareMixedResidualHeight.minGap g)^3 :=
  WholeSquarePrimitiveFiniteness.fourth_lt_cube hg (WholeSquareMixedResidualHeight.minGap_axial g)

/-- The product of fifth powers of the least depths has its own sharper bound. -/
theorem fifth_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    ((lineProduct g leastDepth)^5)^14 < (WholeSquareMixedResidualHeight.minGap g)^45 := by
  have order : (0 : Fin 3) < 2 := by decide
  have h := both_axes (d := leastDepth) (n := 3) hg fun f hf =>
    (Int.le_of_dvd (rootStepProduct_pos hf order) (column_least_dvd hf 0 2)).trans_lt
      (rootStepProduct_lt hf order)
  have hpos : 0 < lineProduct g leastDepth :=
    mul_pos (columnProduct_pos _ _) (columnProduct_pos _ _)
  have squared := pow_lt_pow_left₀ h (pow_pos hpos 7).le (by decide : 2 ≠ 0)
  have cubed := pow_lt_pow_left₀ (fourth_lt_min_gap hg)
    (pow_nonneg (hg.2.1 2 2).le 4) (by decide : 3 ≠ 0)
  have bound : (lineProduct g leastDepth)^14 < (WholeSquareMixedResidualHeight.minGap g)^9 := by
    simpa only [← pow_mul] using squared.trans (by simpa only [← pow_mul] using cubed)
  simpa only [← pow_mul] using
    pow_lt_pow_left₀ bound (pow_pos hpos 14).le (by decide : 5 ≠ 0)

def weightedDepth (g : Grid ℤ) (j : Fin 3) (p : ℕ) : ℕ :=
  3 * leastDepth g j p + 2 * middleDepth g j p

def doubledDepth (g : Grid ℤ) (j : Fin 3) (p : ℕ) : ℕ :=
  2 * (2 * leastDepth g j p + middleDepth g j p)

private theorem column_doubled_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    (columnProduct g (doubledDepth g))^7 < (g 2 2)^18 := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have hp : 0 < allRootSteps g :=
    mul_pos (mul_pos (rootStepProduct_pos hg h01) (rootStepProduct_pos hg h02))
      (rootStepProduct_pos hg h12)
  have h := Int.le_of_dvd hp (column_all_dvd hg)
  let d (j : Fin 3) (p : ℕ) := 2 * leastDepth g j p + middleDepth g j p
  have bound := pow_lt_pow_left₀ (h.trans_lt (allRootSteps_lt hg))
    (pow_pos (columnProduct_pos g d) 7).le (by decide : 2 ≠ 0)
  have eq : columnProduct g (doubledDepth g) = (columnProduct g d)^2 := by
    rw [columnProduct_pow]
    change columnProduct g (fun j p => 2 * d j p) =
      columnProduct g (fun j p => d j p * 2)
    simp only [Nat.mul_comm 2]
  rw [eq, ← pow_mul]
  simpa only [← pow_mul] using bound

/-- The per-prime estimate `3s+2b ≤ 2(2s+b)` holds simultaneously across both axes. -/
theorem weighted_le_doubled (g : Grid ℤ) :
    lineProduct g weightedDepth ≤ lineProduct g doubledDepth := by
  have bound (f : Grid ℤ) : columnProduct f (weightedDepth f) ≤ columnProduct f (doubledDepth f) := by
    apply Finset.prod_le_prod
    · intro j _
      exact Finset.prod_nonneg fun p _ => by positivity
    · intro j _
      apply Finset.prod_le_prod
      · intro p _
        positivity
      · intro p hp
        have prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        apply pow_le_pow_right₀ (by exact_mod_cast prime.one_lt.le)
        unfold weightedDepth doubledDepth
        omega
  unfold lineProduct
  exact mul_le_mul (bound g) (bound _) (columnProduct_pos _ _).le (columnProduct_pos _ _).le

/-- The product of the budgets `p^(2(2s+b))` on all six lines. -/
theorem doubled_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    (lineProduct g doubledDepth)^7 < (WholeSquareMixedResidualHeight.minGap g)^27 := by
  have h := both_axes (d := doubledDepth) (n := 18) hg fun _ hf => column_doubled_height hf
  have lift := pow_lt_pow_left₀ (fourth_lt_min_gap hg)
    (pow_nonneg (hg.2.1 2 2).le 4) (by decide : 9 ≠ 0)
  exact h.trans (by simpa only [← pow_mul] using lift)

theorem weighted_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    (lineProduct g weightedDepth)^7 < (WholeSquareMixedResidualHeight.minGap g)^27 := by
  have nonneg : 0 ≤ lineProduct g weightedDepth :=
    (mul_pos (columnProduct_pos _ _) (columnProduct_pos _ _)).le
  exact (pow_le_pow_left₀ nonneg (weighted_le_doubled g) 7).trans_lt (doubled_height hg)

#print axioms mem_columnPrimes
#print axioms column_row_disjoint
#print axioms sum_pairDepth
#print axioms prime_pair_dvd
#print axioms column_least_dvd
#print axioms column_all_dvd
#print axioms fifth_height
#print axioms weighted_le_doubled
#print axioms doubled_height
#print axioms weighted_height

end OMA.SemiMagicCubes.WholeSquareLineContentHeight
