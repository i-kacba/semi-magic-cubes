import WholeSquareLevelDeterminant
import Mathlib.Data.Finset.Prod

/-! Six shared entries of two partitions and the remaining three modular tests. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityTradeEnergy

open scoped BigOperators

/-- At one support the factorial energy counts ordered pairs of different partitions. -/
theorem support_energy {α : Type*} [DecidableEq α] (partitions : Finset α) :
    partitions.offDiag.card = partitions.card^2 - partitions.card := by
  rw [Finset.offDiag_card, pow_two]

private theorem derangement_three (a b c : Fin 3) (a0 : a ≠ 0) (b1 : b ≠ 1)
    (c2 : c ≠ 2) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- In the original equal-sum layout, two disjoint transversals of the common
sum force a repeated value. Hence a distinct support has at most two partitions. -/
theorem disjoint_transversals_repeat {T : ℕ} (f : Fin 3 → Fin 3 → ℕ)
    (rows : ∀ i, ∑ j, f i j = T) (cols : ∀ j, ∑ i, f i j = T)
    (s t : Equiv.Perm (Fin 3)) (disjoint : ∀ i, s i ≠ t i)
    (s_sum : ∑ i, f i (s i) = T) (t_sum : ∑ i, f i (t i) = T) :
    ¬ Function.Injective (fun p : Fin 3 × Fin 3 => f p.1 p.2) := by
  intro inj
  let g (i j : Fin 3) := f i (s j)
  let p : Equiv.Perm (Fin 3) := t.trans s.symm
  have pj (i : Fin 3) : s (p i) = t i := s.apply_symm_apply _
  have moved (i : Fin 3) : p i ≠ i := by
    intro same
    exact disjoint i ((congrArg s same.symm).trans (pj i))
  have choices := derangement_three (p 0) (p 1) (p 2) (moved 0) (moved 1) (moved 2)
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
  have r (i : Fin 3) : ∑ j, g i j = T :=
    (Equiv.sum_comp s (fun j => f i j)).trans (rows i)
  have c (j : Fin 3) : ∑ i, g i j = T := cols (s j)
  have d0 : ∑ i, g i i = T := s_sum
  have d1 : ∑ i, g i (p i) = T := by simpa only [g, pj] using t_sum
  have r0 := r 0
  have r1 := r 1
  have r2 := r 2
  have c0 := c 0
  have c2 := c 2
  simp only [Fin.sum_univ_three] at r0 r1 r2 c0 c2 d0 d1
  have repeated : g 0 0 = g 1 2 := by
    rcases choices with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> rw [a,b,c] at d1 <;> omega
  exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst (@inj (0,s 0) (1,s 2) repeated))

/-- Row and column representations at the same level, joined along the off-diagonal
six-cycle. The two sides can independently be restricted to positive, injective grids. -/
structure CyclePair where
  level : ℕ
  row : Fin 3 → Fin 3 → ℕ
  col : Fin 3 → Fin 3 → ℕ
  shared : ∀ i j, i ≠ j → row i j = col i j
  row_sum : ∀ i, ∑ j, (row i j)^3 = level
  col_sum : ∀ j, ∑ i, (col i j)^3 = level

abbrev Exact (c : CyclePair) : Prop := ∀ i, c.row i i = c.col i i

theorem cube_balance (c : CyclePair) :
    (c.row 0 0)^3 + (c.row 1 1)^3 + (c.row 2 2)^3 =
      (c.col 0 0)^3 + (c.col 1 1)^3 + (c.col 2 2)^3 := by
  have full : (∑ i, ∑ j, (c.row i j)^3) = ∑ i, ∑ j, (c.col i j)^3 := by
    calc
      _ = ∑ _i : Fin 3, c.level := Finset.sum_congr rfl fun i _ => c.row_sum i
      _ = ∑ j, ∑ i, (c.col i j)^3 := Finset.sum_congr rfl fun j _ => (c.col_sum j).symm
      _ = _ := Finset.sum_comm
  simp only [Fin.sum_univ_three] at full
  rw [c.shared 0 1 (by decide), c.shared 0 2 (by decide), c.shared 1 0 (by decide),
    c.shared 1 2 (by decide), c.shared 2 0 (by decide), c.shared 2 1 (by decide)] at full
  omega

private theorem fin_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

theorem exact_of_two (c : CyclePair) {i j : Fin 3} (ij : i ≠ j)
    (hi : c.row i i = c.col i i) (hj : c.row j j = c.col j j) : Exact c := by
  have balance := cube_balance c
  have root_eq {a b : ℕ} (same : a^3 = b^3) : a = b :=
    Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0) same
  rcases fin_three i with rfl | rfl | rfl <;>
    rcases fin_three j with rfl | rfl | rfl <;> try contradiction
  all_goals
    rw [hi, hj] at balance
    intro k
    rcases fin_three k with rfl | rfl | rfl <;> first | assumption | (apply root_eq; omega)

theorem exact_common (c : CyclePair) (h : Exact c) :
    WholeSquareTransversalSum.Common (fun v => (c.row v.1 v.2)^3) c.level := by
  have eq : c.row = c.col := by
    funext i j
    by_cases same : i = j
    · subst j
      exact h i
    · exact c.shared i j same
  exact ⟨c.row_sum, by rw [eq]; exact c.col_sum⟩

private theorem sum_three_reindex (f : Fin 3 → ℕ) {i j k : Fin 3}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (∑ l, f l) = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> omega

theorem residual_cross_ne (c : CyclePair)
    (inj : Function.Injective (fun p : Fin 3 × Fin 3 => c.row p.1 p.2))
    {i j : Fin 3} (ij : i ≠ j) : c.row i i ≠ c.col j j := by
  intro same
  have third : ∀ a b : Fin 3, a ≠ b → ∃ k, a ≠ k ∧ k ≠ b := by decide
  obtain ⟨k, ik, kj⟩ := third i j ij
  have sumEq := (c.row_sum i).trans (c.col_sum j).symm
  rw [sum_three_reindex _ ij ik kj.symm, sum_three_reindex _ ij ik kj.symm, same,
    c.shared i j ij, ← c.shared k j kj] at sumEq
  have eq := Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0)
    (show (c.row i k)^3 = (c.row k j)^3 by omega)
  exact ik (congrArg Prod.fst (@inj (i,k) (k,j) eq))

private theorem two_discrepancies (c : CyclePair) (h : ¬ Exact c) :
    ∃ i j : Fin 3, i ≠ j ∧ c.row i i ≠ c.col i i ∧ c.row j j ≠ c.col j j := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp h
  by_contra! no
  have other (k : Fin 3) (hk : i ≠ k) : c.row k k = c.col k k :=
    no i k hk hi
  have next : ∀ k : Fin 3, k ≠ k+1 ∧ k ≠ k+2 ∧ k+1 ≠ k+2 := by decide
  exact h (exact_of_two c (next i).2.2 (other (i+1) (next i).1)
    (other (i+2) (next i).2.1))

def hitPrimes (q : Finset ℕ) (u v : ℕ) : Finset ℕ :=
  q.filter fun p => u % p = v % p

theorem one_prime_hit {q : Finset ℕ} {B u v : ℕ}
    (primes : ∀ p ∈ q, p.Prime) (large : ∀ p ∈ q, B < p*p)
    (ub : u ≤ B) (vb : v ≤ B) (different : u ≠ v) : (hitPrimes q u v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp t ht
  obtain ⟨pq, pu⟩ := Finset.mem_filter.mp hp
  obtain ⟨tq, tu⟩ := Finset.mem_filter.mp ht
  by_contra ne
  have cop := (Nat.coprime_primes (primes p pq) (primes t tq)).mpr ne
  have wide : B < p*t := by
    rcases le_total p t with le | le
    · exact (large p pq).trans_le (Nat.mul_le_mul_left p le)
    · exact (large t tq).trans_le (Nat.mul_le_mul_right t le)
  rcases lt_or_gt_of_ne different with uv | vu
  · have dvd := cop.mul_dvd_of_dvd_of_dvd
      ((Nat.modEq_iff_dvd' uv.le).mp pu) ((Nat.modEq_iff_dvd' uv.le).mp tu)
    exact (not_le_of_gt wide) ((Nat.le_of_dvd (by omega) dvd).trans (by omega))
  · have dvd := cop.mul_dvd_of_dvd_of_dvd
      ((Nat.modEq_iff_dvd' vu.le).mp pu.symm) ((Nat.modEq_iff_dvd' vu.le).mp tu.symm)
    exact (not_le_of_gt wide) ((Nat.le_of_dvd (by omega) dvd).trans (by omega))

/-- Number of independent prime assignments accepted by the three modular tests. -/
def multiplicity (q : Fin 3 → Finset ℕ) (c : CyclePair) : ℕ :=
  ∏ i, (hitPrimes (q i) (c.row i i) (c.col i i)).card

theorem exact_multiplicity {q : Fin 3 → Finset ℕ} {K : ℕ}
    (size : ∀ i, (q i).card = K) {c : CyclePair} (h : Exact c) :
    multiplicity q c = K^3 := by
  simp [multiplicity, hitPrimes, h, size]

theorem false_multiplicity {q : Fin 3 → Finset ℕ} {B K : ℕ}
    (size : ∀ i, (q i).card = K) (primes : ∀ i p, p ∈ q i → p.Prime)
    (large : ∀ i p, p ∈ q i → B < p*p) {c : CyclePair}
    (bound : ∀ i, c.row i i ≤ B ∧ c.col i i ≤ B) (h : ¬ Exact c) :
    multiplicity q c ≤ K := by
  obtain ⟨i, j, ij, hi, hj⟩ := two_discrepancies c h
  calc
    _ ≤ ∏ k : Fin 3, if k = i ∨ k = j then 1 else K := by
      unfold multiplicity
      apply Finset.prod_le_prod'
      intro k _
      split_ifs with hk
      · rcases hk with ki | kj
        · subst k
          exact one_prime_hit (primes i) (large i) (bound i).1 (bound i).2 hi
        · subst k
          exact one_prime_hit (primes j) (large j) (bound j).1 (bound j).2 hj
      · rw [← size k]
        exact Finset.card_filter_le _ _
    _ = K := by
      fin_cases i <;> fin_cases j <;> simp_all [Fin.prod_univ_three]

/-- Exact matches contribute K³. A false match contributes at most K over all
assignments, even when one of the three comparisons holds integrally. -/
theorem collision_mass_bounds {α : Type*} (S : Finset α) (c : α → CyclePair)
    {q : Fin 3 → Finset ℕ} {B K : ℕ}
    (size : ∀ i, (q i).card = K) (primes : ∀ i p, p ∈ q i → p.Prime)
    (large : ∀ i p, p ∈ q i → B < p*p)
    (bound : ∀ a ∈ S, ∀ i, (c a).row i i ≤ B ∧ (c a).col i i ≤ B) :
    let A := (S.filter fun a => Exact (c a)).card
    K^3*A ≤ ∑ a ∈ S, multiplicity q (c a) ∧
      (∑ a ∈ S, multiplicity q (c a)) ≤ K^3*A + K*(S.card-A) := by
  classical
  dsimp only
  have split := Finset.sum_filter_add_sum_filter_not S (fun a => Exact (c a))
    (fun a => multiplicity q (c a))
  have exactPart : (∑ a ∈ S.filter (fun a => Exact (c a)), multiplicity q (c a)) =
      (S.filter fun a => Exact (c a)).card * K^3 := by
    exact Finset.sum_const_nat fun a ha => exact_multiplicity size (Finset.mem_filter.mp ha).2
  have falsePart : (∑ a ∈ S.filter (fun a => ¬ Exact (c a)), multiplicity q (c a)) ≤
      (S.filter fun a => ¬ Exact (c a)).card * K := by
    calc
      _ ≤ ∑ _a ∈ S.filter (fun a => ¬ Exact (c a)), K :=
        Finset.sum_le_sum fun a ha =>
          false_multiplicity size primes large (bound a (Finset.mem_filter.mp ha).1)
            (Finset.mem_filter.mp ha).2
      _ = _ := Finset.sum_const_nat fun _ _ => rfl
  have cards := Finset.card_filter_add_card_filter_not (s := S) (fun a => Exact (c a))
  have fcard : (S.filter fun a => ¬ Exact (c a)).card =
      S.card - (S.filter fun a => Exact (c a)).card := by omega
  rw [fcard, Nat.mul_comm _ K] at falsePart
  rw [← split, exactPart, Nat.mul_comm _ (K^3)]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left falsePart _⟩

def discrepancy (c : CyclePair) (i : Fin 3) : ℤ :=
  (c.row i i : ℤ)^3 - (c.col i i : ℤ)^3

def weightedDiscrepancy (c : CyclePair) : ℤ :=
  discrepancy c 0 + 2 * discrepancy c 1 + 3 * discrepancy c 2

/-- In the four tests, an exact hit in a coordinate and in the weighted
discrepancy force all coordinates to match integrally. -/
theorem exact_of_weighted_and_one (c : CyclePair) (w : weightedDiscrepancy c = 0)
    {i : Fin 3} (e : c.row i i = c.col i i) : Exact c := by
  have balance := cube_balance c
  have balanceZ :
      (c.row 0 0 : ℤ)^3 + (c.row 1 1 : ℤ)^3 + (c.row 2 2 : ℤ)^3 =
        (c.col 0 0 : ℤ)^3 + (c.col 1 1 : ℤ)^3 + (c.col 2 2 : ℤ)^3 := by
    exact_mod_cast balance
  have total : discrepancy c 0 + discrepancy c 1 + discrepancy c 2 = 0 := by
    unfold discrepancy
    linarith only [balanceZ]
  have single : discrepancy c i = 0 := by simp [discrepancy,e]
  unfold weightedDiscrepancy at w
  have allZero : discrepancy c 0 = 0 ∧ discrepancy c 1 = 0 ∧ discrepancy c 2 = 0 := by
    rcases fin_three i with rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩
  have zero (j : Fin 3) : discrepancy c j = 0 := by
    rcases fin_three j with rfl | rfl | rfl
    · exact allZero.1
    · exact allZero.2.1
    · exact allZero.2.2
  intro j
  have z := sub_eq_zero.mp (zero j)
  have cubes : (c.row j j)^3 = (c.col j j)^3 := by exact_mod_cast z
  exact Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0) cubes

/-- A fourth independent prime set tests a weighted sum of the cube differences. -/
def weightedHits (q : Finset ℕ) (c : CyclePair) : Finset ℕ :=
  q.filter fun p => (p : ℤ) ∣ weightedDiscrepancy c

theorem four_exact_multiplicity {q : Fin 3 → Finset ℕ} {q₄ : Finset ℕ} {K : ℕ}
    (size : ∀ i, (q i).card = K) (size₄ : q₄.card = K) {c : CyclePair} (h : Exact c) :
    multiplicity q c * (weightedHits q₄ c).card = K^4 := by
  have zero : weightedDiscrepancy c = 0 := by simp [weightedDiscrepancy, discrepancy, h]
  rw [exact_multiplicity size h]
  simp [weightedHits, zero, size₄, pow_succ]

theorem four_false_multiplicity {q : Fin 3 → Finset ℕ} {q₄ : Finset ℕ} {B K L : ℕ}
    (size : ∀ i, (q i).card = K) (size₄ : q₄.card = K)
    (primes : ∀ i p, p ∈ q i → p.Prime) (large : ∀ i p, p ∈ q i → B < p*p)
    {c : CyclePair} (bound : ∀ i, c.row i i ≤ B ∧ c.col i i ≤ B) (h : ¬ Exact c)
    (weighted : weightedDiscrepancy c ≠ 0 → (weightedHits q₄ c).card ≤ L) :
    multiplicity q c * (weightedHits q₄ c).card ≤ K * max 1 L := by
  by_cases w : weightedDiscrepancy c = 0
  · have m : multiplicity q c ≤ 1 := by
      calc
        _ ≤ ∏ _i : Fin 3, 1 := Finset.prod_le_prod' fun i _ =>
          one_prime_hit (primes i) (large i) (bound i).1 (bound i).2
            (fun he => h (exact_of_weighted_and_one c w he))
        _ = 1 := by simp
    have qle : (weightedHits q₄ c).card ≤ K := size₄ ▸ Finset.card_filter_le _ _
    calc
      _ ≤ 1*K := Nat.mul_le_mul m qle
      _ = K*1 := Nat.mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_left K (le_max_left 1 L)
  · exact Nat.mul_le_mul (false_multiplicity size primes large bound h)
      ((weighted w).trans (le_max_right 1 L))

/-- Subtracting a zero-frequency baseline leaves a signed upper-bound target. -/
theorem signed_majorant {K A U : ℕ} (h : K^3*A ≤ U) (baseline : ℚ) :
    (K:ℚ)^3*(A:ℚ) ≤ baseline + max 0 ((U:ℚ)-baseline) := by
  have castBound : (((K^3*A : ℕ) : ℚ)) ≤ (U:ℚ) := Nat.cast_le.mpr h
  rw [Nat.cast_mul, Nat.cast_pow] at castBound
  have maxBound := le_max_right (0:ℚ) ((U:ℚ)-baseline)
  linarith only [castBound,maxBound]

#print axioms support_energy
#print axioms disjoint_transversals_repeat
#print axioms cube_balance
#print axioms exact_of_two
#print axioms exact_common
#print axioms residual_cross_ne
#print axioms one_prime_hit
#print axioms exact_multiplicity
#print axioms false_multiplicity
#print axioms collision_mass_bounds
#print axioms exact_of_weighted_and_one
#print axioms four_exact_multiplicity
#print axioms four_false_multiplicity
#print axioms signed_majorant

end OMA.SemiMagicCubes.WholeSquareRarityTradeEnergy
