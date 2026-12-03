import WholeSquareLineResidual
import WholeSquareNonunitPair
import WholeSquarePairContentHeightIncidences

/-! Extract the exact residual factors of single pairs and full single lines
using one shared incidence product over both axes. -/

namespace OMA.SemiMagicCubes.WholeSquareCombinedPairResidual

open ResearchClaims WholeSquareMixedVandermonde WholeSquareLineContentHeight
open WholeSquareMixedResidualHeight WholeSquarePairContentHeight
open WholeSquareNonunitPair (ColumnPair)

open scoped BigOperators

/-- An eligible pair at a given unordered row pair and column. -/
def PairAt (p : ℕ) (g : Grid ℤ) (r j : Fin 3) : Prop :=
  ∃ a b : Equiv.Perm (Fin 3), b 2 = j ∧
    (indexPair r = (a 0, a 1) ∨ indexPair r = (a 1, a 0)) ∧ ColumnPair p g a b

noncomputable def eligiblePairPrimes (g : Grid ℤ) (r j : Fin 3) : Finset ℕ := by
  classical
  exact (pairPrimes g r j).filter fun p => PairAt p g r j

private theorem pair_at_incidence {p : ℕ} {g : Grid ℤ} (hg : SortedRootGrid g)
    (hp : p.Prime) (hi : p % 3 = 2) {r j : Fin 3} (h : PairAt p g r j) :
    p ∈ pairPrimes g r j := by
  obtain ⟨a,b,hj,hr,h⟩ := h
  have off (l : Fin 3) (hl : l ≠ j) :
      (¬ (p : ℤ) ∣ g (a 0) l) ∧ (¬ (p : ℤ) ∣ g (a 1) l) := by
    obtain ⟨k,rfl⟩ := b.surjective l
    have hk : k ≠ 2 := fun e => hl (e ▸ hj)
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact ⟨h.unitBox 0 0, h.unitBox 1 0⟩
    · exact ⟨h.unitBox 0 1, h.unitBox 1 1⟩
  apply (mem_pairPrimes hg r j p).mpr
  rcases hr with hr | hr
  · rw [hr, ← hj]
    exact ⟨hp, hi, h.first, h.second, fun l hl => off l (by rwa [← hj])⟩
  · rw [hr, ← hj]
    exact ⟨hp, hi, h.second, h.first, fun l hl => (off l (by rwa [← hj])).symm⟩

theorem mem_eligiblePairPrimes {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) (p : ℕ) :
    p ∈ eligiblePairPrimes g r j ↔ p.Prime ∧ p % 3 = 2 ∧ PairAt p g r j := by
  classical
  rw [eligiblePairPrimes, Finset.mem_filter]
  constructor
  · rintro ⟨h, ha⟩
    have hm := (mem_pairPrimes hg r j p).mp h
    exact ⟨hm.1, hm.2.1, ha⟩
  · rintro ⟨hp, hi, h⟩
    exact ⟨pair_at_incidence hg hp hi h, h⟩

noncomputable def pairAxisPrimes (g : Grid ℤ) : Finset ℕ :=
  Finset.univ.biUnion fun r => Finset.univ.biUnion (eligiblePairPrimes g r)

noncomputable def pairSupport (g : Grid ℤ) : Finset ℕ :=
  pairAxisPrimes g ∪ pairAxisPrimes (SixGaps.transpose g)

noncomputable def extractedPrimes (g : Grid ℤ) : Finset ℕ :=
  WholeSquareLineResidual.linePrimes g ∪ pairSupport g

/-- Every eligible column pair is included, in either order. -/
theorem column_pair_mem {p : ℕ} {g : Grid ℤ} (hg : SortedRootGrid g) (hp : p.Prime)
    (hi : p % 3 = 2) {a b : Equiv.Perm (Fin 3)} (h : ColumnPair p g a b) :
    p ∈ pairAxisPrimes g := by
  have covers : ∀ i k : Fin 3, i ≠ k →
      ∃ r : Fin 3, indexPair r = (i,k) ∨ indexPair r = (k,i) := by decide
  obtain ⟨r, hr⟩ := covers (a 0) (a 1) (a.injective.ne (by decide))
  apply Finset.mem_biUnion.mpr
  refine ⟨r, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨b 2, Finset.mem_univ _, ?_⟩⟩
  exact (mem_eligiblePairPrimes hg r (b 2) p).mpr ⟨hp, hi, ⟨a,b,rfl,hr,h⟩⟩

private def actual (g : Grid ℤ) (p : ℕ) : ℤ := (p : ℤ)^padicValInt p (residual g)

noncomputable def extracted (g : Grid ℤ) : ℤ :=
  ∏ p ∈ extractedPrimes g, actual g p

noncomputable def remaining (g : Grid ℤ) : ℤ := residual g / extracted g

private theorem pair_axis_prime {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} (h : p ∈ pairAxisPrimes g) : p.Prime := by
  obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hr
  exact ((mem_eligiblePairPrimes hg r j p).mp hj).1

private theorem pair_support_prime {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} (h : p ∈ pairSupport g) : p.Prime :=
  (Finset.mem_union.mp h).elim (pair_axis_prime hg) (pair_axis_prime (AxialSearch.transpose_grid hg))

private theorem line_prime {g : Grid ℤ} (hg : SortedRootGrid g)
    {p : ℕ} (h : p ∈ WholeSquareLineResidual.linePrimes g) : p.Prime := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) (h : p ∈ WholeSquareLineResidual.axisPrimes f) :
      p.Prime := by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
    exact ((mem_columnPrimes hf j p).mp hj).1
  exact (Finset.mem_union.mp h).elim (axis hg) (axis (AxialSearch.transpose_grid hg))

private theorem extracted_prime {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (h : p ∈ extractedPrimes g) : p.Prime :=
  (Finset.mem_union.mp h).elim (line_prime hg) (pair_support_prime hg)

theorem extracted_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < extracted g :=
  Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (extracted_prime hg hp).pos) _

theorem extracted_dvd {g : Grid ℤ} (hg : SortedRootGrid g) : extracted g ∣ residual g := by
  apply DeterminantCredit.combine_primes
  · exact fun _ hp => extracted_prime hg hp
  · intro p hp
    let : Fact p.Prime := ⟨extracted_prime hg hp⟩
    exact padicValInt_dvd _

theorem factor {g : Grid ℤ} (hg : SortedRootGrid g) : extracted g * remaining g = residual g := by
  rw [remaining, mul_comm, Int.ediv_mul_cancel (extracted_dvd hg)]

/-- Completeness of the extraction at primes with an eligible line or pair. -/
theorem remaining_avoids {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (h : p ∈ extractedPrimes g) : ¬ (p : ℤ) ∣ remaining g := by
  let : Fact p.Prime := ⟨extracted_prime hg h⟩
  intro hd
  let v := padicValInt p (residual g)
  have d : (p : ℤ)^v ∣ extracted g := Finset.dvd_prod_of_mem _ h
  have bad : (p : ℤ)^(v+1) ∣ residual g := by
    rw [pow_succ, ← factor hg]
    exact mul_dvd_mul d hd
  have le : v+1 ≤ v := ((padicValInt_dvd_iff _ _).mp bad).resolve_left (residual_pos hg).ne'
  omega

private def incidenceFactor (g : Grid ℤ) (r j : Fin 3) (p : ℕ) : ℤ :=
  (p : ℤ)^(2 * incidenceDepth g r j p)

private noncomputable def pairAxisBudget (g : Grid ℤ) : ℤ :=
  ∏ r, ∏ j, ∏ p ∈ eligiblePairPrimes g r j, incidenceFactor g r j p

private noncomputable def pairBudget (g : Grid ℤ) : ℤ :=
  pairAxisBudget g * pairAxisBudget (SixGaps.transpose g)

private theorem pair_local_credit {g : Grid ℤ} (hg : SortedRootGrid g) {r j : Fin 3} {p : ℕ}
    (h : p ∈ eligiblePairPrimes g r j) : actual g p ∣ incidenceFactor g r j p := by
  obtain ⟨hp, hi, a, b, hj, hr, h⟩ := (mem_eligiblePairPrimes hg r j p).mp h
  let : Fact p.Prime := ⟨hp⟩
  apply pow_dvd_pow
  have cap := WholeSquareNonunitPair.residual_valuation_bound hi hg h
  unfold incidenceDepth pairDepth
  rcases hr with hr | hr
  · simpa only [hr, ← hj, Prod.fst, Prod.snd] using cap
  · simpa only [hr, ← hj, Prod.fst, Prod.snd, min_comm] using cap

private theorem actual_pair_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∏ p ∈ pairSupport g, actual g p) ∣ pairBudget g := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) {p : ℕ} (h : p ∈ pairAxisPrimes f) :
      actual f p ∣ pairAxisBudget f := by
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hr
    apply (pair_local_credit hf hj).trans
    apply (Finset.dvd_prod_of_mem _ hj).trans
    apply (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
  apply DeterminantCredit.combine_primes
  · exact fun _ hp => pair_support_prime hg hp
  · intro p hp
    change actual g p ∣ pairBudget g
    rcases Finset.mem_union.mp hp with hc | hr
    · exact dvd_mul_of_dvd_left (axis hg hc) _
    · have h := axis (f := SixGaps.transpose g) (AxialSearch.transpose_grid hg) hr
      have e : actual (SixGaps.transpose g) p = actual g p := by
        unfold actual
        rw [WholeSquareLineResidual.residual_transpose]
      rw [e] at h
      exact dvd_mul_of_dvd_right h (pairAxisBudget g)

private theorem pair_line_disjoint {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    Disjoint (columnPrimes g j) (eligiblePairPrimes g r j) := by
  rw [Finset.disjoint_left]
  intro p hl he
  obtain ⟨_, _, a,b,hj,_,h⟩ := (mem_eligiblePairPrimes hg r j p).mp he
  have inside := ((mem_columnPrimes hg j p).mp hl).2.2.1 (a 2)
  exact h.outside (hj.symm ▸ inside)

private theorem axis_budget_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    columnProduct g (doubledDepth g) * pairAxisBudget g ∣ ∏ r, pairContent g r := by
  classical
  have hline : (∏ r, ∏ j, ∏ p ∈ columnPrimes g j, incidenceFactor g r j p) =
      columnProduct g (doubledDepth g) := by
    rw [Finset.prod_comm, columnProduct]
    apply Finset.prod_congr rfl
    intro j _
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro p _
    rw [Fin.prod_univ_three, doubledDepth, ← sum_pairDepth]
    simp only [Nat.mul_add, pow_add]
    rfl
  rw [← hline, pairAxisBudget, ← Finset.prod_mul_distrib]
  apply Finset.prod_dvd_prod_of_dvd
  intro r _
  rw [pairContent, ← Finset.prod_mul_distrib]
  apply Finset.prod_dvd_prod_of_dvd
  intro j _
  rw [← Finset.prod_union (pair_line_disjoint hg r j)]
  apply Finset.prod_dvd_prod_of_subset
  exact Finset.union_subset (columnPrimes_subset_pairPrimes hg r j) (Finset.filter_subset _ _)

private theorem joint_budget_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    lineProduct g doubledDepth * pairBudget g ∣ incidenceProduct g := by
  unfold lineProduct pairBudget incidenceProduct
  rw [mul_mul_mul_comm]
  exact mul_dvd_mul (axis_budget_dvd hg) (axis_budget_dvd (AxialSearch.transpose_grid hg))

/-- The two actual factors share the same incidence budget. -/
theorem extracted_le_incidence {g : Grid ℤ} (hg : SortedRootGrid g) :
    extracted g ≤ incidenceProduct g := by
  have hp (p : ℕ) : 0 ≤ actual g p := by unfold actual; positivity
  have prod_pos : 0 < pairBudget g := by
    unfold pairBudget pairAxisBudget
    exact mul_pos
      (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun p h =>
        pow_pos (by exact_mod_cast ((mem_eligiblePairPrimes hg _ _ p).mp h).1.pos) _)
      (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun p h =>
        pow_pos (by exact_mod_cast ((mem_eligiblePairPrimes (AxialSearch.transpose_grid hg) _ _ p).mp h).1.pos) _)
  have incPos : 0 < incidenceProduct g := by
    have axis {f : Grid ℤ} (hf : SortedRootGrid f) : 0 < ∏ r, pairContent f r := by
      unfold pairContent
      exact Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun p h =>
        pow_pos (by exact_mod_cast ((mem_pairPrimes hf _ _ p).mp h).1.pos) _
    exact mul_pos (axis hg) (axis (AxialSearch.transpose_grid hg))
  have interPos : 1 ≤ ∏ p ∈ WholeSquareLineResidual.linePrimes g ∩ pairSupport g, actual g p := by
    apply Finset.one_le_prod
    intro p h
    exact one_le_pow₀ (by exact_mod_cast (pair_support_prime hg (Finset.mem_inter.mp h).2).one_lt.le)
  calc
    extracted g ≤ extracted g *
      (∏ p ∈ WholeSquareLineResidual.linePrimes g ∩ pairSupport g, actual g p) :=
      le_mul_of_one_le_right (extracted_pos hg).le interPos
    _ = WholeSquareLineResidual.linePart g * ∏ p ∈ pairSupport g, actual g p :=
      Finset.prod_union_inter
    _ ≤ lineProduct g doubledDepth * pairBudget g :=
      mul_le_mul (WholeSquareLineResidual.line_le_budget hg)
        (Int.le_of_dvd prod_pos (actual_pair_dvd hg))
        (Finset.prod_nonneg fun p _ => hp p)
        ((WholeSquareLineResidual.linePart_pos g).le.trans (WholeSquareLineResidual.line_le_budget hg))
    _ ≤ incidenceProduct g := Int.le_of_dvd incPos (joint_budget_dvd hg)

theorem extracted_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    (extracted g)^14 < (minGap g)^49 :=
  (pow_le_pow_left₀ (extracted_pos hg).le (extracted_le_incidence hg) 14).trans_lt
    (incidence_height hg)

theorem extracted_height_sharp {g : Grid ℤ} (hg : SortedRootGrid g) :
    (extracted g)^42 < (minGap g)^143 :=
  (pow_le_pow_left₀ (extracted_pos hg).le (extracted_le_incidence hg) 42).trans_lt
    (incidence_height_sharp hg)

/-- The prime powers left over obey the complementary lower bound. -/
theorem remaining_lower {g : Grid ℤ} (hg : SortedRootGrid g) :
    (2 : ℤ)^308 * (minGap g)^243 < (remaining g)^126 := by
  let H := minGap g
  let L := extracted g
  let W := remaining g
  have hp : 0 < H := minGap_pos hg
  have lp : 0 < L := extracted_pos hg
  have wp : 0 < W := by
    have h := residual_pos hg
    rw [← factor hg] at h
    exact pos_of_mul_pos_right h lp.le
  have lower := pow_lt_pow_left₀ (minimum_lower hg)
    (mul_nonneg (by decide : (0 : ℤ) ≤ 2^22) (pow_nonneg hp.le 48)) (by decide : 14 ≠ 0)
  rw [← factor hg] at lower
  have first : (2:ℤ)^308*H^672 < L^126*W^126 := by
    simpa only [mul_pow, ← pow_mul] using lower
  have second : L^126 < H^429 := by
    simpa only [← pow_mul] using
      pow_lt_pow_left₀ (extracted_height_sharp hg) (pow_nonneg lp.le 42) (by decide : 3 ≠ 0)
  have h := first.trans (mul_lt_mul_of_pos_right second (pow_pos wp 126))
  apply lt_of_mul_lt_mul_right (a := H^429) _ (pow_nonneg hp.le 429)
  calc
    (2^308*H^243)*H^429 = (2:ℤ)^308*H^672 := by
      change ((2:ℤ)^308*H^243)*H^429 = 2^308*H^(243+429)
      rw [pow_add, mul_assoc]
    _ < H^429*W^126 := h
    _ = W^126*H^429 := mul_comm _ _

theorem remaining_lower_eighteen {g : Grid ℤ} (hg : SortedRootGrid g) :
    (2 : ℤ)^44 * (minGap g)^34 < (remaining g)^18 := by
  let H := minGap g
  have hp : 0 < H := minGap_pos hg
  have wp : 0 < remaining g := by
    have h := residual_pos hg
    rw [← factor hg] at h
    exact pos_of_mul_pos_right h (extracted_pos hg).le
  apply (pow_lt_pow_iff_left₀ (mul_nonneg (by decide) (pow_nonneg hp.le 34))
    (pow_nonneg wp.le 18) (by decide : 7 ≠ 0)).mp
  calc
    ((2:ℤ)^44*H^34)^7 = (2:ℤ)^308*H^238 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ (2:ℤ)^308*H^243 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega : 1 ≤ H) (by decide)) (by decide)
    _ < (remaining g)^126 := remaining_lower hg
    _ = ((remaining g)^18)^7 := by rw [← pow_mul]

#print axioms mem_eligiblePairPrimes
#print axioms column_pair_mem
#print axioms extracted_dvd
#print axioms factor
#print axioms remaining_avoids
#print axioms extracted_le_incidence
#print axioms extracted_height
#print axioms extracted_height_sharp
#print axioms remaining_lower
#print axioms remaining_lower_eighteen

end OMA.SemiMagicCubes.WholeSquareCombinedPairResidual
