import WholeSquareInertFourArms
import WholeSquareCombinedPairResidual

/-! Add the two-arm primes to the exact residual factor using the same incidence product. -/
namespace OMA.SemiMagicCubes.WholeSquareInertFourArms

open ResearchClaims WholeSquareMixedVandermonde WholeSquareLineContentHeight
open WholeSquareMixedResidualHeight WholeSquarePairContentHeight
open WholeSquareRamifiedNonunits (complementPair)

private def actual (g : Grid ℤ) (p : ℕ) : ℤ := (p : ℤ)^padicValInt p (residual g)

private theorem actual_transpose (g : Grid ℤ) (p : ℕ) :
    actual (SixGaps.transpose g) p = actual g p := by
  simp only [actual, WholeSquareLineResidual.residual_transpose]

private theorem incidence_dvd_content (g : Grid ℤ) {r j : Fin 3} {p : ℕ}
    (h : p ∈ pairPrimes g r j) :
    (p : ℤ)^(2*incidenceDepth g r j p) ∣ pairContent g r := by
  unfold pairContent
  refine (Finset.dvd_prod_of_mem (fun q : ℕ => (q : ℤ)^(2*incidenceDepth g r j q)) h).trans ?_
  exact Finset.dvd_prod_of_mem
    (fun l : Fin 3 => ∏ q ∈ pairPrimes g r l, (q : ℤ)^(2*incidenceDepth g r l q))
    (Finset.mem_univ j)

private theorem incidence_dvd_axis (g : Grid ℤ) {r j : Fin 3} {p : ℕ}
    (h : p ∈ pairPrimes g r j) :
    (p : ℤ)^(2*incidenceDepth g r j p) ∣ ∏ r, pairContent g r :=
  (incidence_dvd_content g h).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))

private theorem line_axis_credit {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (h : p ∈ WholeSquareLineResidual.axisPrimes g) :
    p.Prime ∧ actual g p ∣ ∏ r, pairContent g r := by
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
  obtain ⟨prime, hi, inside, outside⟩ := (mem_columnPrimes hg j p).mp hj
  let : Fact p.Prime := ⟨prime⟩
  have cap : padicValInt p (residual g) ≤ doubledDepth g j p := by
    apply WholeSquareNonunitColumnLossBound.residual_valuation_bound hi hg j
    intro i l
    constructor
    · intro hd
      by_contra hl
      exact outside i l hl hd
    · rintro rfl
      exact inside i
  have all : (∏ r : Fin 3, (p : ℤ)^(2*incidenceDepth g r j p)) ∣ ∏ r, pairContent g r := by
    apply Finset.prod_dvd_prod_of_dvd
    intro r _
    exact incidence_dvd_content g (columnPrimes_subset_pairPrimes hg r j hj)
  have grouped : (∏ r : Fin 3, (p : ℤ)^(2*incidenceDepth g r j p)) = (p : ℤ)^doubledDepth g j p := by
    rw [Fin.prod_univ_three, doubledDepth, ← sum_pairDepth]
    simp only [Nat.mul_add, pow_add]
    rfl
  rw [grouped] at all
  exact ⟨prime, (pow_dvd_pow _ cap).trans all⟩

private theorem pair_axis_credit {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (h : p ∈ WholeSquareCombinedPairResidual.pairAxisPrimes g) :
    p.Prime ∧ actual g p ∣ ∏ r, pairContent g r := by
  classical
  obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hr
  obtain ⟨prime, hi, a, b, hb, ha, layout⟩ :=
    (WholeSquareCombinedPairResidual.mem_eligiblePairPrimes hg r j p).mp hj
  let : Fact p.Prime := ⟨prime⟩
  have cap : padicValInt p (residual g) ≤ 2*incidenceDepth g r j p := by
    have e := WholeSquareNonunitPair.residual_valuation_bound hi hg layout
    unfold incidenceDepth pairDepth
    rcases ha with ha | ha
    · simpa only [ha, ← hb, Prod.fst, Prod.snd] using e
    · simpa only [ha, ← hb, Prod.fst, Prod.snd, min_comm] using e
  have incidence : p ∈ pairPrimes g r j := (Finset.mem_filter.mp hj).1
  exact ⟨prime, (pow_dvd_pow _ cap).trans (incidence_dvd_axis g incidence)⟩

private theorem old_support_credit {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (h : p ∈ WholeSquareCombinedPairResidual.extractedPrimes g) :
    p.Prime ∧ actual g p ∣ incidenceProduct g := by
  have left {p : ℕ} (h : p.Prime ∧ actual g p ∣ ∏ r, pairContent g r) :
      p.Prime ∧ actual g p ∣ incidenceProduct g :=
    ⟨h.1, dvd_mul_of_dvd_left h.2 _⟩
  have right {p : ℕ} (h : p.Prime ∧ actual (SixGaps.transpose g) p ∣
      ∏ r, pairContent (SixGaps.transpose g) r) :
      p.Prime ∧ actual g p ∣ incidenceProduct g := by
    rw [actual_transpose] at h
    exact ⟨h.1, dvd_mul_of_dvd_right h.2 _⟩
  have ht := AxialSearch.transpose_grid hg
  rcases Finset.mem_union.mp h with hl | hp
  · rcases Finset.mem_union.mp hl with ha | ha
    · exact left (line_axis_credit hg ha)
    · exact right (line_axis_credit (g := SixGaps.transpose g) ht ha)
  · rcases Finset.mem_union.mp hp with ha | ha
    · exact left (pair_axis_credit hg ha)
    · exact right (pair_axis_credit (g := SixGaps.transpose g) ht ha)

private theorem arm_credit {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (prime : p.Prime) (hi : p % 3 = 2) {r c : Fin 3} (h : Layout p g r c) :
    actual g p ∣ incidenceProduct g := by
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨h₁,h₂⟩ := arm_incidences hg prime hi h
  have v := residual_valuation_bound hg hi h
  refine (pow_dvd_pow _ v).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (incidence_dvd_axis g h₁) (incidence_dvd_axis (SixGaps.transpose g) h₂)

/-- Only primes with a nontrivial factor in the residual need to be added. -/
noncomputable def armsPrimes (g : Grid ℤ) : Finset ℕ := by
  classical
  exact (residual g).natAbs.primeFactors.filter fun p => p % 3 = 2 ∧ ∃ r c, Layout p g r c

theorem mem_armsPrimes {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) :
    p ∈ armsPrimes g ↔ p.Prime ∧ (p : ℤ) ∣ residual g ∧ p % 3 = 2 ∧ ∃ r c, Layout p g r c := by
  classical
  have nz : (residual g).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (residual_pos hg).ne'
  rw [armsPrimes, Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero nz]
  have e : p ∣ (residual g).natAbs ↔ (p : ℤ) ∣ residual g := by
    simpa using (Int.natAbs_dvd_natAbs (a := (p : ℤ)) (b := residual g))
  rw [e]
  tauto

noncomputable def extractedPrimes (g : Grid ℤ) : Finset ℕ :=
  WholeSquareCombinedPairResidual.extractedPrimes g ∪ armsPrimes g

noncomputable def extracted (g : Grid ℤ) : ℤ :=
  ∏ p ∈ extractedPrimes g, actual g p

noncomputable def remaining (g : Grid ℤ) : ℤ := residual g / extracted g

private theorem support_credit {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (h : p ∈ extractedPrimes g) : p.Prime ∧ actual g p ∣ incidenceProduct g := by
  rcases Finset.mem_union.mp h with h | h
  · exact old_support_credit hg h
  · obtain ⟨prime, _, hi, r, c, layout⟩ := (mem_armsPrimes hg p).mp h
    exact ⟨prime, arm_credit hg prime hi layout⟩

theorem old_factor_dvd (g : Grid ℤ) : WholeSquareCombinedPairResidual.extracted g ∣ extracted g :=
  Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left

theorem extracted_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < extracted g :=
  Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (support_credit hg hp).1.pos) _

theorem extracted_dvd {g : Grid ℤ} (hg : SortedRootGrid g) : extracted g ∣ residual g := by
  apply DeterminantCredit.combine_primes
  · exact fun _ hp => (support_credit hg hp).1
  · intro p hp
    let : Fact p.Prime := ⟨(support_credit hg hp).1⟩
    exact padicValInt_dvd _

theorem factor {g : Grid ℤ} (hg : SortedRootGrid g) : extracted g * remaining g = residual g := by
  rw [remaining, mul_comm, Int.ediv_mul_cancel (extracted_dvd hg)]

/-- Each selected prime is counted once in the exact factor, and its entire
power divides the shared incidence product. -/
theorem extracted_dvd_incidence {g : Grid ℤ} (hg : SortedRootGrid g) :
    extracted g ∣ incidenceProduct g := by
  apply DeterminantCredit.combine_primes
  · exact fun _ hp => (support_credit hg hp).1
  · exact fun _ hp => (support_credit hg hp).2

theorem extracted_le_incidence {g : Grid ℤ} (hg : SortedRootGrid g) :
    extracted g ≤ incidenceProduct g := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) : 0 < ∏ r, pairContent f r := by
    unfold pairContent
    exact Finset.prod_pos fun r _ => Finset.prod_pos fun j _ => Finset.prod_pos fun p h =>
      pow_pos (by exact_mod_cast ((mem_pairPrimes hf r j p).mp h).1.pos) _
  exact Int.le_of_dvd (mul_pos (axis hg) (axis (AxialSearch.transpose_grid hg))) (extracted_dvd_incidence hg)

theorem remaining_avoids {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (h : p ∈ extractedPrimes g) : ¬ (p : ℤ) ∣ remaining g := by
  let : Fact p.Prime := ⟨(support_credit hg h).1⟩
  intro hd
  let v := padicValInt p (residual g)
  have d : (p : ℤ)^v ∣ extracted g := Finset.dvd_prod_of_mem _ h
  have bad : (p : ℤ)^(v+1) ∣ residual g := by
    rw [pow_succ, ← factor hg]
    exact mul_dvd_mul d hd
  have le : v+1 ≤ v := ((padicValInt_dvd_iff _ _).mp bad).resolve_left (residual_pos hg).ne'
  omega

theorem remaining_avoids_arms {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (prime : p.Prime) (hi : p % 3 = 2) {r c : Fin 3} (layout : Layout p g r c) :
    ¬ (p : ℤ) ∣ remaining g := by
  intro h
  have hr : (p : ℤ) ∣ residual g := by
    rw [← factor hg]
    exact dvd_mul_of_dvd_right h _
  have mem : p ∈ armsPrimes g := (mem_armsPrimes hg p).mpr ⟨prime, hr, hi, r, c, layout⟩
  exact remaining_avoids hg (Finset.mem_union.mpr (Or.inr mem)) h

theorem extracted_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    (extracted g)^14 < (minGap g)^49 :=
  (pow_le_pow_left₀ (extracted_pos hg).le (extracted_le_incidence hg) 14).trans_lt
    (incidence_height hg)

theorem extracted_height_sharp {g : Grid ℤ} (hg : SortedRootGrid g) :
    (extracted g)^42 < (minGap g)^143 :=
  (pow_le_pow_left₀ (extracted_pos hg).le (extracted_le_incidence hg) 42).trans_lt
    (incidence_height_sharp hg)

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
      rw [pow_add,mul_assoc]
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

#print axioms mem_armsPrimes
#print axioms old_factor_dvd
#print axioms extracted_dvd
#print axioms factor
#print axioms extracted_dvd_incidence
#print axioms extracted_le_incidence
#print axioms remaining_avoids_arms
#print axioms extracted_height
#print axioms extracted_height_sharp
#print axioms remaining_lower
#print axioms remaining_lower_eighteen

end OMA.SemiMagicCubes.WholeSquareInertFourArms
