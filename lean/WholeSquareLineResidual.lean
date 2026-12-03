import WholeSquareLineContentHeight
import WholeSquareNonunitColumnLossBound

/-! The exact part of the mixed-minor residual supported on single nonunit lines. -/

namespace OMA.SemiMagicCubes.WholeSquareLineResidual

open ResearchClaims WholeSquareMixedMinor WholeSquareMixedVandermonde
open WholeSquareLineContentHeight WholeSquareMixedResidualHeight

def axisPrimes (g : Grid ℤ) : Finset ℕ := Finset.univ.biUnion (columnPrimes g)

def linePrimes (g : Grid ℤ) : Finset ℕ := axisPrimes g ∪ axisPrimes (SixGaps.transpose g)

def linePart (g : Grid ℤ) : ℤ :=
  ∏ p ∈ linePrimes g, (p : ℤ)^padicValInt p (residual g)

def remaining (g : Grid ℤ) : ℤ := residual g / linePart g

theorem residual_transpose (g : Grid ℤ) : residual (SixGaps.transpose g) = residual g := by
  have gap : SixGaps.gapProduct (SixGaps.transpose g) = SixGaps.gapProduct g := mul_comm _ _
  have mix : minor (SixGaps.transpose g) = minor g := by
    unfold minor m SixGaps.transpose
    ring
  simp only [WholeSquareMixedVandermonde.residual, captured, gap, mix]

private theorem axis_prime {g : Grid ℤ} {p : ℕ} (h : p ∈ axisPrimes g) : p.Prime := by
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hj).1

private theorem line_prime {g : Grid ℤ} {p : ℕ} (h : p ∈ linePrimes g) : p.Prime :=
  (Finset.mem_union.mp h).elim axis_prime axis_prime

theorem linePart_pos (g : Grid ℤ) : 0 < linePart g := by
  exact Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (line_prime hp).pos) _

theorem linePart_dvd (g : Grid ℤ) : linePart g ∣ residual g := by
  apply DeterminantCredit.combine_primes
  · exact fun _ hp => line_prime hp
  · intro p hp
    let : Fact p.Prime := ⟨line_prime hp⟩
    exact padicValInt_dvd _

theorem factor (g : Grid ℤ) : linePart g * remaining g = residual g := by
  rw [remaining, mul_comm, Int.ediv_mul_cancel (linePart_dvd g)]

private theorem axis_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∏ p ∈ axisPrimes g, (p : ℤ)^padicValInt p (residual g)) ≤
      columnProduct g (doubledDepth g) := by
  have disj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (columnPrimes g) := by
    intro j _ k _ hjk
    change Disjoint (columnPrimes g j) (columnPrimes g k)
    rw [Finset.disjoint_left]
    intro p hj hk
    exact ((mem_columnPrimes hg j p).mp hj).2.2.2 0 k (Ne.symm hjk)
      (((mem_columnPrimes hg k p).mp hk).2.2.1 0)
  rw [axisPrimes, Finset.prod_biUnion disj, columnProduct]
  apply Finset.prod_le_prod
  · intro j _
    exact Finset.prod_nonneg fun p _ => by positivity
  · intro j _
    apply Finset.prod_le_prod
    · intro p _; positivity
    · intro p h
      obtain ⟨hp, hi, inside, outside⟩ := (mem_columnPrimes hg j p).mp h
      let : Fact p.Prime := ⟨hp⟩
      apply pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le)
      apply WholeSquareNonunitColumnLossBound.residual_valuation_bound hi hg j
      intro i l
      constructor
      · intro hd
        by_contra hl
        exact outside i l hl hd
      · rintro rfl
        exact inside i

/-- Compare the exact single-line factor with the product of local valuation bounds. -/
theorem line_le_budget {g : Grid ℤ} (hg : SortedRootGrid g) :
    linePart g ≤ lineProduct g doubledDepth := by
  have disj : Disjoint (axisPrimes g) (axisPrimes (SixGaps.transpose g)) := by
    rw [Finset.disjoint_left]
    intro p hc hr
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hr
    exact Finset.disjoint_left.mp (column_row_disjoint hg j i) hj hi
  rw [linePart, linePrimes, Finset.prod_union disj, lineProduct]
  have ht := axis_height (g := SixGaps.transpose g) (AxialSearch.transpose_grid hg)
  rw [residual_transpose] at ht
  apply mul_le_mul (axis_height hg) ht
  · exact Finset.prod_nonneg fun p _ => by positivity
  · apply Finset.prod_nonneg
    intro j _
    exact Finset.prod_nonneg fun p _ => by positivity

/-- All inert prime powers whose nonunit roots occupy exactly one line, over both axes. -/
theorem line_height {g : Grid ℤ} (hg : SortedRootGrid g) : (linePart g)^7 < (minGap g)^27 :=
  (pow_le_pow_left₀ (linePart_pos g).le (line_le_budget hg) 7).trans_lt (doubled_height hg)

/-- The complementary prime powers must meet this lower bound on every integer grid. -/
theorem remaining_lower {g : Grid ℤ} (hg : SortedRootGrid g) :
    2^154*(minGap g)^93 < (remaining g)^63 := by
  let H := minGap g
  let L := linePart g
  let W := remaining g
  have hp : 0 < H := minGap_pos hg
  have lp : 0 < L := linePart_pos g
  have wp : 0 < W := by
    have := residual_pos hg
    rw [← factor g] at this
    exact pos_of_mul_pos_right this lp.le
  have lower := pow_lt_pow_left₀ (minimum_lower hg)
    (mul_nonneg (by decide : (0 : ℤ) ≤ 2^22) (pow_nonneg hp.le 48)) (by decide : 7 ≠ 0)
  have upper := pow_lt_pow_left₀ (line_height hg) (pow_nonneg lp.le 7) (by decide : 9 ≠ 0)
  have first : (2:ℤ)^154*H^336 < L^63*W^63 := by
    rw [← factor g] at lower
    simpa only [mul_pow, ← pow_mul] using lower
  have second : L^63 < H^243 := by simpa only [← pow_mul] using upper
  have endpt := first.trans (mul_lt_mul_of_pos_right second (pow_pos wp 63))
  apply lt_of_mul_lt_mul_right (a := H^243) _ (pow_nonneg hp.le 243)
  calc
    (2^154*H^93)*H^243 = (2:ℤ)^154*H^336 := by ring
    _ < H^243*W^63 := endpt
    _ = W^63*H^243 := mul_comm _ _

/-- A linear upper bound on the complementary part gives an explicit gap cutoff. -/
theorem gap_of_linear_cap {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (cap : remaining g ≤ C*minGap g) : 2^154*(minGap g)^30 < C^63 := by
  let H := minGap g
  have hp : 0 < H := minGap_pos hg
  have wp : 0 < remaining g := by
    have := residual_pos hg
    rw [← factor g] at this
    exact pos_of_mul_pos_right this (linePart_pos g).le
  have upper := pow_le_pow_left₀ wp.le cap 63
  rw [mul_pow] at upper
  apply lt_of_mul_lt_mul_right (a := H^63) _ (pow_nonneg hp.le 63)
  calc
    (2^154*H^30)*H^63 = (2:ℤ)^154*H^93 := by ring
    _ < (remaining g)^63 := remaining_lower hg
    _ ≤ C^63*H^63 := upper

/-- The quotient has no prime factor from a single nonunit line. -/
theorem remaining_avoids {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (h : p ∈ linePrimes g) :
    ¬ (p : ℤ) ∣ remaining g := by
  let : Fact p.Prime := ⟨line_prime h⟩
  intro hd
  let v := padicValInt p (residual g)
  have d : (p : ℤ)^v ∣ linePart g := Finset.dvd_prod_of_mem _ h
  have bad : (p : ℤ)^(v+1) ∣ residual g := by
    rw [pow_succ, ← factor g]
    exact mul_dvd_mul d hd
  have le : v+1 ≤ v := ((padicValInt_dvd_iff _ _).mp bad).resolve_left (residual_pos hg).ne'
  omega

/-- Every root is below the effective height cutoff supplied by the same uniform constant. -/
theorem height_of_linear_cap {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (cap : remaining g ≤ C*minGap g) : 2^154*(g 2 2)^40 < C^63 := by
  have h := WholeSquarePrimitiveFiniteness.fourth_lt_cube hg (minGap_axial g)
  have hp := pow_lt_pow_left₀ h (pow_nonneg (hg.2.1 2 2).le 4) (by decide : 10 ≠ 0)
  have powBound : (g 2 2)^40 < (minGap g)^30 := by simpa only [← pow_mul] using hp
  exact (mul_lt_mul_of_pos_left powBound (by decide : (0 : ℤ) < 2^154)).trans
    (gap_of_linear_cap hg cap)

#print axioms residual_transpose
#print axioms linePart_pos
#print axioms linePart_dvd
#print axioms factor
#print axioms line_le_budget
#print axioms line_height
#print axioms remaining_lower
#print axioms gap_of_linear_cap
#print axioms remaining_avoids
#print axioms height_of_linear_cap

end OMA.SemiMagicCubes.WholeSquareLineResidual
