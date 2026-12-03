import WholeSquareLineContentHeight

/-! Height bounds using the root steps along the pair attaining the least cube gap. -/
namespace OMA.SemiMagicCubes.WholeSquarePairContentHeight

open ResearchClaims WholeSquareLineContentHeight
open WholeSquareMixedResidualHeight (minGap minGap_axial minGap_pos)
open scoped BigOperators

private theorem pair_order (r : Fin 3) : (indexPair r).1 < (indexPair r).2 := by
  fin_cases r <;> decide

def pairRootSteps (g : Grid ℤ) (r : Fin 3) : ℤ :=
  rootStepProduct g (indexPair r).1 (indexPair r).2

private theorem axis_prod (g : Grid ℤ) : (∏ r, pairRootSteps g r) = allRootSteps g :=
  Fin.prod_univ_three _

/-- The product of the eighteen axial differences of roots. -/
def rootSteps (g : Grid ℤ) : ℤ :=
  allRootSteps g * allRootSteps (SixGaps.transpose g)

private theorem pair_pos {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    0 < pairRootSteps g r := by
  unfold pairRootSteps rootStepProduct
  exact Finset.prod_pos fun j _ => sub_pos.mpr (hg.2.2.2.1 j (pair_order r))

private theorem pair_lt_height {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    pairRootSteps g r < (g 2 2)^3 := by
  calc
    pairRootSteps g r < ∏ _j : Fin 3, g 2 2 := by
      unfold pairRootSteps rootStepProduct
      apply Finset.prod_lt_prod_of_nonempty _ _ Finset.univ_nonempty
      · exact fun j _ => sub_pos.mpr (hg.2.2.2.1 j (pair_order r))
      · intro j _
        have hle : g (indexPair r).2 j ≤ g 2 2 :=
          ((hg.2.2.1 (indexPair r).2).monotone (show j ≤ 2 by omega)).trans
            ((hg.2.2.2.1 2).monotone (show (indexPair r).2 ≤ 2 by omega))
        exact (sub_lt_self _ (hg.2.1 (indexPair r).1 j)).trans_le hle
    _ = _ := by rw [Fin.prod_univ_three]; ring

private theorem step_cube_lt_gap {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    (verticalStep g r j)^3 < SixGaps.gap g r := by
  let i := (indexPair r).1
  let k := (indexPair r).2
  have order := hg.2.2.2.1 j (pair_order r)
  have x := hg.2.1 i j
  have y := x.trans order
  have h : (g k j - g i j)^3 < g k j^3 - g i j^3 := by
    nlinarith only [mul_pos (mul_pos x y) (sub_pos.mpr order)]
  change (g k j - g i j)^3 < g k 0^3 - g i 0^3
  linarith only [h, AxialSearch.rectangle hg i k j 0]

theorem pair_lt_cube_gap {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    pairRootSteps g r < SixGaps.gap g r := by
  apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).lt_iff_lt.mp
  change (∏ j, verticalStep g r j)^3 < _
  rw [← Finset.prod_pow]
  calc
    (∏ j, (verticalStep g r j)^3) < ∏ _j : Fin 3, SixGaps.gap g r :=
      Finset.prod_lt_prod_of_nonempty
        (fun j _ => pow_pos (sub_pos.mpr (hg.2.2.2.1 j (pair_order r))) 3)
        (fun j _ => step_cube_lt_gap hg r j) Finset.univ_nonempty
    _ = _ := by rw [Fin.prod_univ_three]; ring

private theorem axis_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < allRootSteps g := by
  rw [← axis_prod]
  exact Finset.prod_pos fun r _ => pair_pos hg r

private theorem axis_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    allRootSteps g < (g 2 2)^9 := by
  rw [← axis_prod]
  calc
    (∏ r, pairRootSteps g r) < ∏ _r : Fin 3, (g 2 2)^3 :=
      Finset.prod_lt_prod_of_nonempty (fun r _ => pair_pos hg r)
        (fun r _ => pair_lt_height hg r) Finset.univ_nonempty
    _ = _ := by rw [Fin.prod_univ_three]; ring

private theorem axis_gap_factor {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    ∃ t : ℤ, 0 < t ∧ t ≤ (g 2 2)^6 ∧ allRootSteps g = pairRootSteps g r * t := by
  refine ⟨∏ t ∈ Finset.univ.erase r, pairRootSteps g t, Finset.prod_pos fun t _ => pair_pos hg t, ?_, ?_⟩
  · calc
      _ ≤ ∏ _t ∈ Finset.univ.erase r, (g 2 2)^3 :=
        Finset.prod_le_prod (fun t _ => (pair_pos hg t).le) (fun t _ => (pair_lt_height hg t).le)
      _ = _ := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
          Fintype.card_fin, ← pow_mul]
  · rw [← axis_prod, Finset.mul_prod_erase Finset.univ (pairRootSteps g) (Finset.mem_univ r)]

private theorem axis_gap_height {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    allRootSteps g < SixGaps.gap g r * (g 2 2)^6 := by
  obtain ⟨t, other_pos, other_bound, eq⟩ := axis_gap_factor hg r
  rw [eq]
  have gap := pair_lt_cube_gap hg r
  exact mul_lt_mul_of_pos_right gap other_pos |>.trans_le
    (mul_le_mul_of_nonneg_left other_bound ((pair_pos hg r).trans gap).le)

private theorem minGap_index (g : Grid ℤ) :
    ∃ r : Fin 3, minGap g = SixGaps.gap g r ∨ minGap g = SixGaps.gap (SixGaps.transpose g) r := by
  have indexed : ∀ i k : Fin 3, i < k → ∃ r, indexPair r = (i,k) := by decide
  obtain ⟨i,k,hik,hgap⟩ := minGap_axial g
  obtain ⟨r, hr⟩ := indexed i k hik
  refine ⟨r, ?_⟩
  rcases hgap with hgap | hgap
  · exact Or.inr (by simpa only [SixGaps.gap, hr, SixGaps.transpose] using hgap)
  · exact Or.inl (by simpa only [SixGaps.gap, hr] using hgap)

theorem rootSteps_lt {g : Grid ℤ} (hg : SortedRootGrid g) :
    rootSteps g < minGap g * (g 2 2)^15 := by
  have ht := AxialSearch.transpose_grid hg
  have axis {f h : Grid ℤ} (hf : SortedRootGrid f) (hh : SortedRootGrid h)
      (eq : f 2 2 = h 2 2) (r : Fin 3) :
      allRootSteps f * allRootSteps h < SixGaps.gap f r * (f 2 2)^15 := by
    have b : allRootSteps h < (f 2 2)^9 := eq ▸ axis_height hh
    calc
      _ < (SixGaps.gap f r * (f 2 2)^6) * (f 2 2)^9 :=
        mul_lt_mul'' (axis_gap_height hf r) b (axis_pos hf).le (axis_pos hh).le
      _ = _ := by ring
  obtain ⟨r, he | he⟩ := minGap_index g
  · rw [he]
    exact axis hg ht rfl r
  · rw [he, rootSteps, mul_comm]
    exact axis ht hg rfl r

private theorem rootSteps_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < rootSteps g :=
  mul_pos (axis_pos hg) (axis_pos (AxialSearch.transpose_grid hg))

/-- Any nonnegative budget whose seventh power fits in the squared root-step product. -/
theorem height_of_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {L : ℤ} (hL : 0 ≤ L)
    (hd : L^7 ∣ (rootSteps g)^2) : L^14 < (minGap g)^49 := by
  have hp := rootSteps_pos hg
  have gap := WholeSquarePrimitiveFiniteness.fourth_lt_cube hg (minGap_axial g)
  have bound := Int.le_of_dvd (pow_pos hp 2) hd
  calc
    L^14 = (L^7)^2 := by rw [← pow_mul]
    _ ≤ ((rootSteps g)^2)^2 := pow_le_pow_left₀ (pow_nonneg hL 7) bound 2
    _ = (rootSteps g)^4 := by rw [← pow_mul]
    _ < (minGap g * (g 2 2)^15)^4 := pow_lt_pow_left₀ (rootSteps_lt hg) hp.le (by decide)
    _ = (minGap g)^4 * ((g 2 2)^4)^15 := by ring
    _ < (minGap g)^4 * ((minGap g)^3)^15 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ gap (pow_nonneg (hg.2.1 2 2).le 4) (by decide))
        (pow_pos (minGap_pos hg) 4)
    _ = _ := by ring

private theorem line_budget {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 ≤ lineProduct g doubledDepth ∧ (lineProduct g doubledDepth)^7 ∣ (rootSteps g)^2 := by
  let depth (f : Grid ℤ) (j : Fin 3) (p : ℕ) := 2 * leastDepth f j p + middleDepth f j p
  have base : (lineProduct g depth)^7 ∣ rootSteps g := by
    rw [lineProduct, mul_pow, rootSteps]
    exact mul_dvd_mul (column_all_dvd hg)
      (column_all_dvd (g := SixGaps.transpose g) (AxialSearch.transpose_grid hg))
  have eq : lineProduct g doubledDepth = (lineProduct g depth)^2 := by
    simp only [lineProduct, columnProduct, mul_pow, ← Finset.prod_pow, ← pow_mul]
    simp only [doubledDepth, depth, Nat.mul_comm 2]
  constructor
  · rw [eq]; exact sq_nonneg _
  · rw [eq, ← pow_mul]
    simpa only [← pow_mul] using pow_dvd_pow_of_dvd base 2

/-- The full-line budget, with exponent `2(2s+b)` for each prime. -/
theorem line_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    (lineProduct g doubledDepth)^14 < (minGap g)^49 :=
  height_of_dvd hg (line_budget hg).1 (line_budget hg).2

/-- The largest upper root of the chosen pair already has cube exceeding `Z²`. -/
private theorem far_step_cube_lt {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    (g 2 2)^4 * (verticalStep g r 2)^3 < (SixGaps.gap g r)^3 := by
  let i := (indexPair r).1
  let k := (indexPair r).2
  let d := verticalStep g r 2
  have x := hg.2.1 i 2
  have y := hg.2.1 k 2
  have dp : 0 < d := sub_pos.mpr (hg.2.2.2.1 2 (pair_order r))
  have top : (g 2 2)^2 < (g k 2)^3 := by
    have h := AxialSearch.square_lt_cube_gap (hg.2.1 2 0)
      (hg.2.2.1 2 (by decide : (0 : Fin 3) < 2))
    linarith only [h, AxialSearch.rectangle hg k 2 0 2, pow_pos (hg.2.1 k 0) 3]
  have below : d * (g k 2)^2 < SixGaps.gap g r := by
    have pos := mul_pos dp (add_pos (mul_pos y x) (pow_pos x 2))
    change 0 < (g k 2 - g i 2) * (g k 2 * g i 2 + (g i 2)^2) at pos
    change (g k 2 - g i 2) * (g k 2)^2 < (g k 0)^3 - (g i 0)^3
    nlinarith only [pos, AxialSearch.rectangle hg i k 2 0]
  have top2 : (g 2 2)^4 < (g k 2)^6 := by
    simpa only [← pow_mul] using
      pow_lt_pow_left₀ top (sq_nonneg (g 2 2)) (by decide : 2 ≠ 0)
  calc
    (g 2 2)^4 * d^3 < (g k 2)^6 * d^3 := mul_lt_mul_of_pos_right top2 (pow_pos dp 3)
    _ = (d * (g k 2)^2)^3 := by ring
    _ < _ := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)) below

private theorem pair_gap_cube {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    (g 2 2)^4 * (pairRootSteps g r)^3 < (SixGaps.gap g r)^5 := by
  let d := verticalStep g r
  have pos (j : Fin 3) : 0 < d j := sub_pos.mpr (hg.2.2.2.1 j (pair_order r))
  have h01 := mul_lt_mul'' (step_cube_lt_gap hg r 0) (step_cube_lt_gap hg r 1)
    (pow_nonneg (pos 0).le 3) (pow_nonneg (pos 1).le 3)
  calc
    (g 2 2)^4 * (pairRootSteps g r)^3 = (d 0^3 * d 1^3) * ((g 2 2)^4 * d 2^3) := by
      change (g 2 2)^4 * (∏ j, d j)^3 = _
      rw [Fin.prod_univ_three]
      ring
    _ < (SixGaps.gap g r * SixGaps.gap g r) * (SixGaps.gap g r)^3 :=
      mul_lt_mul'' h01 (far_step_cube_lt hg r)
        (mul_nonneg (pow_nonneg (pos 0).le _) (pow_nonneg (pos 1).le _))
        (mul_nonneg (pow_nonneg (hg.2.1 2 2).le _) (pow_nonneg (pos 2).le _))
    _ = _ := by ring

theorem rootSteps_cube_lt {g : Grid ℤ} (hg : SortedRootGrid g) :
    (rootSteps g)^3 < (minGap g)^5 * (g 2 2)^41 := by
  have ht := AxialSearch.transpose_grid hg
  have axis {f h : Grid ℤ} (hf : SortedRootGrid f) (hh : SortedRootGrid h)
      (eq : f 2 2 = h 2 2) (r : Fin 3) :
      (allRootSteps f * allRootSteps h)^3 < (SixGaps.gap f r)^5 * (f 2 2)^41 := by
    obtain ⟨t, tp, th, tf⟩ := axis_gap_factor hf r
    have hh9 : allRootSteps h < (f 2 2)^9 := eq ▸ axis_height hh
    have rest : t * allRootSteps h < (f 2 2)^15 := by
      calc
        _ ≤ (f 2 2)^6 * allRootSteps h := mul_le_mul_of_nonneg_right th (axis_pos hh).le
        _ < (f 2 2)^6 * (f 2 2)^9 := mul_lt_mul_of_pos_left hh9 (pow_pos (hf.2.1 2 2) 6)
        _ = _ := by ring
    have zp := pow_nonneg (hf.2.1 2 2).le 4
    have rp := mul_pos tp (axis_pos hh)
    apply lt_of_mul_lt_mul_left _ zp
    calc
      _ = ((f 2 2)^4 * (pairRootSteps f r)^3) * (t * allRootSteps h)^3 := by rw [tf]; ring
      _ < (SixGaps.gap f r)^5 * ((f 2 2)^15)^3 :=
        mul_lt_mul'' (pair_gap_cube hf r) (pow_lt_pow_left₀ rest rp.le (by decide))
          (mul_nonneg zp (pow_nonneg (pair_pos hf r).le 3)) (pow_nonneg rp.le 3)
      _ = _ := by ring
  obtain ⟨r, he | he⟩ := minGap_index g
  · rw [he]
    exact axis hg ht rfl r
  · rw [he, rootSteps, mul_comm]
    exact axis ht hg rfl r

theorem height_sharp_of_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {L : ℤ} (hL : 0 ≤ L)
    (hd : L^7 ∣ (rootSteps g)^2) : L^42 < (minGap g)^143 := by
  have hp := rootSteps_pos hg
  have gap := WholeSquarePrimitiveFiniteness.fourth_lt_cube hg (minGap_axial g)
  calc
    L^42 = (L^7)^6 := by rw [← pow_mul]
    _ ≤ ((rootSteps g)^2)^6 :=
      pow_le_pow_left₀ (pow_nonneg hL 7) (Int.le_of_dvd (pow_pos hp 2) hd) 6
    _ = ((rootSteps g)^3)^4 := by ring
    _ < ((minGap g)^5 * (g 2 2)^41)^4 :=
      pow_lt_pow_left₀ (rootSteps_cube_lt hg) (pow_nonneg hp.le 3) (by decide)
    _ = (minGap g)^20 * ((g 2 2)^4)^41 := by ring
    _ < (minGap g)^20 * ((minGap g)^3)^41 :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ gap (pow_nonneg (hg.2.1 2 2).le 4) (by decide))
        (pow_pos (minGap_pos hg) 20)
    _ = _ := by ring

theorem line_height_sharp {g : Grid ℤ} (hg : SortedRootGrid g) :
    (lineProduct g doubledDepth)^42 < (minGap g)^143 :=
  height_sharp_of_dvd hg (line_budget hg).1 (line_budget hg).2

#print axioms pair_lt_cube_gap
#print axioms rootSteps_lt
#print axioms height_of_dvd
#print axioms line_height
#print axioms rootSteps_cube_lt
#print axioms height_sharp_of_dvd
#print axioms line_height_sharp

end OMA.SemiMagicCubes.WholeSquarePairContentHeight
