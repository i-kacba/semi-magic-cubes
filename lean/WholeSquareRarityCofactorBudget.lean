import WholeSquareBiaxialDescent
import WholeSquareCofactorContentSplit
import WholeSquareDeterminantPaid
import WholeSquareRarityLocal

/-! Exact critical-strip extraction from the determinant and gap payments. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityCofactorBudget

open ResearchClaims WholeSquareMixedMinor
open WholeSquareBiaxialDescent (Axis inPair onStrip strip_coprime content_square_dvd_det)
open WholeSquareOmittedGapAxis (axisContent axisPart axis_factor parts_coprime)
open WholeSquareCofactorContentSplit (G0 content_dvd_iff)
open WholeSquareUncreditedGap (Q_depth Q_pos primes)
open WholeSquareDoubleLineCofactorAspect (afterInert)
open WholeSquareTwoAgreementResidual (Eligible)
open WholeSquarePhasePartition (determinantProduct factorization_natAbs)
open WholeSquareGapRemainder (remainder)
open WholeSquareSplitPhase (selectedPart)
open SixGaps (gap gapProduct transpose)
open Finset
open scoped BigOperators

abbrev I := Fin 3

def rowCharge (c : Axis → ℤ) := ∏ r : I, c (.inl r)
def colCharge (c : Axis → ℤ) := ∏ r : I, c (.inr r)
def charge (c : Axis → ℤ) := rowCharge c * colCharge c

private theorem charge_eq (c : Axis → ℤ) : charge c = ∏ s : Axis, c s :=
  (Fintype.prod_sum_type _).symm

private theorem strip_cubes {g : Grid ℤ} {c : ℤ} {i j k l : I}
    (h : c ∣ g i j) (h' : c ∣ g k l) :
    c^3 ∣ g i j^3 - g k l^3 :=
  dvd_sub (pow_dvd_pow_of_dvd h 3) (pow_dvd_pow_of_dvd h' 3)

theorem row_gap_cube {g : Grid ℤ} {c : ℤ} {r : I}
    (divs : ∀ i j, inPair r i → c ∣ g i j) : c^3 ∣ gap g r :=
  strip_cubes (divs _ _ (Or.inr rfl)) (divs _ _ (Or.inl rfl))

/-- The same six-cell content divides all three gaps in the other direction cubically. -/
theorem other_axis_cubes {g : Grid ℤ} (hg : SortedRootGrid g) {c : ℤ} {r : I}
    (divs : ∀ i j, inPair r i → c ∣ g i j) (j : I) :
    c^3 ∣ gap (transpose g) j := by
  have E := AxialSearch.rectangle hg (indexPair r).1 0 (indexPair j).1 (indexPair j).2
  have eq : gap (transpose g) j =
      g (indexPair r).1 (indexPair j).2^3 - g (indexPair r).1 (indexPair j).1^3 := by
    change g 0 (indexPair j).2^3 - g 0 (indexPair j).1^3 = _
    linarith
  rw [eq]
  exact strip_cubes (divs _ _ (Or.inl rfl)) (divs _ _ (Or.inl rfl))

/-- No prime of a critical row strip belongs to the common content of its
own axis. This conclusion uses global primitive integrality. -/
theorem row_axis_coprime {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {c : ℤ} {r : I}
    (divs : ∀ i j, inPair r i → c ∣ g i j) : IsCoprime c (axisContent g) := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp pc pa
  let a := (indexPair r).1
  have p3 (j : I) : (p : ℤ) ∣ g a j ^ 3 :=
    dvd_pow (pc.trans (divs a j (Or.inl rfl))) (by decide)
  have gaps (i : I) : (p : ℤ) ∣ gap g i := by
    rw [← axis_factor g i]
    exact pa.mul_right _
  have row_diff (i : I) : (p : ℤ) ∣ g i 0^3 - g 0 0^3 := by
    fin_cases i
    · simp
    · exact gaps 0
    · exact gaps 1
  apply prim p hp
  intro i j
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
  have e : g i j^3 = (g i 0^3 - g 0 0^3) -
      (g a 0^3 - g 0 0^3) + g a j^3 := by
    linarith only [AxialSearch.rectangle hg a i 0 j]
  rw [e]
  exact dvd_add (dvd_sub (row_diff i) (row_diff a)) (p3 j)

private theorem transpose_twice (g : Grid ℤ) : transpose (transpose g) = g := rfl

theorem strip_avoids_common {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) :
    IsCoprime (charge c) (G0 g : ℤ) := by
  rw [charge_eq]
  apply IsCoprime.prod_left
  intro s _
  cases s with
  | inl r =>
    exact (row_axis_coprime hg prim (fun i j h => divs (.inl r) i j h)).of_isCoprime_of_dvd_right
      (Int.gcd_dvd_left _ _)
  | inr r =>
    exact (row_axis_coprime (AxialSearch.transpose_grid hg) (by
      intro p hp h; exact prim p hp fun i j => h j i)
      (fun i j h => divs (.inr r) j i h)).of_isCoprime_of_dvd_right (Int.gcd_dvd_right _ _)

/-- The two remaining determinants both pay at a strip, with a square in D
and one additional power in the mixed minor K. -/
private theorem row_minor_divisor {g : Grid ℤ} {c : ℤ} {r : I}
    (h : ∀ i j, inPair r i → c ∣ g i j) : c ∣ minor g := by
  have m0 (j : Fin 2) (ha : inPair r 0) (hb : inPair r 1) : c ∣ m g 0 j := by
    exact dvd_sub (dvd_sub (dvd_add (h 0 j.succ ha) (h 1 j.castSucc hb))
      (h 0 j.castSucc ha)) (h 1 j.succ hb)
  have m1 (j : Fin 2) (ha : inPair r 1) (hb : inPair r 2) : c ∣ m g 1 j := by
    exact dvd_sub (dvd_sub (dvd_add (h 1 j.succ ha) (h 2 j.castSucc hb))
      (h 1 j.castSucc ha)) (h 2 j.succ hb)
  have span (j : Fin 2) (ha : inPair r 0) (hb : inPair r 2) :
      c ∣ m g 0 j + m g 1 j := by
    rw [show m g 0 j + m g 1 j =
      g 0 j.succ + g 2 j.castSucc - g 0 j.castSucc - g 2 j.succ by
        unfold m
        change g 0 j.succ + g 1 j.castSucc - g 0 j.castSucc - g 1 j.succ +
          (g 1 j.succ + g 2 j.castSucc - g 1 j.castSucc - g 2 j.succ) = _
        ring]
    exact dvd_sub (dvd_sub (dvd_add (h 0 j.succ ha) (h 2 j.castSucc hb))
      (h 0 j.castSucc ha)) (h 2 j.succ hb)
  fin_cases r
  · exact dvd_sub ((m0 0 (by decide) (by decide)).mul_right _)
      ((m0 1 (by decide) (by decide)).mul_right _)
  · rw [show minor g = m g 0 0*(m g 0 1+m g 1 1) -
        m g 0 1*(m g 0 0+m g 1 0) by unfold minor; ring]
    exact dvd_sub ((span 1 (by decide) (by decide)).mul_left _)
      ((span 0 (by decide) (by decide)).mul_left _)
  · exact dvd_sub ((m1 1 (by decide) (by decide)).mul_left _)
      ((m1 0 (by decide) (by decide)).mul_left _)

theorem critical_minor_divisor {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) : charge c ∣ minor g := by
  rw [charge_eq]
  apply Fintype.prod_dvd_of_coprime (fun s t hn => strip_coprime hg prim divs hn)
  intro s
  cases s with
  | inl r => exact row_minor_divisor (fun i j h => divs (.inl r) i j h)
  | inr r =>
    rw [← WholeSquareRamifiedCofactor.minor_transpose g]
    exact row_minor_divisor (fun i j h => divs (.inr r) j i h)

theorem critical_det_divisor {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) :
    (charge c)^2 ∣ (Matrix.of g).det := by
  rw [charge_eq]
  exact content_square_dvd_det hg prim divs

/-- The opposite strip products divide the axis contents, with the cube
powers included before the three gap readings are multiplied. -/
theorem col_content_axis {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) : (colCharge c)^3 ∣ axisContent g := by
  unfold colCharge
  rw [← Finset.prod_pow]
  apply Fintype.prod_dvd_of_coprime
  · intro s t h
    exact (strip_coprime hg prim divs (fun e => h (Sum.inr.inj e))).pow
  · intro s
    apply Int.dvd_coe_gcd
    · have h := other_axis_cubes (g := transpose g) (AxialSearch.transpose_grid hg)
        (r := s) (c := c (.inr s)) (fun i j hi => divs (.inr s) j i hi) 0
      simpa only [transpose_twice] using h
    · have h := other_axis_cubes (g := transpose g) (AxialSearch.transpose_grid hg)
        (r := s) (c := c (.inr s)) (fun i j hi => divs (.inr s) j i hi) 2
      simpa only [transpose_twice] using h

private def swapCharge (c : Axis → ℤ) : Axis → ℤ := fun s => s.elim (fun i => c (.inr i)) (fun i => c (.inl i))

private theorem transpose_primitive {g : Grid ℤ} (prim : PrimitiveRoots.Primitive g) :
    PrimitiveRoots.Primitive (transpose g) :=
  fun p hp h => prim p hp fun i j => h j i

private theorem swap_divs {g : Grid ℤ} {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) :
    ∀ s i j, onStrip s i j → swapCharge c s ∣ transpose g i j := by
  intro s i j h
  cases s with
  | inl r => exact divs (.inr r) j i h
  | inr r => exact divs (.inl r) j i h

theorem row_content_axis {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) :
    (rowCharge c)^3 ∣ axisContent (transpose g) :=
  col_content_axis (AxialSearch.transpose_grid hg) (transpose_primitive prim) (swap_divs divs)

theorem row_part_divisor {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) (i : I) :
    (c (.inl i))^3 ∣ axisPart g i := by
  have div (j k : I) (h : inPair i j) := divs (.inl i) j k h
  have d := row_gap_cube div
  rw [← axis_factor g i] at d
  exact (row_axis_coprime hg prim div).pow_left.dvd_of_dvd_mul_left d

theorem col_part_divisor {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) (i : I) :
    (c (.inr i))^3 ∣ axisPart (transpose g) i :=
  row_part_divisor (AxialSearch.transpose_grid hg) (transpose_primitive prim) (swap_divs divs) i

def smallerVertical (g : Grid ℤ) (c : Axis → ℤ) :=
  axisContent g / (colCharge c)^3

def smallerHorizontal (g : Grid ℤ) (c : Axis → ℤ) :=
  axisContent (transpose g) / (rowCharge c)^3

def verticalPart (g : Grid ℤ) (c : Axis → ℤ) (i : I) :=
  axisPart g i / (c (.inl i))^3

def horizontalPart (g : Grid ℤ) (c : Axis → ℤ) (i : I) :=
  axisPart (transpose g) i / (c (.inr i))^3

def remainingGaps (g : Grid ℤ) (c : Axis → ℤ) :=
  (smallerVertical g c * smallerHorizontal g c)^3 *
    (∏ i : I, verticalPart g c i) * (∏ i : I, horizontalPart g c i)

theorem gap_factorization {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) :
    gapProduct g = (charge c)^12 * remainingGaps g c := by
  have V : axisContent g = (colCharge c)^3 * smallerVertical g c :=
    (Int.mul_ediv_cancel' (col_content_axis hg prim divs)).symm
  have H : axisContent (transpose g) = (rowCharge c)^3 * smallerHorizontal g c :=
    (Int.mul_ediv_cancel' (row_content_axis hg prim divs)).symm
  have vertical (i : I) : gap g i =
      ((colCharge c)^3 * smallerVertical g c) * ((c (.inl i))^3 * verticalPart g c i) := by
    rw [← V, show (c (.inl i))^3 * verticalPart g c i = axisPart g i from
      Int.mul_ediv_cancel' (row_part_divisor hg prim divs i), axis_factor]
  have horizontal (i : I) : gap (transpose g) i =
      ((rowCharge c)^3 * smallerHorizontal g c) * ((c (.inr i))^3 * horizontalPart g c i) := by
    rw [← H, show (c (.inr i))^3 * horizontalPart g c i = axisPart (transpose g) i from
      Int.mul_ediv_cancel' (col_part_divisor hg prim divs i), axis_factor]
  unfold gapProduct
  simp_rw [vertical, horizontal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow]
  unfold remainingGaps charge rowCharge colCharge
  ring

def reducedD (g : Grid ℤ) (c : Axis → ℤ) := (Matrix.of g).det / (charge c)^2
def reducedK (g : Grid ℤ) (c : Axis → ℤ) := minor g / charge c

theorem determinant_factorization {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) :
    determinantProduct g = (charge c)^3 * (reducedD g c * reducedK g c) := by
  have D : (charge c)^2 * reducedD g c = (Matrix.of g).det :=
    Int.mul_ediv_cancel' (critical_det_divisor hg prim divs)
  have K : charge c * reducedK g c = minor g :=
    Int.mul_ediv_cancel' (critical_minor_divisor hg prim divs)
  unfold determinantProduct
  rw [← D, ← K]
  ring

theorem determinant_height_budget {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) :
    4 * (charge c)^3 * (reducedD g c * reducedK g c) <
      WholeSquareQuarticCofactor.armProduct g := by
  have h := WholeSquareQuarticCofactor.determinant_bound hg
  rw [mul_comm (minor g) (Matrix.of g).det] at h
  change 4 * determinantProduct g < _ at h
  rw [determinant_factorization hg prim divs] at h
  simpa only [mul_assoc] using h

/-- After spending at most the cubic-height determinant content, a genuinely
unpaid factor still exceeds 4Z times the unused determinant numerator. -/
theorem clipped_height_floor {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) :
    4 * g 2 2 * WholeSquareDeterminantPaid.unused g <
      remainder (afterInert g S) ((charge c)^2) := by
  let U := remainder (afterInert g S) ((charge c)^2)
  have lastpos := hg.2.1 2 2
  have cap := WholeSquareQuarticCofactor.det_bound hg
  have allle (i j : I) : g i j ≤ g 2 2 :=
    ((hg.2.2.1 i).monotone (Fin.le_last j)).trans
      ((hg.2.2.2.1 2).monotone (Fin.le_last i))
  have detcap : (Matrix.of g).det ≤ (g 2 2)^3 := by
    apply cap.le.trans
    have H := (mul_le_mul (allle 1 1) (allle 1 2) (hg.2.1 1 2).le (hg.2.1 2 2).le)
    simpa [pow_three, mul_assoc] using
      mul_le_mul H (allle 2 1) (hg.2.1 2 1).le (by positivity : 0 ≤ g 2 2*g 2 2)
  have qpos := Q_pos hg S
  have up : 0 < U := WholeSquareOmittedGapNumerator.remainder_pos qpos
  have bd : (Int.gcd (afterInert g S) ((charge c)^2) : ℤ) ≤ (g 2 2)^3 :=
    (Int.le_of_dvd (RootDeterminant.det_pos_int hg)
      ((Int.gcd_dvd_right _ _).trans (critical_det_divisor hg prim divs))).trans detcap
  have eq : U * (Int.gcd (afterInert g S) ((charge c)^2) : ℤ) = afterInert g S :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  apply (lt_of_mul_lt_mul_right (a := (g 2 2)^3) _ (by positivity))
  calc
    _ = 4 * (g 2 2)^4 * WholeSquareDeterminantPaid.unused g := by ring
    _ < _ := WholeSquareDeterminantPaid.quartic_unused hg prim hs
    _ = _ := eq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left bd up.le

def transversalSum (g : Grid ℤ) := ∑ i : I, g i i ^ 3

private theorem row_avoids_sum {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {d : ℤ} {r : I}
    (divs : ∀ i j, inPair r i → d ∣ g i j) :
    IsCoprime d (transversalSum g) := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp hpd hsum
  have pp := Nat.prime_iff_prime_int.mp hp
  have d0 (i j : I) (hi : inPair r i) : (p : ℤ) ∣ g i j^3 :=
    dvd_pow (hpd.trans (divs i j hi)) (by decide)
  have diag (i : I) : (p : ℤ) ∣ g i i^3 := by
    by_cases h : inPair r i
    · exact d0 i i h
    · have cover : ∀ r i j : I, ¬ inPair r i → j ≠ i → inPair r j := by decide
      have rest : (p : ℤ) ∣ ∑ j ∈ (univ : Finset I).erase i, g j j^3 :=
        Finset.dvd_sum fun j hj => d0 j j (cover r i j h (mem_erase.mp hj).1)
      unfold transversalSum at hsum
      rw [← Finset.sum_erase_add _ _ (mem_univ i)] at hsum
      simpa only [add_sub_cancel_left] using dvd_sub hsum rest
  have col (i : I) : (p : ℤ) ∣ g 0 i^3 - g 0 0^3 := by
    have H (j : I) : (p : ℤ) ∣ gap (transpose g) j :=
      (dvd_pow_self _ (by decide : 3 ≠ 0)).trans
        ((pow_dvd_pow_of_dvd hpd 3).trans (other_axis_cubes hg divs j))
    fin_cases i
    · simp
    · exact H 0
    · exact H 1
  apply prim p hp
  intro i j
  apply pp.dvd_of_dvd_pow (n := 3)
  rw [show g i j^3 = g 0 j^3-g 0 0^3-(g 0 i^3-g 0 0^3)+g i i^3 by
    linarith only [AxialSearch.rectangle hg i 0 i j]]
  exact dvd_add (dvd_sub (col j) (col i)) (diag i)

theorem strips_avoid_sum {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) :
    IsCoprime (charge c) (transversalSum g) := by
  rw [charge_eq]
  apply IsCoprime.prod_left
  intro s _
  cases s with
  | inl r => exact row_avoids_sum hg prim (fun i j h => divs (.inl r) i j h)
  | inr r =>
    exact row_avoids_sum (g := transpose g) (AxialSearch.transpose_grid hg)
      (transpose_primitive prim) (fun i j h => divs (.inr r) j i h)

def projected (g : Grid ℤ) (S : Finset ℕ) (x : ℤ) :=
  selectedPart x (primes g S)

private theorem projected_pos (g : Grid ℤ) (S : Finset ℕ) (x : ℤ) :
    0 < projected g S x := by
  unfold projected selectedPart
  exact Finset.prod_pos fun p hp => pow_pos (Int.natCast_pos.mpr
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos) _

private theorem remainder_depth {a b : ℤ} (ha : 0 < a) (hb : b ≠ 0)
    (p : ℕ) [hp : Fact p.Prime] :
    padicValInt p (remainder a b) = padicValInt p a - padicValInt p b := by
  have e : remainder a b = ((a.natAbs / a.natAbs.gcd b.natAbs : ℕ) : ℤ) := by
    unfold remainder
    change a / (a.natAbs.gcd b.natAbs : ℤ) = _
    rw [← Int.natAbs_of_nonneg ha.le]
    norm_cast
  rw [e, padicValInt.of_nat, ← Nat.factorization_def _ hp.out,
    Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd (Int.natAbs_ne_zero.mpr ha.ne') (Int.natAbs_ne_zero.mpr hb),
    Finsupp.inf_apply, factorization_natAbs, factorization_natAbs]
  omega

private theorem eq_of_depth {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ (p : ℕ) [Fact p.Prime], padicValInt p a = padicValInt p b) : a = b := by
  have E : a.natAbs = b.natAbs := by
    apply Nat.factorization_inj (Int.natAbs_ne_zero.mpr ha.ne') (Int.natAbs_ne_zero.mpr hb.ne')
    ext p
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      rw [factorization_natAbs, factorization_natAbs, h p]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  exact (Int.natAbs_of_nonneg ha.le).symm.trans
    ((congrArg (fun x : ℕ => (x : ℤ)) E).trans (Int.natAbs_of_nonneg hb.le))

/-- Exact all-prime ratio. The strip-powered dividend has lost three
common powers, and every eligible or inert place is still screened. -/
theorem critical_cofactor {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) {c : Axis → ℤ}
    (cp : ∀ s, 0 < c s) (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) :
    afterInert g S = remainder (projected g S ((charge c)^9 * remainingGaps g c))
      (reducedD g c * reducedK g c) := by
  let T := charge c
  let Y := T^9 * remainingGaps g c
  let A := reducedD g c * reducedK g c
  have Tp : 0 < T := by
    unfold T
    rw [charge_eq]
    exact Finset.prod_pos fun i _ => cp i
  have gapEq : gapProduct g = T^3*Y := by
    rw [gap_factorization hg prim divs]
    dsimp [Y,T]
    ring
  have detEq : determinantProduct g = T^3*A := determinant_factorization hg prim divs
  have gp := ResidualGapProduct.gapProduct_pos hg
  have Yn : Y ≠ 0 := (mul_ne_zero_iff.mp (gapEq ▸ gp.ne')).2
  have An : A ≠ 0 := by
    have d : determinantProduct g ≠ 0 :=
      mul_ne_zero (RootDeterminant.det_pos_int hg).ne' (minor_pos_int hg).ne'
    rw [detEq] at d
    exact (mul_ne_zero_iff.mp d).2
  apply eq_of_depth (Q_pos hg S)
    (WholeSquareOmittedGapNumerator.remainder_pos (projected_pos g S Y))
  intro p hp
  rw [Q_depth hg hs, remainder_depth (projected_pos g S Y) An p]
  unfold projected
  have ps : ∀ q ∈ primes g S, q.Prime :=
    fun q h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  rw [WholeSquareUncreditedGap.selectedPart_depth (p := p) Y (primes g S) ps]
  have gdepth : padicValInt p (gapProduct g) = padicValInt p (T^3) + padicValInt p Y := by
    rw [gapEq, padicValInt.mul (pow_ne_zero _ Tp.ne') Yn]
  have ddepth : padicValInt p (determinantProduct g) = padicValInt p (T^3)+padicValInt p A := by
    rw [detEq, padicValInt.mul (pow_ne_zero _ Tp.ne') An]
  by_cases h : p ∈ (gapProduct g).natAbs.primeFactors
  · have eq : p ∈ primes g S ↔ p % 3 ≠ 2 ∧ p ∉ S := by simp [primes,h]
    rw [if_congr eq rfl rfl, gdepth, ddepth]
    split_ifs <;> omega
  · have eq : p ∉ primes g S := fun hs => h (mem_filter.mp hs).1
    have v0 : padicValInt p (gapProduct g) = 0 := by
      apply padicValInt.eq_zero_of_not_dvd
      intro hd
      exact h (Nat.mem_primeFactors.mpr ⟨hp.out, by
        simpa using Int.natAbs_dvd_natAbs.mpr hd, Int.natAbs_ne_zero.mpr gp.ne'⟩)
    rw [if_neg eq, v0]
    split_ifs <;> simp

/-- The selected strip-normalized dividend must fit the actual unpaid
factor times the existing archimedean determinant envelope. -/
theorem unpaid_product_budget {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) {c : Axis → ℤ}
    (cp : ∀ s, 0 < c s) (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) :
    4 * (charge c)^3 * projected g S ((charge c)^9 * remainingGaps g c) <
      afterInert g S * WholeSquareQuarticCofactor.armProduct g := by
  let T := charge c
  let F := projected g S (T^9 * remainingGaps g c)
  let A := reducedD g c * reducedK g c
  have Tp : 0 < T := by
    unfold T
    rw [charge_eq]
    exact Finset.prod_pos fun i _ => cp i
  have Ap : 0 < A := by
    have H : 0 < determinantProduct g :=
      mul_pos (RootDeterminant.det_pos_int hg) (minor_pos_int hg)
    rw [determinant_factorization hg prim divs] at H
    exact pos_of_mul_pos_right H (pow_nonneg Tp.le _)
  let C : ℤ := Int.gcd F A
  have Ca : C ≤ A := Int.le_of_dvd Ap (Int.gcd_dvd_right _ _)
  have f : afterInert g S * C = F := by
    rw [critical_cofactor hg prim hs cp divs]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  calc
    _ = afterInert g S * (4*T^3*C) := by change 4*T^3*F = _; rw [← f]; ring
    _ ≤ afterInert g S * (4*T^3*A) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Ca (by positivity)) (Q_pos hg S).le
    _ < _ := mul_lt_mul_of_pos_left (determinant_height_budget hg prim divs) (Q_pos hg S)

/-- The selected norm factors of an integer array pass through the projected
gcd quotient, requiring no hypothesis about the missing ninth cube. -/
theorem projected_survival (g : Grid ℤ) (S : Finset ℕ) {W : ℤ}
    (wp : 0 < W) (gn : gapProduct g ≠ 0) (dg : W ∣ gapProduct g)
    (keep : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W → p % 3 ≠ 2 ∧ p ∉ S)
    (cop : IsCoprime W (determinantProduct g)) :
    W ∣ remainder (projected g S (gapProduct g)) (determinantProduct g) := by
  let B := projected g S (gapProduct g)
  have bd : W ∣ B := by
    apply Int.natAbs_dvd_natAbs.mp
    apply (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr wp.ne')
      (Int.natAbs_ne_zero.mpr (projected_pos g S _).ne')).mp
    intro p
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      rw [factorization_natAbs, factorization_natAbs]
      by_cases Wp : (p : ℤ) ∣ W
      · have d : p ∈ (gapProduct g).natAbs.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, by
            simpa using Int.natAbs_dvd_natAbs.mpr (Wp.trans dg), Int.natAbs_ne_zero.mpr gn⟩
        have h : p ∈ primes g S := mem_filter.mpr ⟨d, keep p hp Wp⟩
        change _ ≤ padicValInt p (selectedPart (gapProduct g) (primes g S))
        have ps : ∀ q ∈ primes g S, q.Prime :=
          fun q h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
        rw [WholeSquareUncreditedGap.selectedPart_depth (p := p) _ _ ps, if_pos h]
        exact ((padicValInt_dvd_iff (p := p) _ _).mp ((padicValInt_dvd W).trans dg)).resolve_left gn
      · simp [padicValInt.eq_zero_of_not_dvd Wp]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  let C : ℤ := Int.gcd B (determinantProduct g)
  have bc : C * remainder B (determinantProduct g) = B :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have d : W ∣ C * remainder B (determinantProduct g) := bc.symm ▸ bd
  exact (cop.of_isCoprime_of_dvd_right (Int.gcd_dvd_right B _)).dvd_of_dvd_mul_left d

theorem norm_avoids_inert (p : ℕ) [hp : Fact p.Prime] {a b : ℤ}
    (dvd : (p : ℤ) ∣ a^2+a*b+b^2) (unit : ¬ (p : ℤ) ∣ a) : p % 3 ≠ 2 := by
  intro hi
  have H := WholeSquareRarityLocal.inert_cube_bijective p hi
  have N : (a : ZMod p)^2 + (a : ZMod p)*(b : ZMod p) + (b : ZMod p)^2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 dvd
  have eq : (a : ZMod p) = (b : ZMod p) := H.1 (by
    unfold WholeSquareRarityLocal.cube
    apply sub_eq_zero.mp
    calc
      _ = ((a : ZMod p)-(b : ZMod p)) *
          ((a : ZMod p)^2+(a : ZMod p)*(b : ZMod p)+(b : ZMod p)^2) := by ring
      _ = 0 := by rw [N, mul_zero])
  have nz : (a : ZMod p) ≠ 0 := fun h =>
    unit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  have three : (3 : ZMod p) ≠ 0 := by
    intro h
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp (by exact_mod_cast h)
    have e := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp (by exact_mod_cast d)
    omega
  have M : (3 : ZMod p) * (a : ZMod p)^2 = 0 := calc
    _ = (a : ZMod p)^2 + (a : ZMod p)*(a : ZMod p)+(a : ZMod p)^2 := by ring
    _ = 0 := by rwa [← eq] at N
  exact (mul_ne_zero three (pow_ne_zero _ nz)) M

def omitted (r : I) : I := ![2,1,0] r

private theorem row_owed_sum {g : Grid ℤ} {d : ℤ} {r : I}
    (divs : ∀ i j, inPair r i → d ∣ g i j) :
    d^3 ∣ transversalSum g - g (omitted r) (omitted r)^3 := by
  have E : transversalSum g - g (omitted r) (omitted r)^3 =
      g (indexPair r).1 (indexPair r).1^3 + g (indexPair r).2 (indexPair r).2^3 := by
    fin_cases r <;> simp [transversalSum, omitted, indexPair, Fin.sum_univ_three] <;> ring
  rw [E]
  exact dvd_add (pow_dvd_pow_of_dvd (divs _ _ (Or.inl rfl)) 3)
    (pow_dvd_pow_of_dvd (divs _ _ (Or.inr rfl)) 3)

/-- The two coprime strip assignments to a diagonal place give a cubic
divisor of an actual sum of two positive cubes. -/
theorem diagonal_charge {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) (r : I) :
    (c (.inl r) * c (.inr r))^3 ∣ transversalSum g - g (omitted r) (omitted r)^3 := by
  rw [mul_pow]
  apply (strip_coprime hg prim divs (by simp : (Sum.inl r : Axis) ≠ .inr r)).pow.mul_dvd
  · exact row_owed_sum (r := r) (fun i j h => divs (.inl r) i j h)
  · exact row_owed_sum (g := transpose g) (r := r) (fun i j h => divs (.inr r) j i h)

theorem weighted_vertical_triple {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) :
    let v (i : I) := (c (.inl i))^3 * verticalPart g c i
    Pairwise (fun i j => IsCoprime (v i) (v j)) ∧ v 1 = v 0 + v 2 := by
  have eq (i : I) : (c (.inl i))^3 * verticalPart g c i = axisPart g i :=
    Int.mul_ediv_cancel' (row_part_divisor hg prim divs i)
  simp only [eq]
  refine ⟨parts_coprime hg, ?_⟩
  have Ap : 0 < axisContent g := Int.natCast_pos.mpr
    (Int.gcd_pos_of_ne_zero_left _ (ResidualGapProduct.gap_pos hg 0).1.ne')
  apply mul_left_cancel₀ Ap.ne'
  rw [mul_add, axis_factor, axis_factor, axis_factor]
  simp [gap, indexPair]

private theorem projected_mul (g : Grid ℤ) (S : Finset ℕ) {x y : ℤ}
    (xn : x ≠ 0) (yn : y ≠ 0) :
    projected g S (x*y) = projected g S x * projected g S y := by
  unfold projected selectedPart
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p h
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1⟩
  rw [padicValInt.mul xn yn, pow_add]

private theorem projected_pow (g : Grid ℤ) (S : Finset ℕ) {x : ℤ} (xn : x ≠ 0)
    (n : ℕ) : projected g S (x^n) = (projected g S x)^n := by
  induction n with
  | zero => simp [projected, selectedPart]
  | succ n ih => rw [pow_succ, projected_mul g S (pow_ne_zero _ xn) xn, ih, pow_succ]

private theorem projected_dvd (g : Grid ℤ) (S : Finset ℕ) (x : ℤ) : projected g S x ∣ x := by
  unfold projected selectedPart
  apply DeterminantCredit.combine_primes _
    (fun p h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)
  exact fun _ _ => padicValInt_dvd _

/-- Strip powers discarded by the prime projection still charge the
archimedean determinant envelope of the retained dividend. -/
theorem dropped_strip_budget {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) {c : Axis → ℤ}
    (cp : ∀ s, 0 < c s) (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) :
    4 * (charge c / projected g S (charge c))^3 * projected g S (gapProduct g) <
      afterInert g S * WholeSquareQuarticCofactor.armProduct g := by
  let T := charge c
  let Y := T^9 * remainingGaps g c
  have Tp : 0 < T := by
    unfold T
    rw [charge_eq]
    exact Finset.prod_pos fun i _ => cp i
  have d : gapProduct g = T^3*Y := by
    rw [gap_factorization hg prim divs]
    dsimp [Y,T]
    ring
  have Yn : Y ≠ 0 := (mul_ne_zero_iff.mp
    (d ▸ (ResidualGapProduct.gapProduct_pos hg).ne')).2
  have P : projected g S (gapProduct g) = (projected g S T)^3 * projected g S Y := by
    rw [d, projected_mul g S (pow_ne_zero _ Tp.ne') Yn, projected_pow g S Tp.ne']
  have f : (T / projected g S T) * projected g S T = T :=
    Int.ediv_mul_cancel (projected_dvd g S T)
  calc
    _ = 4 * ((T / projected g S T) * projected g S T)^3 * projected g S Y := by rw [P]; ring
    _ = 4*T^3*projected g S Y := by rw [f]
    _ < _ := unpaid_product_budget hg prim hs cp divs

private theorem opposite_gaps_exclude_pair {g : Grid ℤ} {p : ℕ}
    (h : ∀ i, (p : ℤ) ∣ gap (transpose g) i) :
    ¬ (WholeSquareTwoAgreements.RowPattern g p ∨
       WholeSquareTwoAgreements.RowPattern (transpose g) p) := by
  rintro (⟨r, hr, hc, rest⟩ | ⟨r, hr, hc, rest⟩)
  · exact hc 0 (h 0)
  · obtain ⟨i, hi⟩ := (by decide : ∀ r : I, ∃ i : I, i ≠ r) r
    exact hr i hi (h i)

/-- The eligible single-gap screen never removes a critical strip. -/
theorem critical_avoids_eligible {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) {c : Axis → ℤ}
    (divs : ∀ s i j, onStrip s i j → c s ∣ g i j) {p : ℕ} (pS : p ∈ S) :
    ¬ (p : ℤ) ∣ charge c := by
  intro dp
  rw [charge_eq] at dp
  obtain ⟨s, _, ds⟩ := ((Nat.prime_iff_prime_int.mp (hs p pS).1).dvd_finsetProd_iff c).mp dp
  have pow (x : ℤ) (dx : (p : ℤ) ∣ x) : (p : ℤ) ∣ x^3 := dvd_pow dx (by decide)
  have pattern := (hs p pS).2.2
  cases s with
  | inl r =>
    exact opposite_gaps_exclude_pair (fun i => (pow _ ds).trans
      (other_axis_cubes hg (r := r) (fun j k h => divs (.inl r) j k h) i)) pattern
  | inr r =>
    have H (i : I) : (p : ℤ) ∣ gap (transpose (transpose g)) i :=
      (pow _ ds).trans (other_axis_cubes (g := transpose g) (AxialSearch.transpose_grid hg)
        (r := r) (fun j k h => divs (.inr r) k j h) i)
    exact opposite_gaps_exclude_pair (g := transpose g) H (by simpa only [transpose_twice, or_comm] using pattern)

#print axioms critical_avoids_eligible
#print axioms dropped_strip_budget
#print axioms diagonal_charge
#print axioms weighted_vertical_triple
#print axioms projected_survival
#print axioms norm_avoids_inert
#print axioms unpaid_product_budget
#print axioms strips_avoid_sum
#print axioms critical_cofactor
#print axioms strip_avoids_common
#print axioms critical_minor_divisor
#print axioms col_content_axis
#print axioms row_part_divisor
#print axioms gap_factorization
#print axioms determinant_factorization
#print axioms determinant_height_budget
#print axioms clipped_height_floor
end OMA.SemiMagicCubes.WholeSquareRarityCofactorBudget
