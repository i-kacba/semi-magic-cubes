import WholeSquareJointRectangleResidual
import WholeSquareSplitCorner

/-! Integral certificates for a split unit prime with one colliding pair. -/
namespace OMA.SemiMagicCubes.WholeSquareSplitPhase

open ResearchClaims WholeSquareMixedVandermonde WholeSquareMixedResidualHeight
open WholeSquareJointResidual WholeSquareJointRectangleResidual
open WholeSquarePairContentHeight (pairRootSteps rootSteps)
open WholeSquareLineContentHeight (allRootSteps)
open MixedGapObstruction (quad)
open scoped BigOperators

def SingleRowCollision (p : ℕ) (g : Grid ℤ) (r : Fin 3) : Prop :=
  (p : ℤ) ∣ SixGaps.gap g r ∧
  (∀ s ≠ r, ¬ (p : ℤ) ∣ SixGaps.gap g s) ∧
  (∀ s, ¬ (p : ℤ) ∣ SixGaps.gap (SixGaps.transpose g) s)

def ratio (p : ℕ) [Fact p.Prime] (g : Grid ℤ) (r j : Fin 3) : ZMod p :=
  (g (indexPair r).2 j : ZMod p) / (g (indexPair r).1 j : ZMod p)

def rowNorm (g : Grid ℤ) (r j : Fin 3) : ℤ :=
  quad (g (indexPair r).1 j) (g (indexPair r).2 j)

def normProduct (g : Grid ℤ) (j : Fin 3) : ℤ := ∏ r, rowNorm g r j

def normDifferenceProduct (g : Grid ℤ) (j l : Fin 3) : ℤ :=
  ∏ r, (rowNorm g r l - rowNorm g r j)

/-- The product of the actual prime powers of `N` over the selected primes. -/
def selectedPart (N : ℤ) (S : Finset ℕ) : ℤ := ∏ p ∈ S, (p : ℤ)^padicValInt p N

private theorem pair_order (r : Fin 3) : (indexPair r).1 < (indexPair r).2 := by
  fin_cases r <;> decide

private theorem gap_at {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    SixGaps.gap g r = g (indexPair r).2 j^3 - g (indexPair r).1 j^3 := by
  unfold SixGaps.gap
  linarith only [AxialSearch.rectangle hg (indexPair r).1 (indexPair r).2 0 j]

private theorem gap_factor {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    SixGaps.gap g r = verticalStep g r j * rowNorm g r j := by
  rw [gap_at hg r j]
  unfold verticalStep rowNorm quad
  ring

private theorem one_gap_val {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    {r : Fin 3} (h : SingleRowCollision p g r) :
    padicValInt p (SixGaps.gapProduct g) = padicValInt p (SixGaps.gap g r) := by
  rw [ResidualGapProduct.val_gapProduct hg, Finset.sum_eq_single r]
  · simp only [fun s => padicValInt.eq_zero_of_not_dvd (h.2.2 s), Finset.sum_const_zero, add_zero]
  · intro s _ hs
    exact padicValInt.eq_zero_of_not_dvd (h.2.1 s hs)
  · simp

private theorem norm_pos {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    0 < rowNorm g r j := by
  have hx := hg.2.1 (indexPair r).1 j
  have hy := hg.2.1 (indexPair r).2 j
  unfold rowNorm quad
  positivity

theorem norm_strictMono {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    StrictMono (rowNorm g r) := by
  intro j l jl
  let i := (indexPair r).1
  let k := (indexPair r).2
  have x := hg.2.2.1 i jl
  have y := hg.2.2.1 k jl
  have xp := hg.2.1 i j
  have yp := hg.2.1 k j
  have xl := hg.2.1 i l
  have yl := hg.2.1 k l
  change quad (g i j) (g k j) < quad (g i l) (g k l)
  unfold quad
  nlinarith only [mul_pos (sub_pos.mpr x) (show 0 < g i l + g i j + g k l by positivity),
    mul_pos (sub_pos.mpr y) (show 0 < g k l + g k j + g i j by positivity)]

/-- The full gap power is in the quadratic factor on each nontrivial edge. -/
theorem gap_power_dvd_norm {p : ℕ} [hp : Fact p.Prime] {g : Grid ℤ}
    (hg : SortedRootGrid g) (r j : Fin 3) (hn : ¬ (p : ℤ) ∣ verticalStep g r j) :
    (p : ℤ)^padicValInt p (SixGaps.gap g r) ∣ rowNorm g r j := by
  have d : (p : ℤ)^padicValInt p (SixGaps.gap g r) ∣
      verticalStep g r j * rowNorm g r j := by
    rw [← gap_factor hg r j]
    exact padicValInt_dvd _
  have cop := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hn
  exact cop.pow_left.dvd_of_dvd_mul_left d

/-- A colliding unit pair with three distinct ratios has a trivial edge. -/
theorem distinct_has_trivial {p : ℕ} [Fact p.Prime] {g : Grid ℤ}
    (hg : SortedRootGrid g) (r : Fin 3) (hit : (p : ℤ) ∣ SixGaps.gap g r)
    (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j) (hd : Function.Injective (ratio p g r)) :
    ∃ j, (p : ℤ) ∣ verticalStep g r j := by
  let a := (indexPair r).1
  let b := (indexPair r).2
  let t := ratio p g r
  have nz (j : Fin 3) : (g a j : ZMod p) ≠ 0 :=
    fun h => hu a j ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have cube (j : Fin 3) : (t j)^3 = 1 := by
    have d := hit
    rw [gap_at hg r j] at d
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    push_cast at e
    have same := sub_eq_zero.mp e
    change (g b j : ZMod p)^3 = (g a j : ZMod p)^3 at same
    change ((g b j : ZMod p) / (g a j : ZMod p))^3 = 1
    rw [div_pow, same, div_self (pow_ne_zero _ (nz j))]
  by_contra! h
  have not_one (j : Fin 3) : t j ≠ 1 := by
    intro eq
    apply h j
    have eq' : (g b j : ZMod p) = (g a j : ZMod p) := by
      have e := (div_eq_iff (nz j)).mp eq
      simpa only [one_mul] using e
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp eq'.symm
  have root (j : Fin 3) : (t j)^2 + t j + 1 = 0 := by
    apply (mul_eq_zero.mp (show (t j - 1)*((t j)^2+t j+1) = 0 by
      linear_combination cube j)).resolve_left (sub_ne_zero.mpr (not_one j))
  have sum {j l : Fin 3} (hjl : j ≠ l) : t j + t l + 1 = 0 := by
    apply (mul_eq_zero.mp (show (t j - t l)*(t j+t l+1) = 0 by
      linear_combination root j - root l)).resolve_left (sub_ne_zero.mpr (hd.ne hjl))
  have h01 := sum (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := sum (show (0 : Fin 3) ≠ 2 by decide)
  exact (by decide : (1 : Fin 3) ≠ 2) (hd (by linear_combination h01 - h02))

/-- At the trivial unit edge the full power is an ordinary root difference. -/
theorem gap_power_dvd_step {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3)
    (hu : ¬ (p : ℤ) ∣ g (indexPair r).1 j) (h : (p : ℤ) ∣ verticalStep g r j) :
    (p : ℤ)^padicValInt p (SixGaps.gap g r) ∣ verticalStep g r j := by
  let x := g (indexPair r).1 j
  let y := g (indexPair r).2 j
  have same : (y : ZMod p) = (x : ZMod p) :=
    ((ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mpr h).symm
  have unit : (x : ZMod p) ≠ 0 := fun e => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  have three : (3 : ZMod p) ≠ 0 := by
    intro e
    have d : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast e)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp d)
  have norm_unit : ¬ (p : ℤ) ∣ rowNorm g r j := by
    intro d
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    change ((quad x y : ℤ) : ZMod p) = 0 at e
    unfold quad at e
    push_cast at e
    rw [same] at e
    apply mul_ne_zero three (pow_ne_zero 2 unit)
    linear_combination e
  have d : (p : ℤ)^padicValInt p (SixGaps.gap g r) ∣
      verticalStep g r j * rowNorm g r j := by
    rw [← gap_factor hg r j]
    exact padicValInt_dvd _
  have cop := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr norm_unit
  exact cop.pow_left.dvd_of_dvd_mul_right d

private theorem budget_dvd {g : Grid ℤ} (hg : SortedRootGrid g)
    {N : ℤ} (hN : N ∣ SixGaps.gapProduct g) (S : Finset ℕ) (F : Fin 3 → ℤ)
    (hp : ∀ p ∈ S, p.Prime) (hw : ∀ p ∈ S, ∃ r, SingleRowCollision p g r ∧
      (p : ℤ)^padicValInt p (SixGaps.gap g r) ∣ F r) :
    selectedPart N S ∣ ∏ r, F r := by
  apply DeterminantCredit.combine_primes _ hp
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  obtain ⟨r, hr, d⟩ := hw p h
  have le : padicValInt p N ≤ padicValInt p (SixGaps.gap g r) := by
    rw [← one_gap_val hg hr]
    exact ((padicValInt_dvd_iff _ _).mp ((padicValInt_dvd N).trans hN)).resolve_left
      (ResidualGapProduct.gapProduct_pos hg).ne'
  exact (pow_dvd_pow _ le).trans (d.trans (Finset.dvd_prod_of_mem F (Finset.mem_univ r)))

def NoTrivial (p : ℕ) (g : Grid ℤ) : Prop :=
  ∃ r, SingleRowCollision p g r ∧ ∀ j, ¬ (p : ℤ) ∣ verticalStep g r j

def ThreeDistinct (p : ℕ) [Fact p.Prime] (g : Grid ℤ) : Prop :=
  (∀ i j, ¬ (p : ℤ) ∣ g i j) ∧
    ∃ r, SingleRowCollision p g r ∧ Function.Injective (ratio p g r)

theorem no_trivial_aggregate {g : Grid ℤ} (hg : SortedRootGrid g)
    {N : ℤ} (hN : N ∣ SixGaps.gapProduct g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hc : ∀ p ∈ S, NoTrivial p g) (j l : Fin 3) :
    selectedPart N S ∣ normProduct g j ∧ selectedPart N S ∣ normDifferenceProduct g j l := by
  constructor
  · apply budget_dvd hg hN S _ hp
    intro p h
    let : Fact p.Prime := ⟨hp p h⟩
    obtain ⟨r, hr, hn⟩ := hc p h
    exact ⟨r, hr, gap_power_dvd_norm hg r j (hn j)⟩
  · apply budget_dvd hg hN S _ hp
    intro p h
    let : Fact p.Prime := ⟨hp p h⟩
    obtain ⟨r, hr, hn⟩ := hc p h
    exact ⟨r, hr, dvd_sub (gap_power_dvd_norm hg r l (hn l)) (gap_power_dvd_norm hg r j (hn j))⟩

theorem three_distinct_aggregate {g : Grid ℤ} (hg : SortedRootGrid g)
    {N : ℤ} (hN : N ∣ SixGaps.gapProduct g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hs : ∀ p ∈ S, p % 3 = 1)
    (hc : ∀ (p : ℕ) (h : p ∈ S), @ThreeDistinct p ⟨hp p h⟩ g) :
    selectedPart N S ∣ allRootSteps g := by
  rw [← show (∏ r, pairRootSteps g r) = allRootSteps g from Fin.prod_univ_three _]
  apply budget_dvd hg hN S _ hp
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  obtain ⟨hu, r, hr, hd⟩ := hc p h
  obtain ⟨j, hj⟩ := distinct_has_trivial hg r hr.1 hu hd
  have h3 : p ≠ 3 := by have := hs p h; omega
  refine ⟨r, hr, (gap_power_dvd_step h3 hg r j (hu _ _) hj).trans ?_⟩
  exact Finset.dvd_prod_of_mem (verticalStep g r) (Finset.mem_univ j)

/-- Take the common norm content at each pair before multiplying across pairs. -/
def normContent (g : Grid ℤ) (r : Fin 3) : ℤ :=
  Int.gcd (rowNorm g r 0) (Int.gcd (rowNorm g r 1) (rowNorm g r 2) : ℤ)

theorem no_trivial_content {g : Grid ℤ} (hg : SortedRootGrid g)
    {N : ℤ} (hN : N ∣ SixGaps.gapProduct g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hc : ∀ p ∈ S, NoTrivial p g) :
    selectedPart N S ∣ ∏ r, normContent g r := by
  apply budget_dvd hg hN S _ hp
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  obtain ⟨r, hr, hn⟩ := hc p h
  have d (j : Fin 3) := gap_power_dvd_norm hg r j (hn j)
  exact ⟨r, hr, Int.dvd_coe_gcd (d 0) (Int.dvd_coe_gcd (d 1) (d 2))⟩

/-- In the distinct pattern the ordinary step and both other norms carry
the same prime power. Take their gcd before multiplying across labels. -/
def distinctContent (g : Grid ℤ) (r j : Fin 3) : ℤ :=
  Int.gcd (verticalStep g r j) (Int.gcd (rowNorm g r (j+1)) (rowNorm g r (j+2)) : ℤ)

theorem three_distinct_content {g : Grid ℤ} (hg : SortedRootGrid g)
    {N : ℤ} (hN : N ∣ SixGaps.gapProduct g) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hs : ∀ p ∈ S, p % 3 = 1)
    (hc : ∀ (p : ℕ) (h : p ∈ S), @ThreeDistinct p ⟨hp p h⟩ g) :
    selectedPart N S ∣ ∏ r, ∏ j, distinctContent g r j := by
  apply budget_dvd hg hN S _ hp
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  obtain ⟨hu, r, hr, hd⟩ := hc p h
  obtain ⟨j, hj⟩ := distinct_has_trivial hg r hr.1 hu hd
  have h3 : p ≠ 3 := by have := hs p h; omega
  have trivial (l : Fin 3) (hl : (p : ℤ) ∣ verticalStep g r l) : ratio p g r l = 1 := by
    have nz : (g (indexPair r).1 l : ZMod p) ≠ 0 :=
      fun z => hu _ _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
    unfold ratio
    apply (div_eq_iff nz).2
    rw [one_mul]
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr hl).symm
  have unique (l : Fin 3) (hlj : l ≠ j) : ¬ (p : ℤ) ∣ verticalStep g r l :=
    fun hl => hlj (hd ((trivial l hl).trans (trivial j hj).symm))
  have n₁ : j+1 ≠ j := by fin_cases j <;> decide
  have n₂ : j+2 ≠ j := by fin_cases j <;> decide
  have d₀ := gap_power_dvd_step h3 hg r j (hu _ _) hj
  have d₁ := gap_power_dvd_norm hg r (j+1) (unique _ n₁)
  have d₂ := gap_power_dvd_norm hg r (j+2) (unique _ n₂)
  have d : (p : ℤ)^padicValInt p (SixGaps.gap g r) ∣ distinctContent g r j :=
    Int.dvd_coe_gcd d₀ (Int.dvd_coe_gcd d₁ d₂)
  exact ⟨r, hr, d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))⟩

theorem contents_pos {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < (∏ r, normContent g r) ∧ 0 < ∏ r, ∏ j, distinctContent g r j := by
  constructor
  · apply Finset.prod_pos
    intro r _
    unfold normContent
    exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (norm_pos hg r 0).ne'
  · apply Finset.prod_pos
    intro r _
    apply Finset.prod_pos
    intro j _
    unfold distinctContent
    have pos : 0 < verticalStep g r j := sub_pos.mpr (hg.2.2.2.1 j (pair_order r))
    exact_mod_cast Int.gcd_pos_of_ne_zero_left _ pos.ne'

theorem rectangleFree_dvd_gapProduct {g : Grid ℤ} (hg : SortedRootGrid g) :
    rectangleFree g ∣ SixGaps.gapProduct g := by
  have d : rectangleFree g ∣ beyond g := by
    rw [← factor_rectangle]
    exact dvd_mul_left _ _
  exact d.trans ((beyond_dvd_residual hg).trans
    (by rw [residual_factor]; exact dvd_mul_left _ _))

#print axioms norm_strictMono
#print axioms gap_power_dvd_norm
#print axioms distinct_has_trivial
#print axioms gap_power_dvd_step
#print axioms no_trivial_aggregate
#print axioms three_distinct_aggregate
#print axioms no_trivial_content
#print axioms three_distinct_content
#print axioms contents_pos
#print axioms rectangleFree_dvd_gapProduct

end OMA.SemiMagicCubes.WholeSquareSplitPhase
