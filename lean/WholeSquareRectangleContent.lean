import NonunitGapDeterminant
import WholeSquarePairContentHeightIncidences

/-! The root-step and cube-gap budgets of one inert nonunit rectangle. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleContent

open ResearchClaims NonunitGapDeterminant
open WholeSquarePairContentHeight (pairRootSteps rootSteps)
open scoped BigOperators

/-- The labels are the row and column omitted by the four nonunit corners.
The four lateral entries are units. The entry at the two omitted labels is arbitrary. -/
structure Block (p : ℕ) (g : Grid ℤ) (q : Fin 3 × Fin 3) : Prop where
  inside : ∀ i j, i ≠ q.1 → j ≠ q.2 → (p : ℤ) ∣ g i j
  outsideRow : ∀ j, j ≠ q.2 → ¬ (p : ℤ) ∣ g q.1 j
  outsideCol : ∀ i, i ≠ q.1 → ¬ (p : ℤ) ∣ g i q.2

theorem Block.transpose {p : ℕ} {g : Grid ℤ} {q : Fin 3 × Fin 3} (h : Block p g q) :
    Block p (SixGaps.transpose g) q.swap :=
  ⟨fun i j hi hj => h.inside j i hj hi, h.outsideCol, h.outsideRow⟩

/-- Pair number in the order 01, 02, 12 after omitting the given label. -/
def blockPair (i : Fin 3) : Fin 3 := ![2,1,0] i

theorem blockPair_ne (i : Fin 3) :
    (indexPair (blockPair i)).1 ≠ i ∧ (indexPair (blockPair i)).2 ≠ i := by
  fin_cases i <;> decide

private theorem pair_order (r : Fin 3) : (indexPair r).1 < (indexPair r).2 := by
  fin_cases r <;> decide

/-- The prime order of the gcd of the two opposite-corner products. -/
def diagonalDepth (g : Grid ℤ) (q : Fin 3 × Fin 3) (p : ℕ) : ℕ :=
  let i := (indexPair (blockPair q.1)).1
  let k := (indexPair (blockPair q.1)).2
  let j := (indexPair (blockPair q.2)).1
  let l := (indexPair (blockPair q.2)).2
  min (rootVal p g i j + rootVal p g k l) (rootVal p g i l + rootVal p g k j)

def blockDepth (g : Grid ℤ) (q : Fin 3 × Fin 3) (p : ℕ) : ℕ :=
  let i := (indexPair (blockPair q.1)).1
  let k := (indexPair (blockPair q.1)).2
  let j := (indexPair (blockPair q.2)).1
  let l := (indexPair (blockPair q.2)).2
  min (min (rootVal p g i j) (rootVal p g i l)) (min (rootVal p g k j) (rootVal p g k l))

def exponent (g : Grid ℤ) (q : Fin 3 × Fin 3) (p : ℕ) : ℕ :=
  2 * diagonalDepth g q p + (blockDepth g q p - rootVal p g q.1 q.2)

private theorem step_nonzero {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    verticalStep g r j ≠ 0 :=
  (sub_pos.mpr (hg.2.2.2.1 j (pair_order r))).ne'

private theorem pair_prod (g : Grid ℤ) (r c : Fin 3) :
    pairRootSteps g r =
      verticalStep g r (indexPair (blockPair c)).1 *
      verticalStep g r (indexPair (blockPair c)).2 * verticalStep g r c := by
  change (∏ j, verticalStep g r j) = _
  rw [Fin.prod_univ_three]
  fin_cases c <;> dsimp [blockPair, indexPair] <;> ring

private theorem pair_nonzero {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    pairRootSteps g r ≠ 0 := by
  rw [pair_prod g r 2]
  exact mul_ne_zero (mul_ne_zero (step_nonzero hg r _) (step_nonzero hg r _)) (step_nonzero hg r 2)

private theorem pair_dvd_steps (g : Grid ℤ) (r : Fin 3) :
    pairRootSteps g r ∣ WholeSquareLineContentHeight.allRootSteps g := by
  rw [← show (∏ r, pairRootSteps g r) = WholeSquareLineContentHeight.allRootSteps g from
    Fin.prod_univ_three _]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)

variable {p : ℕ} [Fact p.Prime]

private theorem gap_ge {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2) (r j : Fin 3) :
    3 * min (rootVal p g (indexPair r).1 j) (rootVal p g (indexPair r).2 j) ≤
      padicValInt p (SixGaps.gap g r) := by
  have hn := (hg.2.2.2.1 j (pair_order r)).ne
  have a := min_le_diff (p := p) hn
  have b := row_diff_eq hi hg (pair_order r).ne j
  change _ ≤ rowGapVal p g (indexPair r).1 (indexPair r).2
  change min (rootVal p g (indexPair r).1 j) (rootVal p g (indexPair r).2 j) ≤
    padicValInt p (g (indexPair r).2 j - g (indexPair r).1 j) at a
  omega

private theorem pair_val {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2) (r c : Fin 3)
    (hu : ¬ (p : ℤ) ∣ g (indexPair r).1 c) :
    let i := (indexPair r).1
    let k := (indexPair r).2
    let j := (indexPair (blockPair c)).1
    let l := (indexPair (blockPair c)).2
    padicValInt p (pairRootSteps g r) +
      2 * (min (rootVal p g i j) (rootVal p g k j) +
           min (rootVal p g i l) (rootVal p g k l)) =
      3 * padicValInt p (SixGaps.gap g r) := by
  let j := (indexPair (blockPair c)).1
  let l := (indexPair (blockPair c)).2
  let d := verticalStep g r
  have eq (b : Fin 3) :
      padicValInt p (d b) +
        2 * min (rootVal p g (indexPair r).1 b) (rootVal p g (indexPair r).2 b) =
        padicValInt p (SixGaps.gap g r) :=
    row_diff_eq hi hg (pair_order r).ne b
  have hu0 : rootVal p g (indexPair r).1 c = 0 := padicValInt.eq_zero_of_not_dvd hu
  have ec := eq c
  rw [hu0, zero_min, mul_zero, add_zero] at ec
  have ej := eq j
  have el := eq l
  change padicValInt p (pairRootSteps g r) +
      2 * (min (rootVal p g (indexPair r).1 j) (rootVal p g (indexPair r).2 j) +
           min (rootVal p g (indexPair r).1 l) (rootVal p g (indexPair r).2 l)) =
      3 * padicValInt p (SixGaps.gap g r)
  rw [pair_prod g r c]
  change padicValInt p (d j * d l * d c) + _ = _
  rw [padicValInt.mul (mul_ne_zero (step_nonzero hg r j) (step_nonzero hg r l)) (step_nonzero hg r c),
    padicValInt.mul (step_nonzero hg r j) (step_nonzero hg r l)]
  dsimp only [d] at ej el ec
  omega

private theorem depth_budget (a b c d e f τ : ℕ)
    (ha : 3 * min a c ≤ e) (hb : 3 * min b d ≤ e)
    (hc : 3 * min a b ≤ f) (hd : 3 * min c d ≤ f) :
    let m := min (a+d) (b+c)
    let t := min (min a b) (min c d)
    let B := 2*m + (t - τ)
    6 * B ≤ 5 * (e+f) ∧
      2 * B + 2 * (min a c + min b d + min a b + min c d) ≤ 3 * (e+f) := by
  dsimp only
  have gap : 3 * min (a+d) (b+c) ≤ e+f := by omega
  have edges : min a c + min b d + min a b + min c d ≤ 2 * min (a+d) (b+c) := by omega
  have depth : 2 * min (min a b) (min c d) ≤ min (a+d) (b+c) := by omega
  constructor <;> omega

/-- The requested exponent fits in the same root-step product as the pair budget.
It also fits, at a different power, in the two selected cube gaps alone. -/
theorem local_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {q : Fin 3 × Fin 3} (h : Block p g q) :
    (p : ℤ)^(2 * exponent g q p) ∣ rootSteps g ∧
      (p : ℤ)^(6 * exponent g q p) ∣ (SixGaps.gapProduct g)^5 := by
  let T := SixGaps.transpose g
  have ht : SortedRootGrid T := AxialSearch.transpose_grid hg
  let r := blockPair q.1
  let s := blockPair q.2
  let i := (indexPair r).1
  let k := (indexPair r).2
  let j := (indexPair s).1
  let l := (indexPair s).2
  let a := rootVal p g i j
  let b := rootVal p g i l
  let c := rootVal p g k j
  let d := rootVal p g k l
  let e := padicValInt p (SixGaps.gap g r)
  let f := padicValInt p (SixGaps.gap T s)
  let B := exponent g q p
  have v₁ : 3 * min a c ≤ e := gap_ge hg hi r j
  have v₂ : 3 * min b d ≤ e := gap_ge hg hi r l
  have h₁ : 3 * min a b ≤ f := gap_ge ht hi s i
  have h₂ : 3 * min c d ≤ f := gap_ge ht hi s k
  have S₁ : padicValInt p (pairRootSteps g r) + 2 * (min a c + min b d) = 3*e :=
    pair_val hg hi r q.2 (h.outsideCol i (blockPair_ne q.1).1)
  have S₂ : padicValInt p (pairRootSteps T s) + 2 * (min a b + min c d) = 3*f :=
    pair_val ht hi s q.1 (h.outsideRow j (blockPair_ne q.2).1)
  have bounds : 6*B ≤ 5*(e+f) ∧
      2*B + 2*(min a c+min b d+min a b+min c d) ≤ 3*(e+f) :=
    depth_budget a b c d e f (rootVal p g q.1 q.2) v₁ v₂ h₁ h₂
  constructor
  · have le : 2*B ≤ padicValInt p (pairRootSteps g r) + padicValInt p (pairRootSteps T s) := by
      have := bounds.2
      omega
    have D := mul_dvd_mul (pair_dvd_steps g r) (pair_dvd_steps T s)
    rw [← padicValInt.mul (pair_nonzero hg r) (pair_nonzero ht s)] at le
    exact ((pow_dvd_pow _ le).trans (padicValInt_dvd _)).trans D
  · have D : SixGaps.gap g r * SixGaps.gap T s ∣ SixGaps.gapProduct g :=
      mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ s))
    have ge := (ResidualGapProduct.gap_pos hg r).1.ne'
    have gf := (ResidualGapProduct.gap_pos ht s).1.ne'
    have pd : (p : ℤ)^(e+f) ∣ SixGaps.gap g r * SixGaps.gap T s := by
      rw [show e+f = padicValInt p (SixGaps.gap g r * SixGaps.gap T s) from
        (padicValInt.mul ge gf).symm]
      exact padicValInt_dvd _
    have pp := pow_dvd_pow_of_dvd (pd.trans D) 5
    rw [← pow_mul, Nat.mul_comm (e+f) 5] at pp
    exact (pow_dvd_pow _ bounds.1).trans pp

#print axioms Block.transpose
#print axioms depth_budget
#print axioms local_dvd

end OMA.SemiMagicCubes.WholeSquareRectangleContent
