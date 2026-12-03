import WholeSquareMixedMinor
import WholeSquareAxialSecantActual
import AxialGapSearch
import CubeRectangle

/-! At most one reflected group secant per axis in an ordered full root grid. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialSecantCount

open ResearchClaims WholeSquareMixedMinor
open WholeSquareAxialHeightBridge (Point scaledMark scaled_mark_gap)
open WholeSquareAxialSecantActual (Pair Positive mark real)

def residual (g : Grid ℤ) (i k : Fin 3) : ℤ :=
  (g i 2-g i 1)*(g k 1+g i 0)-(g k 2-g k 1)*(g i 1+g k 0)

def marks (g : Grid ℤ) (i k j : Fin 3) : ℝ × ℝ := ((g i j : ℝ),(g k j : ℝ))

theorem residual_cast (g : Grid ℤ) (i k : Fin 3) :
    (residual g i k : ℝ) = WholeSquareAxialSecantLattice.secantPolynomial
        (marks g i k 0) (marks g i k 1) (marks g i k 2) := by
  simp [residual,marks,WholeSquareAxialSecantLattice.secantPolynomial]

private theorem grid_gap {g : Grid ℤ} (hg : SortedRootGrid g) (i k j : Fin 3) :
    g k j^3-g i j^3=g k 0^3-g i 0^3 := by
  linarith only [AxialSearch.rectangle hg i k 0 j]

/-- The actual point on the reduced twist, with the same denominator scale in all columns. -/
def gridMark {g : Grid ℤ} (hg : SortedRootGrid g) (i k : Fin 3)
    {d m : ℕ} (dp : 0<d) (mp : 0 < m)
    (gap : g k 0^3-g i 0^3=(d:ℤ)*(m:ℤ)^3) (j : Fin 3) : Point d :=
  scaledMark dp mp ((grid_gap hg i k j).trans gap)

/-- Signed unit relations of the actual scaled marks are detected by the integral
residual. No assumption on the rational denominators of the marks is needed. -/
theorem signed_on_grid {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k : Fin 3} (_ik : i < k) {d m : ℕ} (dp : 0<d) (mp : 0 < m)
    (gap : g k 0^3-g i 0^3=(d:ℤ)*(m:ℤ)^3) :
    let P := gridMark hg i k dp mp gap
    (P 0+P 1+P 2=0 ∨ P 0=P 1+P 2 ∨ P 1=P 0+P 2 ∨ P 2=P 0+P 1) ↔
      residual g i k=0 := by
  let pair (j : Fin 3) : Pair := ((g i j:ℚ)/m,(g k j:ℚ)/m)
  have dpQ : 0<(d:ℚ) := by exact_mod_cast dp
  have mpQ : 0<(m:ℚ) := by exact_mod_cast mp
  have prop (j : Fin 3) : Positive (d:ℚ) (pair j) :=
    ⟨div_pos (by exact_mod_cast hg.2.1 i j) mpQ,
      scaled_mark_gap mp ((grid_gap hg i k j).trans gap)⟩
  have inc {j l : Fin 3} (h : j<l) : (pair j).1<(pair l).1 := by
    have H : (g i j:ℚ)<g i l := by exact_mod_cast hg.2.2.1 i h
    exact div_lt_div_of_pos_right H mpQ
  have E : WholeSquareAxialSecantLattice.secantPolynomial
      (real (pair 0)) (real (pair 1)) (real (pair 2)) =
        (residual g i k:ℝ)/(m:ℝ)^2 := by
    have mpR : 0<(m:ℝ) := by exact_mod_cast mp
    unfold WholeSquareAxialSecantLattice.secantPolynomial real residual
    dsimp [pair]
    push_cast
    field_simp [mpR.ne']
    <;> ring
  have h := WholeSquareAxialSecantActual.signed_relation_iff_secant dpQ
    (prop 0) (prop 1) (prop 2) (inc (by decide)) (inc (by decide))
  rw [E] at h
  have mn : (m:ℝ) ≠ 0 := by positivity
  simpa [gridMark,mark,WholeSquareAxialHeightBridge.scaledMark,pair,mn] using h

private theorem incompatible {a b c d N M U V : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 ≤ d) (hu : 0 < U)
    (cross : b*c < a*d) (uv : U ≤ V) (mn : M ≤ N) :
    ¬ (b*U = a*N ∧ d*V = c*M) := by
  rintro ⟨eq₁,eq₂⟩
  have contra : a*c*N < a*c*M := calc
    a*c*N = (b*c)*U := by linear_combination -c*eq₁
    _ < a*d*U := mul_lt_mul_of_pos_right cross hu
    _ ≤ a*d*V := mul_le_mul_of_nonneg_left uv (mul_nonneg ha.le hd)
    _ = a*c*M := by linear_combination a*eq₂
  exact contra.not_ge (mul_le_mul_of_nonneg_left mn (mul_nonneg ha.le hc.le))

private def dropAt (g : Grid ℤ) (i k j l : Fin 3) : ℤ :=
  g i l + g k j - g i j - g k l

private theorem secant_iff (g : Grid ℤ) (i k : Fin 3) :
    residual g i k = 0 ↔
    dropAt g i k 1 2*(g i 1+g k 0)=dropAt g i k 0 1*(g i 2-g i 1) := by
  unfold residual dropAt
  constructor <;> intro h <;> linear_combination h

theorem row_exclusions {g : Grid ℤ} (hg : SortedRootGrid g) :
    ¬ (residual g 0 1 = 0 ∧ residual g 0 2 = 0) ∧
    ¬ (residual g 0 1 = 0 ∧ residual g 1 2 = 0) ∧
    ¬ (residual g 0 2 = 0 ∧ residual g 1 2 = 0) := by
  let A := dropAt g 0 1 0 1
  let B := dropAt g 0 1 1 2
  let C := dropAt g 1 2 0 1
  let D := dropAt g 1 2 1 2
  have positive (i k j l : Fin 3) (ik : i < k) (jl : j<l) : 0 < dropAt g i k j l := by
    exact mixed_difference_pos _ _ _ _ (hg.2.1 i j) (hg.2.2.1 i jl) (hg.2.2.2.1 j ik)
      (by linarith only [AxialSearch.rectangle hg i k j l])
  have ha : 0 < A := positive _ _ _ _ (by decide) (by decide)
  have hc : 0 < C := positive _ _ _ _ (by decide) (by decide)
  have hb : 0 < B := positive _ _ _ _ (by decide) (by decide)
  have hd : 0 < D := positive _ _ _ _ (by decide) (by decide)
  have cross : B*C < A*D := mixed_product_lt hg
  have sum₀ : dropAt g 0 2 0 1 = A+C := by dsimp [dropAt,A,C]; ring
  have sum₁ : dropAt g 0 2 1 2 = B+D := by dsimp [dropAt,B,D]; ring
  simp only [secant_iff, sum₀, sum₁]
  change ¬ (B*_ = A*_ ∧ (B+D)*_ = (A+C)*_) ∧
      ¬ (B*_ = A*_ ∧ D*_ = C*_) ∧ ¬ ((B+D)*_ = (A+C)*_ ∧ D*_ = C*_)
  have step : g 1 2-g 1 1 ≤ g 0 2-g 0 1 := by dsimp [B,dropAt] at hb; omega
  have p := hg.2.1
  have u₁ := hg.2.2.2.1 0 (show (1:Fin 3)<2 by decide)
  have u₂ := hg.2.2.2.1 1 (show (0:Fin 3)<1 by decide)
  refine ⟨incompatible ha (add_pos ha hc) (add_pos hb hd).le (add_pos (p _ _) (p _ _))
    (by nlinarith only [cross]) (by linarith only [u₁]) le_rfl, ?_, ?_⟩
  · exact incompatible ha hc hd.le (add_pos (p _ _) (p _ _)) cross (by linarith only [u₁,u₂]) step
  · exact incompatible (add_pos ha hc) hc hd.le (add_pos (p _ _) (p _ _))
      (by nlinarith only [cross]) (by linarith only [u₂]) step

def rowResiduals (g : Grid ℤ) : Fin 3 → ℤ :=
  ![residual g 0 1,residual g 0 2,residual g 1 2]

def countAxis (g : Grid ℤ) : ℕ := ((Finset.univ : Finset (Fin 3)).filter
  (fun i => rowResiduals g i=0)).card

private theorem only_one (b : Fin 3 → Bool)
    (h : ¬ (b 0 = true ∧ b 1 = true) ∧ ¬ (b 0 = true ∧ b 2 = true) ∧
       ¬ (b 1 = true ∧ b 2 = true)) :
    ((Finset.univ : Finset (Fin 3)).filter (fun i => b i = true)).card ≤ 1 := by
  revert b
  decide +kernel

theorem one_per_axis {g : Grid ℤ} (hg : SortedRootGrid g) : countAxis g ≤ 1 := by
  simpa only [countAxis,decide_eq_true_eq] using
    only_one (fun i => decide (rowResiduals g i = 0)) (by
      simp only [decide_eq_true_eq]
      exact row_exclusions hg)

theorem at_most_two {g : Grid ℤ} (hg : SortedRootGrid g) :
    countAxis g + countAxis (fun i j => g j i) ≤ 2 :=
  Nat.add_le_add (one_per_axis hg) (one_per_axis (AxialSearch.transpose_grid hg))

#print axioms residual_cast
#print axioms signed_on_grid
#print axioms row_exclusions
#print axioms one_per_axis
#print axioms at_most_two

end OMA.SemiMagicCubes.WholeSquareAxialSecantCount
