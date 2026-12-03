import WitnessEightCubeCertificate

/-! Arithmetic for a shared six-gap regulator control. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialRegulatorControl

abbrev I := Fin 3

def pairs : I → I × I := ![(0, 1), (0, 2), (1, 2)]

def rowSlope : I → ℤ := ![0, 17, 47]
def colSlope : I → ℤ := ![0, 137, 383]

def slope (vertical : Bool) (k : I) : ℤ :=
  let axis := if vertical then rowSlope else colSlope
  axis (pairs k).2 - axis (pairs k).1

def width (k : I) : ℤ := (pairs k).2.val - (pairs k).1.val

theorem distinct_gap_zeros :
    ∀ x y : Bool × I, x ≠ y →
      width x.2 * slope y.1 y.2 ≠ width y.2 * slope x.1 x.2 := by
  decide +kernel

theorem largest_gap_slope :
    ∀ x : Bool × I, x ≠ (false, 1) → slope x.1 x.2 < slope false 1 := by
  decide +kernel

theorem distinct_cell_slopes :
    Function.Injective (fun c : I × I => rowSlope c.1 + colSlope c.2) := by
  decide +kernel

def value (M B G n : ℤ) (i j : I) : ℤ :=
  1 + B * ((i : ℕ) + (j : ℕ) : ℤ) + M * (G + rowSlope i + colSlope j) * n

theorem additive (M B G n : ℤ) (i j : I) :
    value M B G n i j + value M B G n 0 0 =
      value M B G n i 0 + value M B G n 0 j := by
  simp only [value, Fin.val_zero, Int.ofNat_zero]
  ring

theorem horizontal_gap (M B G n : ℤ) (i k : I) :
    value M B G n i (pairs k).2 - value M B G n i (pairs k).1 =
      B * width k + M * slope false k * n := by
  simp only [value, width, slope, Bool.false_eq_true, if_false]
  ring

theorem vertical_gap (M B G n : ℤ) (j k : I) :
    value M B G n (pairs k).2 j - value M B G n (pairs k).1 j =
      B * width k + M * slope true k * n := by
  simp only [value, width, slope, if_true]
  ring

/-- An evaluated common divisor divides the fixed determinant. -/
theorem affine_denominator {a b c d n m : ℤ} (hx : m ∣ a+b*n) (hy : m ∣ c+d*n) :
    m ∣ a*d-b*c := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  exact ⟨d*u-b*v, by linear_combination d*hu-b*hv⟩

/-- An affine condition with a unit slope has at most one residue per modulus. -/
theorem affine_residue {m a b x y : ℤ} (coprime : IsCoprime a m)
    (hx : m ∣ a*x+b) (hy : m ∣ a*y+b) : m ∣ x-y := by
  obtain ⟨u, v, huv⟩ := coprime
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  refine ⟨u*(s-t)+v*(x-y), ?_⟩
  linear_combination u*hs-u*ht-(x-y)*huv

theorem cube_tail_step {x : ℚ} (h : 5 ≤ x) :
    1/x^3 ≤ 1/(5*(x-1)) - 1/(5*x) := by
  have hp : 0 < x := by linarith
  have hprev : 0 < x-1 := by linarith
  have identity : 1/(5*(x-1)) - 1/(5*x) = 1/(5*x*(x-1)) := by
    field_simp [hp.ne', hprev.ne']
    ring
  rw [identity]
  apply one_div_le_one_div_of_le (by positivity)
  have size : 5*(x-1) ≤ x*x := by nlinarith [mul_nonneg (sub_nonneg.mpr h) hp.le]
  nlinarith only [mul_le_mul_of_nonneg_left size hp.le]

theorem cube_tail (N : ℕ) :
    ∑ i ∈ Finset.range N, 1/((i:ℚ)+5)^3 ≤ 1/20 - 1/(5*((N:ℚ)+4)) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hn : (0:ℚ) ≤ n := by positivity
      have h := cube_tail_step (x := (n:ℚ)+5) (by linarith)
      rw [show (n:ℚ)+5-1 = (n:ℚ)+4 by ring] at h
      rw [show (n:ℚ)+1+4 = (n:ℚ)+5 by ring]
      linarith only [ih, h]

abbrev Mark := Bool × I × I

def firstCell (x : Mark) : ℕ :=
  if x.1 then 3*(pairs x.2.1).1.val + x.2.2.val
  else 3*x.2.2.val + (pairs x.2.1).1.val

def lastCell (x : Mark) : ℕ :=
  if x.1 then 3*(pairs x.2.1).2.val + x.2.2.val
  else 3*x.2.2.val + (pairs x.2.1).2.val

def gapIndex (x : Mark) : ℕ := (if x.1 then 12 else 9) + x.2.1.val

def actsOn (k : Fin 15) (x : Mark) : Bool :=
  k.val == firstCell x || k.val == lastCell x || k.val == gapIndex x

/-- An automorphism rotating one radical can rotate the first mark and
fix the second. This includes pairs of marks of the same gap. -/
theorem private_character :
    ∀ x y : Mark, x ≠ y → ∃ k : Fin 15, actsOn k x = true ∧ actsOn k y = false := by
  decide +kernel

theorem diagonal_regulator (h : I → ℝ) :
    (Matrix.diagonal h).det = h 0 * h 1 * h 2 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_three]

/-- Diagonal height data can satisfy the short-vector floor in every
nonzero integral direction while attaining the Hadamard bound. -/
theorem diagonal_shortest {L : ℝ} (hL : 0 ≤ L) (h : I → ℝ)
    (floor : ∀ i, L ≤ h i) (n : I → ℤ) {j : I} (nonzero : n j ≠ 0) :
    L ≤ ∑ i, h i * (n i : ℝ)^2 := by
  have sq : (1:ℝ) ≤ (n j : ℝ)^2 := by
    have pos : 0 < (n j)^2 := sq_pos_of_ne_zero nonzero
    have int : 1 ≤ (n j)^2 := by omega
    exact_mod_cast int
  calc
    L = L*1 := by ring
    _ ≤ h j * (n j : ℝ)^2 := mul_le_mul (floor j) sq (by norm_num) (hL.trans (floor j))
    _ ≤ ∑ i, h i * (n i : ℝ)^2 :=
      Finset.single_le_sum
        (fun i _ => mul_nonneg (hL.trans (floor i)) (sq_nonneg (n i : ℝ)))
        (Finset.mem_univ j)

/-- A necessary condition for a power-order saving in a unit-diagonal
regulator is quantitative off-diagonal correlation. -/
theorem correlation_identity (u v w : ℝ) :
    1-u^2-v^2-w^2+2*u*v*w =
      (1-u^2)*(1-v^2)-(w-u*v)^2 := by ring

def lowerRoot : I → ℚ := ![59, 176, 699]
def upperRoot : I → ℚ := ![762, 765, 922]

def sampleValue : I → I → ℚ :=
  ![fun j => (lowerRoot j)^3,
    fun j => (lowerRoot j)^3 - 59^3 + (25002/247)^3,
    fun j => (upperRoot j)^3]

def sampleRoot : I → I → ℚ :=
  ![lowerRoot, ![25002/247, 45579/247, 0], upperRoot]

theorem sample_cube_free_gap : Squarefree (442245349 : ℕ) := by
  have f {a p : ℕ} (ha : Squarefree a) (hp : p.Prime) (cop : a.Coprime p) :
      Squarefree (a*p) := (Nat.squarefree_mul cop).mpr ⟨ha, hp.squarefree⟩
  have r₁ : Squarefree (7*13 : ℕ) :=
    f (by decide +kernel) (by decide) (by decide)
  have r₂ : Squarefree (7*13*19 : ℕ) :=
    f r₁ (by decide) (by simp only [Nat.coprime_mul_iff_left]; decide +kernel)
  have r₃ : Squarefree (7*13*19*31 : ℕ) :=
    f r₂ (by decide) (by simp only [Nat.coprime_mul_iff_left]; decide +kernel)
  have r₄ : Squarefree (7*13*19*31*37 : ℕ) :=
    f r₃ (by decide) (by simp only [Nat.coprime_mul_iff_left]; decide +kernel)
  change Squarefree (7*13*19*31*37*223 : ℕ)
  exact f r₄ (by norm_num) (by simp only [Nat.coprime_mul_iff_left]; decide +kernel)

theorem sample_eight_roots :
    (∀ i j, 0 < sampleValue i j) ∧
    (∀ i₁ j₁ i₂ j₂, (i₁,j₁) ≠ (i₂,j₂) → sampleValue i₁ j₁ ≠ sampleValue i₂ j₂) ∧
    (∀ i j, sampleValue i j+sampleValue 0 0 = sampleValue i 0+sampleValue 0 j) ∧
    (∀ i j, (i,j) ≠ (1,2) → sampleValue i j = (sampleRoot i j)^3) ∧
    (∀ j, (upperRoot j)^3 - (lowerRoot j)^3 = 442245349) ∧
    sampleValue 0 2 - sampleValue 0 0 < 442245349 ∧
    (∀ i j, i < j → ∀ k, sampleValue i k < sampleValue j k ∧
      sampleValue k i < sampleValue k j) := by
  decide +kernel

theorem sample_nonsecant :
    (lowerRoot 2-lowerRoot 1)*(upperRoot 1+lowerRoot 0) -
      (upperRoot 2-upperRoot 1)*(lowerRoot 1+upperRoot 0) = 283686 := by
  decide +kernel

theorem sample_missing_root : ¬ ∃ x : ℚ, sampleValue 1 2 = x^3 := by
  intro ⟨x, hx⟩
  have noncube := OMA.WitnessEightCubeCertificate.not_rat_cube_of_zmod
    (p:=31) (M:=5159157209838568) (by decide +kernel)
  refine noncube ⟨247*x, ?_⟩
  rw [mul_pow, ← hx]
  rw [show sampleValue 1 2 = (5159157209838568:ℚ)/(247:ℚ)^3 by decide +kernel]
  norm_num

end OMA.SemiMagicCubes.WholeSquareAxialRegulatorControl

open OMA.SemiMagicCubes.WholeSquareAxialRegulatorControl
#print axioms distinct_gap_zeros
#print axioms largest_gap_slope
#print axioms distinct_cell_slopes
#print axioms additive
#print axioms horizontal_gap
#print axioms vertical_gap
#print axioms affine_denominator
#print axioms affine_residue
#print axioms cube_tail_step
#print axioms cube_tail
#print axioms private_character
#print axioms diagonal_regulator
#print axioms diagonal_shortest
#print axioms correlation_identity
#print axioms sample_cube_free_gap
#print axioms sample_eight_roots
#print axioms sample_nonsecant
#print axioms sample_missing_root
