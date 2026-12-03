import WholeSquareAxialPolarization
import WholeSquareAxialDenominatorHeight
import WholeSquarePairSecantGram

/-! Spectral budgets for the actual rational marks. Packing and interlacing
enter the spectral theorem as explicit inequalities. -/
namespace OMA.SemiMagicCubes.WholeSquareEighteenSpectrum

open WholeSquareAxialHeightBridge
open WholeSquareAxialPolarization (pairing pairing_self)
open WholeSquareAxialRelationBudget (lower lower_pos canonical_ge_lower)
open ThreeRationalTranslates (CubeFree)
open scoped BigOperators

noncomputable def gram {I : Type*} {D : ℚ} (dn : D ≠ 0) (P : I → Point D)
    (i j : I) : ℝ := pairing dn (P i) (P j)

/-- An integral vector in a common-character block evaluates on the
Mordell--Weil group of the rational twist. -/
theorem integral_energy {I : Type*} [Fintype I] {D : ℚ} (dn : D ≠ 0)
    (P : I → Point D) (z : I → ℤ) :
    (∑ i, ∑ j, (z i : ℝ) * (z j : ℝ) * gram dn P i j) =
      ratioCanonical dn (∑ i, z i • P i) := by
  rw [← pairing_self dn (∑ i, z i • P i)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, zsmul_eq_mul]
  unfold gram
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [WholeSquareAxialPolarization.pairing_apply,
    WholeSquareAxialPolarization.pair_symm dn (P i) (P j), mul_assoc]

/-- Diagonal entries retain the actual content of the two integer roots. -/
theorem physical_diagonal {D : ℚ} (dn : D ≠ 0) {P : Point D} {x y : ℤ}
    (xp : 0 < x) (xy : x < y) (mark : Rep P x y) :
    let L := Real.log ((y : ℝ) / (Int.gcd x y : ℝ))
    L - Real.log 6/3 ≤ pairing dn P P ∧ pairing dn P P ≤ L + Real.log 3/3 := by
  have eq := WholeSquareAxialDenominatorHeight.pair_height_exact dn xp xy mark
  have yp : 0 < (y : ℝ) := by exact_mod_cast xp.trans xy
  have nz : (Int.gcd x y : ℝ) ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at eq
    exact yp.ne' eq.symm
  have h := (eq_div_iff nz).mpr eq
  simpa only [pairing_self, logH, h] using ratioCanonical_comparison dn P

/-- After character orthogonality the energy is the sum of energies of
rational combinations. One nonzero component already supplies its floor. -/
theorem rational_block_floor {C I : Type*} [Fintype C] [Fintype I]
    (d : C → ℕ) (d3 : ∀ c, 3 ≤ d c) (df : ∀ c, CubeFree (d c))
    (dn : ∀ c, (d c : ℚ) ≠ 0) (P : ∀ c, I → Point (d c : ℚ))
    (z : C → I → ℤ) (c₀ : C) (h : (∑ i, z c₀ i • P c₀ i) ≠ 0) :
    lower (d c₀) ≤
      ∑ c, ∑ i, ∑ j, (z c i : ℝ) * (z c j : ℝ) * gram (dn c) (P c) i j := by
  simp only [integral_energy]
  have floor (c : C) {R : Point (d c : ℚ)} (nz : R ≠ 0) :
      lower (d c) ≤ ratioCanonical (dn c) R :=
    canonical_ge_lower (d3 c) (by decide : 0 < (1 : ℕ)) (df c) (by simp) (dn c) nz
  have nonneg (c : C) : 0 ≤ ratioCanonical (dn c) (∑ i, z c i • P c i) := by
    by_cases zero : (∑ i, z c i • P c i) = 0
    · simp [zero]
    exact (lower_pos _).le.trans (floor c zero)
  exact (floor c₀ h).trans (Finset.single_le_sum (fun c _ => nonneg c) (Finset.mem_univ c₀))

/-- Height polarization reads the difference of the two cubed-abscissa
heights with two bounded errors and the factor eight for q = 3 ĥ. -/
theorem abscissa_entry_error {D : ℚ} (dn : D ≠ 0) (P Q : Point D)
    {Aplus Aminus B : ℝ}
    (plus : |2 * ratioCanonical dn (P+Q)-Aplus| ≤ B)
    (minus : |2 * ratioCanonical dn (P-Q)-Aminus| ≤ B) :
    |8 * pairing dn P Q - (Aplus-Aminus)| ≤ 2*B := by
  rw [WholeSquareAxialPolarization.pairing_apply, WholeSquareAxialPolarization.pair]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp plus).1, (abs_le.mp minus).2],
    by linarith only [(abs_le.mp plus).2, (abs_le.mp minus).1]⟩

/-- The diagonal cubed abscissa is a degree-two rational function of the
endpoint ratio, without a common zero of the reduced homogeneous forms. -/
theorem diagonal_forms {K : Type*} [Field K] [CharZero K] (x y : K) :
    (y - x ≠ 0 → 1728 * (y^3-x^3)/(y-x)^3 =
      1728 * (x^2+x*y+y^2)/(y-x)^2) ∧
    (x^2+x*y+y^2 = 0 → (y-x)^2 = 0 → x = 0 ∧ y = 0) := by
  constructor
  · intro step
    field_simp
    ring
  · intro num den
    have same : y-x = 0 := by
      by_contra nz
      exact (pow_ne_zero 2 nz) den
    have eq : y = x := sub_eq_zero.mp same
    subst y
    have product : (3:K)*x^2 = 0 := by linear_combination num
    have zero := (mul_eq_zero.mp product).resolve_left (by norm_num)
    have x0 : x = 0 := by
      by_contra nz
      exact (pow_ne_zero 2 nz) zero
    exact ⟨x0,x0⟩

/-- A common twist rescaling has no effect on a secant pole order.
The three inputs are orders of the numerator N, gap D and step difference e. -/
def secantPole (n d e : ℤ) : ℤ := max 0 (2*d+6*e-3*n)

theorem secantPole_reduction (n d e : ℤ) :
    secantPole n d e = (2*d+6*e) - min (3*n) (2*d+6*e) := by
  unfold secantPole
  omega

theorem secantPole_rescale (n d e t : ℤ) :
    secantPole (n+4*t) (d+3*t) (e+t) = secantPole n d e := by
  unfold secantPole
  congr 1
  ring

/-- Packing gives det₉ ≥ ell^9 / 3^18. The other eight eigenvalues of
this principal matrix are bounded by the full trace. Interlacing and
nonnegativity give the bound of its least eigenvalue by the full tail. -/
theorem spectral_floor {H tail ell det₉ least : ℝ} (Hpos : 0 < H)
    (pack : ell^9 / 3^18 ≤ det₉) (spectrum : det₉ ≤ H^8 * least)
    (interlace : least ≤ tail) :
    (ell/H)^9 / 3^18 ≤ tail/H := by
  have h := pack.trans (spectrum.trans (mul_le_mul_of_nonneg_left interlace (by positivity)))
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) Hpos]
  calc
    ell^9 * H ≤ (H^8 * tail * 3^18) * H :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < (3:ℝ)^18)).mp h) Hpos.le
    _ = tail * (H^9 * 3^18) := by ring

/-- A small spectral tail forces the logarithm of the ninth ranked core
to be small relative to the actual total canonical height. -/
theorem lower_of_large_core {d Z H eta : ℝ} (eta0 : 0 < eta)
    (logcap : Real.log d ≥ eta * Real.log Z)
    (large : 2 * Real.log 12 ≤ eta * Real.log Z)
    (trace : H ≤ 36 * Real.log Z) :
    (eta/216)*H ≤ lower d := by
  have a := mul_le_mul_of_nonneg_left trace eta0.le
  have b : (Real.log d - Real.log 12)/3 ≤ lower d := le_max_right _ _
  nlinarith only [a, b, logcap, large]

#print axioms gram
#print axioms integral_energy
#print axioms physical_diagonal
#print axioms rational_block_floor
#print axioms abscissa_entry_error
#print axioms diagonal_forms
#print axioms secantPole_reduction
#print axioms secantPole_rescale
#print axioms spectral_floor
#print axioms lower_of_large_core

end OMA.SemiMagicCubes.WholeSquareEighteenSpectrum
