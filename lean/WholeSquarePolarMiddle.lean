import ThreeRationalTranslates
import WholeSquareProjectiveUniform
import WholeSquarePolarGapGcd
import RationalGapDenominator

/-! Fixed-gap finiteness for the synchronized outer pair, and the precise
center condition when the middle row has their gap ratio. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarMiddle

open ResearchClaims WholeSquareProjectiveUniform ThreeRationalTranslates

/-- Two fixed gaps, normalized by a specified positive row, give a finite
set of rational starts by the same genus-two input as the polar menu. -/
theorem finite_fixed_starts (sh : ShiftFiniteness) {b c : ℚ}
    (hb : 1 < b) (hc : b < c) : (starts (b^3-1) (c^3-1)).Finite := by
  let code (t : ℚ) := t-1
  apply Set.Finite.of_injOn (f := code) (ht := sh b c hb hc)
  · rintro t ⟨_,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩
    refine ⟨x*y*z^2,?_⟩
    have ex : code t+1=x^3 := by dsimp [code]; linarith only [hx]
    have ey : code t+b^3=y^3 := by dsimp [code]; linarith only [hy]
    have ez : code t+c^3=z^3 := by dsimp [code]; linarith only [hz]
    rw [ex,ey,ez]
    ring
  · intro a _ b _ eq
    change a-1=b-1 at eq
    linarith only [eq]

def gap (g : Grid ℚ) (i j : Fin 3) : ℚ := g i j^3-g i 0^3

/-- If the row shapes match, every horizontal rectangle defect is a
multiple of the difference of the two first gaps. -/
theorem rectangle_defect {g : Grid ℚ} {ratio : ℚ}
    (shape : ∀ i, gap g i 2 = ratio*gap g i 1) (i k j l : Fin 3) :
    (g i j^3+g k l^3)-(g i l^3+g k j^3) =
      ((![0,1,ratio] : Fin 3 → ℚ) j - (![0,1,ratio] : Fin 3 → ℚ) l) *
        (gap g i 1-gap g k 1) := by
  have cell (a b : Fin 3) :
      g a b^3=g a 0^3+(![0,1,ratio] : Fin 3 → ℚ) b*gap g a 1 := by
    fin_cases b
    · change g a 0^3 = g a 0^3+0*gap g a 1
      ring
    · change g a 1^3 = g a 0^3+1*gap g a 1
      unfold gap
      ring
    · change g a 2^3 = g a 0^3+ratio*gap g a 1
      have h := shape a
      unfold gap at h
      unfold gap
      linarith only [h]
  linear_combination cell i j + cell k l - cell i l - cell k j

/-- Once the exterior rows are synchronized and all shapes match,
the actual center cube must have the prescribed additive value. -/
theorem centre_iff_additive {g : Grid ℚ} {ratio : ℚ}
    (shape : ∀ i, gap g i 2 = ratio*gap g i 1) (outer : gap g 2 1 = gap g 0 1) :
    g 1 1^3+g 0 0^3=g 1 0^3+g 0 1^3 ↔
      ∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3 := by
  constructor
  · intro h i j
    have mid : gap g 1 1 = gap g 0 1 := by
      unfold gap
      linarith only [h]
    have same : ∀ a : Fin 3, gap g a 1 = gap g 0 1 := by
      intro a
      fin_cases a
      · rfl
      · exact mid
      · exact outer
    have r := rectangle_defect shape i 0 j 0
    rw [same i,sub_self,mul_zero] at r
    exact sub_eq_zero.mp r
  · intro h
    exact h 1 1

open WholeSquarePolarGapGcd in
/-- An inert prime cannot contribute to the removed polar content.
This applies even when it detects failure of the prescribed center cube. -/
theorem inert_not_polar_content {p : ℕ} (prime : p.Prime) (inert : p % 3 = 2)
    {x t m n : ℤ} (ct : IsCoprime x t) (co : IsCoprime m n) :
    ¬ (p : ℤ) ∣ (Int.gcd (WholeSquarePolarGapGcd.lineS x t m n)
      (WholeSquarePolarGapGcd.lineN x t m n) : ℤ) := by
  intro h
  have hp := Nat.prime_iff_prime_int.mp prime
  have dQ : (p : ℤ) ∣ Q m n := h.trans (adjugate_dvd_Q ct)
  have steps := prime_to_steps co
  have unitM : ¬ (p : ℤ) ∣ m := fun e => hp.not_isUnit (steps.1.isUnit_of_dvd' dQ e)
  have unitN : ¬ (p : ℤ) ∣ -n := fun e =>
    hp.not_isUnit (steps.2.1.isUnit_of_dvd' dQ (dvd_neg.mp e))
  have cube : (p : ℤ) ∣ m^3-(-n)^3 := by
    rw [show m^3-(-n)^3=Q m n*(m+n) by unfold Q; ring]
    exact dQ.mul_right _
  have same := RationalGapDenominator.root_congr prime inert unitN cube
  have norm_eq : RationalGapDenominator.Q m (-n) = Q m n := by
    unfold RationalGapDenominator.Q Q
    ring
  exact RationalGapDenominator.Q_not_dvd prime (by omega) unitM same (norm_eq.symm ▸ dQ)

#print axioms finite_fixed_starts
#print axioms rectangle_defect
#print axioms centre_iff_additive
#print axioms inert_not_polar_content

end OMA.SemiMagicCubes.WholeSquarePolarMiddle
