import WholeSquareMixedCubicTorsion
import WholeSquareMixedCubicBlockFour
import WholeSquareMixedCubicStarsCover

/-! The rational coset inputs return geometry up to the smaller-support
identity. Lean rules out the uncancelled identity and applies the existing grid theorems. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicDivisorGrid

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalFibres
open WholeSquareMixedCubicTorsion
open WholeSquareMixedCubicBlockRatios (I Five mark mixed)
open WholeSquareMixedCubicBlockFourRatios (Four card)
open WholeSquareProjectiveUniform (ShiftFiniteness)

/-- The residual geometric input for ratios. The divisor extraction stops
at an uncancelled signed divisor identity or yields a pairing chart. -/
def RatioDivisorExtraction : Prop :=
  ∀ (d : WholeSquareMixedCubicBlock.Values) (e : WholeSquareMixedCubicBlock.Signs),
    (∀ i, 0<d i ∧ ¬ ∃ x : ℚ, d i=x^3) →
    (∀ i, e i=1 ∨ e i= -1) →
    ∃ B : Set WholeSquareMixedCubicBlock.PairingChart, B.Finite ∧
      ∀ r, WholeSquareMixedCubicBlock.Incidence d e r →
        (∃ chart ∈ B, WholeSquareMixedCubicBlock.OnChart e chart r) ∨ CubicDivisorIdentity 5

/-- In the ordinate argument at most four varying maps remain.
The divisor witness has no rational two-torsion requirement in this case. -/
def OrdinateDivisorExtraction : Prop :=
  ∀ d : WholeSquareMixedCubicBlockFourRatios.Values,
    (∀ p, 0<d p ∧ ¬ ∃ t : ℚ, d p=t^3) →
    ∃ B : Set WholeSquareMixedCubicBlockFour.OrdinateChart, B.Finite ∧
      ∀ x y, WholeSquareMixedCubicBlockFour.Incidence d x y →
        (∃ chart ∈ B, WholeSquareMixedCubicBlockFour.OnChart chart x) ∨ CubicDivisorIdentity 4

def StarDivisorExtraction : Prop :=
  ∀ d : WholeSquareMixedCubicStars.Values,
    (∀ i, 0<d i ∧ ¬ ∃ t : ℚ, d i=t^3) →
    ∃ B : Set WholeSquareMixedCubicStars.ArmChart, B.Finite ∧
      ∀ r, WholeSquareMixedCubicStars.ArmIncidence d r →
        (∃ chart ∈ B, WholeSquareMixedCubicStars.OnArmChart d chart r) ∨ CubicDivisorIdentity 4

theorem ratio_pairing_of_divisors (geometry : RatioDivisorExtraction) :
    WholeSquareMixedCubicBlock.EllipticCosetPairing := by
  intro d e hd he
  obtain ⟨B,hB,cover⟩ := geometry d e hd he
  exact ⟨B,hB,fun r h => (cover r h).resolve_right (no_cubic_divisor_identity (by decide))⟩

theorem ordinate_pairing_of_divisors (geometry : OrdinateDivisorExtraction) :
    WholeSquareMixedCubicBlockFour.OrdinateCosetPairing := by
  intro d hd
  obtain ⟨B,hB,cover⟩ := geometry d hd
  exact ⟨B,hB,fun x y h => (cover x y h).resolve_right (no_cubic_divisor_identity (by decide))⟩

theorem star_pairing_of_divisors (geometry : StarDivisorExtraction) :
    WholeSquareMixedCubicStars.StarCosetPairing := by
  intro d hd
  obtain ⟨B,hB,cover⟩ := geometry d hd
  exact ⟨B,hB,fun r h => (cover r h).resolve_right (no_cubic_divisor_identity (by decide))⟩

theorem finite_five_from_divisors (geometry : RatioDivisorExtraction) (curves : FibreFinite)
    (shift : ShiftFiniteness) {M : Set ℚ} (fM : M.Finite) (positive : ∀ m ∈ M, 0 < m) :
    {g ∈ candidates | ∃ i j : I, ∃ d : WholeSquareMixedCubicBlock.Values, (∀ k, d k∈M) ∧
      ∀ k : Five, ∃ z : ℚ, 0<z ∧ mixed g (mark i j k)=d k*z^3}.Finite :=
  WholeSquareMixedCubicBlock.finite_five_mixed_classes (ratio_pairing_of_divisors geometry)
    curves shift fM positive

theorem finite_four_from_divisors (geometry : OrdinateDivisorExtraction) (curves : FibreFinite)
    (shift : ShiftFiniteness) {M : Set ℚ} (fM : M.Finite) (positive : ∀ m ∈ M, 0 < m) :
    {g ∈ candidates | ∃ i j : I, ∃ d : WholeSquareMixedCubicBlockFourRatios.Values, (∀ p, d p∈M) ∧
      ∀ p : Four, ∃ z : ℚ, 0<z ∧ mixed g (card i j p)=d p*z^3}.Finite :=
  WholeSquareMixedCubicBlockFour.finite_four_mixed_classes (ordinate_pairing_of_divisors geometry)
    curves shift fM positive

open WholeSquareMixedCubicStars (Perm MarkedArms OffTies ThreeClasses) in
theorem finite_stars_from_divisors (geometry : StarDivisorExtraction) (curves : FibreFinite)
    (shift : ShiftFiniteness) {M : Set ℚ} (fM : M.Finite) (positive : ∀ m ∈ M, 0 < m) :
    {g ∈ candidates | ∃ ρ κ : Perm, ∃ d : WholeSquareMixedCubicStars.Values, (∀ k, d k∈M) ∧
      MarkedArms g ρ κ d ∧ (OffTies g ∨ ThreeClasses d)}.Finite :=
  WholeSquareMixedCubicStars.finite_stars (star_pairing_of_divisors geometry) curves shift fM positive

#print axioms ratio_pairing_of_divisors
#print axioms ordinate_pairing_of_divisors
#print axioms star_pairing_of_divisors
#print axioms finite_five_from_divisors
#print axioms finite_four_from_divisors
#print axioms finite_stars_from_divisors

end OMA.SemiMagicCubes.WholeSquareMixedCubicDivisorGrid
