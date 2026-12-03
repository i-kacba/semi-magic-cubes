import WitnessCommonProduct
import WholeSquareCornerComplementProduct

/-! Finiteness of marked axes from a completed opposite pair of interior cells. -/

namespace OMA.WitnessCommonProduct

open OMA.WitnessCubeClassJoin (Point)
open OMA.SemiMagicCubes.WholeSquareCornerComplementProduct (pairs pairs_finite)
open OMA.SemiMagicCubes.WholeSquareShiftFinitenessBridge (SmoothSexticFiniteness)
open OMA.SemiMagicCubes.WholeSquareCrossedTaxicab (smallRationals smallRationals_finite)

def sevenAxes (Q : ℚ) : Set (Point × Point) :=
  ⋃ p ∈ {p ∈ pairs Q | p.1 < 1 ∧ p.2 < 1},
    pairs (comp p.1) ×ˢ pairs (comp p.2)

theorem seven_of_marks {p a b : Point} (hp : 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1)
    (ha : a ∈ pairs (comp p.1)) (hb : b ∈ pairs (comp p.2)) :
    (a,b) ∈ sevenAxes (product p) := by
  apply Set.mem_iUnion₂.mpr
  exact ⟨p,⟨⟨hp.1,hp.2.2.1,rfl⟩,hp.2.1,hp.2.2.2⟩,ha,hb⟩

theorem finite_seven (F : SmoothSexticFiniteness) {Q : ℚ} (hq : 0 < Q) (hq' : Q < 1) :
    (sevenAxes Q).Finite := by
  have reduced : {p ∈ pairs Q | p.1 < 1 ∧ p.2 < 1}.Finite :=
    (pairs_finite F hq hq').subset (fun _ h => h.1)
  apply reduced.biUnion
  intro p hp
  have bounds {r : ℚ} (h : 0 < r) (h' : r < 1) : 0 < comp r ∧ comp r < 1 := by
    have e : r^3 < (1:ℚ) := by
      simpa using (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)) h'
    unfold comp
    exact ⟨sub_pos.mpr e,by linarith only [pow_pos h 3]⟩
  have a := bounds hp.1.1 hp.2.1
  have b := bounds hp.1.2.1 hp.2.2
  exact (pairs_finite F a.1 a.2).prod (pairs_finite F b.1 b.2)

theorem bounded_den_finite_seven (F : SmoothSexticFiniteness) (B : ℕ) :
    (⋃ Q ∈ smallRationals B, sevenAxes Q).Finite :=
  (smallRationals_finite B).biUnion fun _ h => finite_seven F h.1 h.2.1

end OMA.WitnessCommonProduct

#print axioms OMA.WitnessCommonProduct.seven_of_marks
#print axioms OMA.WitnessCommonProduct.finite_seven
#print axioms OMA.WitnessCommonProduct.bounded_den_finite_seven

