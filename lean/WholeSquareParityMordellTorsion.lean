import WholeSquareParityMordell
import WholeSquareMordellSquareTorsion

/-! The two explicit marks on each available parity twist have infinite order. -/
namespace OMA.SemiMagicCubes.WholeSquareParityMordellTorsion

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCyclicGrowth (b c x y)
open WholeSquareParityMordell
open WholeSquareMordellSquareTorsion
open WeierstrassCurve.Affine

def TwoNontorsionMarks (K : ℚ) : Prop :=
  ∃ X Y U V : ℚ, ∃ hX : (model K).toAffine.Nonsingular X Y,
    ∃ hU : (model K).toAffine.Nonsingular U V,
      0<X ∧ 0<U ∧ X≠U ∧
      ¬ IsOfFinAddOrder (Point.some X Y hX) ∧ ¬ IsOfFinAddOrder (Point.some U V hU)

theorem nontorsion_from_marks {K : ℚ}
    (marks : TwoPositiveMarks K) (hK : K≠0) (nc : ¬∃ k : ℚ, K=k^3) :
    TwoNontorsionMarks K := by
  obtain ⟨X,Y,U,V,xp,up,ne,ex,eu⟩ := marks
  let hX := nonsingular hK ex
  let hU := nonsingular hK eu
  exact ⟨X,Y,U,V,hX,hU,xp,up,ne,
    nontorsion_positive hK nc xp hX, nontorsion_positive hK nc up hU⟩

theorem grid_nontorsion {g : Grid ℤ} (hg : g∈candidates) :
    (b g≠c g → TwoNontorsionMarks (evenK g)) ∧ (x g≠y g → TwoNontorsionMarks (oddK g)) := by
  obtain ⟨e,o⟩ := grid_marks hg
  obtain ⟨en,on⟩ := grid_exclusions hg
  exact ⟨fun ne => nontorsion_from_marks (e ne).1 (e ne).2 (en ne),
    fun ne => nontorsion_from_marks (o ne).1 (o ne).2 (on ne)⟩

theorem grid_nontorsion_both {g : Grid ℤ} (hg : g∈candidates)
    (he : b g≠c g) (ho : x g≠y g) :
    TwoNontorsionMarks (evenK g) ∧ TwoNontorsionMarks (oddK g) :=
  ⟨(grid_nontorsion hg).1 he, (grid_nontorsion hg).2 ho⟩

#print axioms nontorsion_from_marks
#print axioms grid_nontorsion
#print axioms grid_nontorsion_both

end OMA.SemiMagicCubes.WholeSquareParityMordellTorsion
