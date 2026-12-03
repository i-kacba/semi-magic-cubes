import Scale133GenusTwoGlobalOrdinaryCubicImage

/-! Odd-degree transfer identifies the intersection with every square class
from the rational cubic, including classes presented by nonintegral elements. -/
namespace OMA.SemiMagicCubes.Scale133Global.CubicUnits
open UnitBound NumberField
noncomputable section

local instance alg : Algebra K L := inc.toAlgebra
local instance tower : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun r => by
  change (r:L)=inc (r:K)
  simp

local instance finite : Module.Finite K L := Module.Finite.of_restrictScalars_finite ℚ K L

theorem relative_degree : Module.finrank K L=3 := by
  have e := Module.finrank_mul_finrank ℚ K L
  rw [degree,cubic_absolute_degree] at e
  omega

def back : Classes L →* Classes K := onSq (Units.map (Algebra.norm K))

theorem back_section (q : Classes K) : back (fieldMap q)=q := by
  obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective q
  let f := QuotientGroup.mk' (squares K)
  change f (Units.map (Algebra.norm K) (Units.map inc.toMonoidHom z))=f z
  have e : Units.map (Algebra.norm K) (Units.map inc.toMonoidHom z)=z^3 := by
    apply Units.ext
    change Algebra.norm K (algebraMap K L (z:K))=(z:K)^3
    rw [Algebra.norm_algebraMap,relative_degree]
  rw [e,pow_succ,map_mul,show f (z^2)=1 from (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩,one_mul (f z)]

theorem inherited_lift (q : ordinary) (hq : q.val∈Set.range fieldMap) :
    ∃ v, extend v=q.val := by
  obtain ⟨a,ha⟩ := hq
  obtain ⟨u,eu,_⟩ := q.2
  let n : U K := Units.map (RingOfIntegers.norm K) u
  have h : unitClass K (n:ModSq (U K))=back (unitClass L (u:ModSq (U L))) := rfl
  rw [eu,←ha,back_section] at h
  exact ⟨(n:ModSq (U K)),(congrArg fieldMap h).trans ha⟩

theorem intersection :
    ordinary ∩ Set.range fieldMap=({1,extend gen} : Set (Classes L)) := by
  ext q
  constructor
  · rintro ⟨hq,hr⟩
    exact inherited_ordinary ⟨q,hq⟩ (inherited_lift ⟨q,hq⟩ hr)
  · rintro (rfl|e)
    · exact ⟨⟨1,(unitClass L).map_one,1,by simp⟩,1,fieldMap.map_one⟩
    · change q=extend gen at e
      subst q
      exact ⟨in_ordinary,unitClass K gen,rfl⟩

theorem intersection_card : (ordinary ∩ Set.range fieldMap).ncard=2 := by
  rw [intersection]
  exact Set.ncard_pair global_nontrivial.symm

theorem full_cubic_pass (q : ordinary) (h : q.val∈Set.range fieldMap) :
    Dyadic.restriction q.val=1 := inherited_passes q (inherited_lift q h)

theorem four_iff_outside_cubic :
    Nat.card {q : ordinary // Dyadic.restriction q.val=1}=4 ↔
      ∃ q : ordinary, q.val∉Set.range fieldMap ∧ Dyadic.restriction q.val≠1 := by
  rw [Dyadic.ordinary_four_iff,←Dyadic.ordinary_failure_iff]
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q,fun mem => h (full_cubic_pass q mem),h⟩
  · rintro ⟨q,_,h⟩
    exact ⟨q,h⟩

#print axioms alg
#print axioms tower
#print axioms finite
#print axioms relative_degree
#print axioms back
#print axioms back_section
#print axioms inherited_lift
#print axioms intersection
#print axioms intersection_card
#print axioms full_cubic_pass
#print axioms four_iff_outside_cubic

end
end OMA.SemiMagicCubes.Scale133Global.CubicUnits
