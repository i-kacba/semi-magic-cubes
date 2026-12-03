import Scale133GenusTwoGlobalUnitEverywhere
import Scale133GenusTwoGlobalOrdinaryCubicMarked
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

/-! All actual completions of the marked base number field. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitLocal
open NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section

local instance finiteChar (w : HeightOneSpectrum (𝓞 F)) : CharZero (w.adicCompletion F) :=
  charZero_of_injective_algebraMap (algebraMap F _).injective

local instance infiniteChar (v : InfinitePlace F) : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap F _).injective

theorem finite_place (w : HeightOneSpectrum (𝓞 F)) : LocalPoint (w.adicCompletion F) := by
  let v := w.under ℤ
  let : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (Nat.Prime (p:ℕ)) := ⟨p.2⟩
  let f := algebraMap (WithVal (v.valuation ℚ)) (WithVal (w.valuation F))
  have hf : Continuous f := (uniformContinuous_algebraMap_liesOver (K:=ℚ) (L:=F) v w).continuous
  let g := UniformSpace.Completion.mapRingHom f hf
  let e := (adicCompletion.equiv F w).symm.toRingHom.comp
    (g.comp (adicCompletion.equiv ℚ v).toRingHom)
  exact finite_everywhere (p:ℕ)
    (e.comp (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.toAlgEquiv.toRingHom)

theorem infinite_place (v : InfinitePlace F) : LocalPoint v.Completion := by
  by_cases hv : v.IsReal
  · exact arch_everywhere (InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm.toRingHom
  · let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (InfinitePlace.not_isReal_iff_isComplex.mp hv)
    exact arch_everywhere (e.symm.toRingHom.comp Complex.ofRealHom)

/-- The common abscissa at the distinguished embedding θ ≡ 12, u ≡ 18. -/
theorem digits67 : (1147:ZMod 67)^2≠0 ∧
    (1044974794478187:ZMod 67)=44*1147^2 ∧
    (44:ZMod 67)^3+(3*44-45)^2=5^2 ∧ (44:ZMod 67)-12=18*21^2 := by decide +kernel

open CubicUnits Marked in
theorem everywhere_outside_marks :
    (∀ w : HeightOneSpectrum (𝓞 F), LocalPoint (w.adicCompletion F)) ∧
    (∀ v : InfinitePlace F, LocalPoint v.Completion) ∧
    (∀ i : Fin 4, squareClass (fourPoints i)≠extend gen) :=
  ⟨finite_place,infinite_place,At67.outside_marks⟩

#print axioms finiteChar
#print axioms infiniteChar
#print axioms finite_place
#print axioms infinite_place
#print axioms digits67
#print axioms everywhere_outside_marks
#print axioms At67.upper_excludes_unit
#print axioms At67.rank_three_if_soluble

end
end OMA.SemiMagicCubes.Scale133Global.UnitLocal
