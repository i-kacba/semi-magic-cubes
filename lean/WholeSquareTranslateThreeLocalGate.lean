import WholeSquareTranslateThreeContent
import WholeSquareAuxiliaryCapLift

/-! A direct check on an existing full three-row lift. This excludes
a local divisibility claim for the combined six certificates. -/
namespace OMA.SemiMagicCubes.WholeSquareTranslateThree

open ResearchClaims WholeSquareAuxiliaryCap

private theorem certificate_specializes {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {g : Grid R} {h : Grid S}
    (eq : ∀ i j, f (g i j)=h i j) (i k : Fin 3) :
    f (pairCert g i k)=pairCert h i k := by
  simp [pairCert,evaluate,weight,rowLead,rowTail,eq,map_ofNat]

private theorem crossed_specializes {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {g : Grid R} {h : Grid S}
    (eq : ∀ i j, f (g i j)=h i j) (i j : Fin 3) :
    f (crossed g i j)=crossed h i j := by
  simp [crossed,rowLead,rowTail,SixGaps.transpose,eq,map_ofNat]

/-- Every pair in both directions is a unit on the same nine-root seed.
The leading weights are units as well. -/
theorem existing_seed_units :
    (∀ i k : Fin 3, i≠k → pairCert distinct31 i k ≠ 0) ∧
    (∀ i k : Fin 3, i≠k → pairCert (SixGaps.transpose distinct31) i k ≠ 0) ∧
    (∀ i : Fin 3, weight distinct31 i ≠ 0 ∧ weight (SixGaps.transpose distinct31) i ≠ 0) ∧
    ∀ i j : Fin 3, crossed distinct31 i j ≠ 0 := by
  decide +kernel

/-- The gap depth grows arbitrarily while the six combined certificates
stay units. This is a p-adic obstruction to the divisibility method. -/
theorem at_each_depth {s : ℕ} (hs : 0<s) :
    ∃ g : Grid ℤ_[31], Lifts31 s distinct31 g ∧
      (∀ i k : Fin 3, i≠k → PadicInt.toZMod (pairCert g i k) ≠ 0) ∧
      (∀ i k : Fin 3, i≠k → PadicInt.toZMod (pairCert (SixGaps.transpose g) i k) ≠ 0) ∧
      (∀ i j : Fin 3, PadicInt.toZMod (crossed g i j) ≠ 0) ∧
      (∀ a b : Fin 3 × Fin 3, a ≠ b → PadicInt.toZMod (g a.1 a.2-g b.1 b.2) ≠ 0) ∧
      PadicInt.toZMod (WholeSquareMixedMinor.minor g)=7 ∧
      PadicInt.toZMod (Matrix.of g).det=7 ∧
      padicValInt 31 (WholeSquareInertNonunitControl.gapProduct
        (Matrix.of (values31 ((31:ℤ)^s))))=s := by
  obtain ⟨g,hg,K,D,diffs⟩ := distinct_differences hs
  refine ⟨g,hg,?_,?_,?_,diffs,K,D,depth31 hs⟩
  · intro i k ne
    rw [certificate_specializes PadicInt.toZMod hg.2]
    exact existing_seed_units.1 i k ne
  · intro i k ne
    have eq (a b : Fin 3) :
        PadicInt.toZMod ((SixGaps.transpose g) a b)=(SixGaps.transpose distinct31) a b := hg.2 b a
    rw [certificate_specializes PadicInt.toZMod eq]
    exact existing_seed_units.2.1 i k ne
  · intro i j
    rw [crossed_specializes PadicInt.toZMod hg.2]
    exact existing_seed_units.2.2.2 i j

#print axioms WholeSquareAuxiliaryCap.distinct_differences
#print axioms WholeSquareAuxiliaryCap.depth31
#print axioms WholeSquareAuxiliaryCap.no_integer_lift31
#print axioms existing_seed_units
#print axioms at_each_depth

end OMA.SemiMagicCubes.WholeSquareTranslateThree
