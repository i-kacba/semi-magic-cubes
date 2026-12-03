import WholeSquareTieTorusCover
import WholeSquareTieTorusDivisors
import WholeSquareTieTorusFlexPoints

/-! A zero directional divisor on a positive physical triple forces a constant projection. -/
namespace OMA.SemiMagicCubes.WholeSquareTieTorusDirections

open WholeSquareMixedCubicDivisors (MultiplicationData)
open WholeSquareTieTorusDivisors (ord three_translations)
open WholeSquareTieTorusFlexPoints (Pt A markedPoint three_nsmul_A translated_tie_sum)
open WholeSquareTieTorus (Three equations projectionCover)

noncomputable section

theorem constant_projection (geo : MultiplicationData (Pt ℂ))
    (v : Three) (z : Fin 3 → ℂ) (pos : ∀ i, 0<v i)
    (curve : ∀ i, z i^2=1-(v i:ℂ)^3) (m : Fin 3 → ℤ)
    (bal : ∀ Q, ∑ i, ord (A ℂ) (markedPoint ℂ _ _ (curve i)) (m i) Q = 0) :
    ∃ i, m i=0 := by
  let P (i : Fin 3) := markedPoint ℂ _ _ (curve i)
  have an : A ℂ ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
  have dir := three_translations geo (three_nsmul_A ℂ) an (c:=P) bal
  rcases dir with done | ⟨_,_,orbit⟩
  · exact done
  have xn : (v 0:ℂ)≠0 := by exact_mod_cast (pos 0).ne'
  have sum := translated_tie_sum ℂ xn (curve 0)
  change -((P 0 + A ℂ).xRep 0) - ((P 0 - A ℂ).xRep 0) = _ at sum
  have rep (i : Fin 3) : (P i).xRep 0= -(v i:ℂ) := rfl
  have eq : (v 1:ℂ)+(v 2:ℂ) = -4/(v 0:ℂ)^2 := by
    rcases orbit with ⟨one,two⟩ | ⟨one,two⟩
    · rw [←one,←two,rep,rep] at sum
      linear_combination sum
    · rw [←one,←two,rep,rep] at sum
      linear_combination sum
  exact False.elim (WholeSquareTieTorus.positive_excludes_orbit (pos 0) (pos 1) (pos 2)
    (by exact_mod_cast eq))

/-- The arithmetic geometry left in the cover is a finite list for constant coordinates
and a divisor direction through each point, with its étale pullback identity. -/
theorem projection_cover (geo : MultiplicationData (Pt ℂ)) {D : ℚ} {S : Set ℚ} (fs : S.Finite)
    (directions : ∀ v w, equations D v w →
      ∃ (z : Fin 3 → ℂ) (curve : ∀ i, z i^2=1-(v i:ℂ)^3) (m : Fin 3 → ℤ),
        (∀ Q, ∑ i, ord (A ℂ) (markedPoint ℂ _ _ (curve i)) (m i) Q = 0) ∧
        ∀ i, m i=0 → w i∈S) : projectionCover D := by
  refine ⟨S,fs,fun v w e => Or.inl ?_⟩
  obtain ⟨z,curve,m,bal,mem⟩ := directions v w e
  obtain ⟨i,hi⟩ := constant_projection geo v z (fun i => (e.1 i).1) curve m bal
  exact ⟨i,mem i hi⟩

#print axioms constant_projection
#print axioms projection_cover
end
end OMA.SemiMagicCubes.WholeSquareTieTorusDirections
