import Mathlib.Topology.NoetherianSpace

/-! Conditional finiteness of eligible projective points from hereditary nondensity. -/
namespace OMA.SemiMagicCubes.WholeSquareExceptionalLocus

open Set TopologicalSpace

/-- Apply in the Zariski topology with S the eligible rational points. The
geometric input must control every irreducible closed locus on which S
could be infinite, including subvarieties of the exceptional locus. -/
theorem finite_of_hereditary_nondensity {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (S : Set X) (nondense : ∀ C : Closeds X, IsIrreducible (C : Set X) →
      (S ∩ (C : Set X)).Infinite → closure (S ∩ (C : Set X)) ≠ (C : Set X)) :
    S.Finite := by
  classical
  suffices all_closed : ∀ C : Closeds X, (S ∩ (C : Set X)).Finite by
    simpa using all_closed ⊤
  intro C
  have wf : WellFounded ((· < ·) : Closeds X → Closeds X → Prop) := wellFounded_lt
  induction C using wf.induction with
  | h C smaller =>
    by_contra hinf
    change (S ∩ (C : Set X)).Infinite at hinf
    by_cases irr : IsPreirreducible (C : Set X)
    · have hC : IsIrreducible (C : Set X) := ⟨hinf.nonempty.mono inter_subset_right, irr⟩
      let D : Closeds X := ⟨closure (S ∩ (C : Set X)), isClosed_closure⟩
      have le : D ≤ C := closure_minimal inter_subset_right C.isClosed
      have lt : D < C := lt_of_le_of_ne le (fun eq => nondense C hC hinf (congrArg SetLike.coe eq))
      exact hinf ((smaller D lt).subset (fun x hx => ⟨hx.1, subset_closure hx⟩))
    · simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at irr
      obtain ⟨A, B, hA, hB, cover, ha, hb⟩ := irr
      lift A to Closeds X using hA
      lift B to Closeds X using hB
      change ¬ C ≤ A at ha
      change ¬ C ≤ B at hb
      have left := smaller (C ⊓ A) (inf_lt_left.2 ha)
      have right := smaller (C ⊓ B) (inf_lt_left.2 hb)
      apply hinf
      apply (left.union right).subset
      rintro x ⟨xs, xc⟩
      rcases cover xc with xa | xb
      · exact Or.inl ⟨xs, xc, xa⟩
      · exact Or.inr ⟨xs, xc, xb⟩

#print axioms finite_of_hereditary_nondensity

end OMA.SemiMagicCubes.WholeSquareExceptionalLocus
