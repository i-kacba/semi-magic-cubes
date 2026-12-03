import WholeSquareOffJJetCheck0
import WholeSquareOffJJetCheck1
import WholeSquareOffJJetCheck2
import WholeSquareOffJJetCheck3
import WholeSquareOffJJetCheck4
import WholeSquareOffJJetCheck5
import WholeSquareOffJJetCheck6

/-!
# Coefficient extraction for the fixed F101 certificate

The characteristic-101 identities hold for arbitrary direction variables, including
in the polynomial ring itself. The first four logarithm rows have zero second and
third coefficients. The other eight rows are the forms used in the Macaulay matrix.
-/

namespace OMA.SemiMagicCubes.OffJ

theorem field_prime : Nat.Prime 101 := by decide

theorem root_jets {R : Type*} [CommRing R] [CharP R 101] (v : Fin 4 → R) :
    ∀ i : Fin 9, Jet.cube (rootArcs v i) = (valueArcs v)[i] := by
  intro i
  fin_cases i
  · exact root_equation_0 v
  · exact root_equation_1 v
  · exact root_equation_2 v
  · exact root_equation_3 v
  · exact root_equation_4 v
  · exact root_equation_5 v
  · exact root_equation_6 v
  · exact root_equation_7 v
  · exact root_equation_8 v

theorem ordered_jets {R : Type*} [CommRing R] [CharP R 101] (v : Fin 4 → R) :
    ∀ i : Fin 12, lineEquation v i = Jet.constant 0 ∧
      fermatEquation v i = Jet.constant 0 ∧ logEquation v i := by
  intro i
  fin_cases i
  · exact ⟨line_equation_0 v, fermat_equation_0 v, log_equation_0 v⟩
  · exact ⟨line_equation_1 v, fermat_equation_1 v, log_equation_1 v⟩
  · exact ⟨line_equation_2 v, fermat_equation_2 v, log_equation_2 v⟩
  · exact ⟨line_equation_3 v, fermat_equation_3 v, log_equation_3 v⟩
  · exact ⟨line_equation_4 v, fermat_equation_4 v, log_equation_4 v⟩
  · exact ⟨line_equation_5 v, fermat_equation_5 v, log_equation_5 v⟩
  · exact ⟨line_equation_6 v, fermat_equation_6 v, log_equation_6 v⟩
  · exact ⟨line_equation_7 v, fermat_equation_7 v, log_equation_7 v⟩
  · exact ⟨line_equation_8 v, fermat_equation_8 v, log_equation_8 v⟩
  · exact ⟨line_equation_9 v, fermat_equation_9 v, log_equation_9 v⟩
  · exact ⟨line_equation_10 v, fermat_equation_10 v, log_equation_10 v⟩
  · exact ⟨line_equation_11 v, fermat_equation_11 v, log_equation_11 v⟩

theorem pivot_coefficients {R : Type*} [CommRing R] (v : Fin 4 → R) (i : Fin 4) :
    let ell := logArc v (i.castLE (by decide))
    ell.c2 = 0 ∧ ell.c3 = 0 := by
  have h : ¬ 4 ≤ i.val := by omega
  simp [logArc, quadCoeff, cubicCoeff, h]

theorem residual_coefficients {R : Type*} [CommRing R] (v : Fin 4 → R) (i : Fin 8) :
    let ell := logArc v ⟨i.val + 4, by omega⟩
    ell.c2 = evaluateRow mons2 quadrics[i] v ∧
      ell.c3 = evaluateRow mons3 cubics[i] v := by
  have h : 4 ≤ i.val + 4 := by omega
  simp [logArc, quadCoeff, cubicCoeff, h]

#print axioms field_prime
#print axioms root_jets
#print axioms ordered_jets
#print axioms pivot_coefficients
#print axioms residual_coefficients

end OMA.SemiMagicCubes.OffJ
