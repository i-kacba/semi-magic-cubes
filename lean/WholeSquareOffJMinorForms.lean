import WholeSquareOffJGeneric
import Mathlib.Data.List.FinRange

/-! The selected minor is the coefficient minor of the corrected jet forms. -/

namespace OMA.SemiMagicCubes.OffJ

open MvPolynomial
open scoped BigOperators

noncomputable section

local instance : Fact (Nat.Prime 101) := ⟨field_prime⟩

abbrev Directions (R : Type*) [CommSemiring R] := MvPolynomial (Fin 4) R

def powers (e : Exponent) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 e.1.val + Finsupp.single 1 e.2.1.val +
    Finsupp.single 2 e.2.2.1.val + Finsupp.single 3 e.2.2.2.val

private theorem powers_match (a b c : Exponent) :
    powers a + powers b = powers c ↔ addExponent a b = addExponent c (0, 0, 0, 0) := by
  constructor
  · intro h
    apply Prod.ext
    · simpa [powers, addExponent, Finsupp.single_apply] using
        congrArg (fun x : Fin 4 →₀ ℕ => x 0) h
    · apply Prod.ext
      · simpa [powers, addExponent, Finsupp.single_apply] using
          congrArg (fun x : Fin 4 →₀ ℕ => x 1) h
      · apply Prod.ext
        · simpa [powers, addExponent, Finsupp.single_apply] using
            congrArg (fun x : Fin 4 →₀ ℕ => x 2) h
        · simpa [powers, addExponent, Finsupp.single_apply] using
            congrArg (fun x : Fin 4 →₀ ℕ => x 3) h
  · intro h
    ext i
    fin_cases i
    · simpa [powers, addExponent, Finsupp.single_apply] using congrArg Prod.fst h
    · simpa [powers, addExponent, Finsupp.single_apply] using congrArg (fun x => x.2.1) h
    · simpa [powers, addExponent, Finsupp.single_apply] using congrArg (fun x => x.2.2.1) h
    · simpa [powers, addExponent, Finsupp.single_apply] using congrArg (fun x => x.2.2.2) h

theorem row_as_polynomial {n : ℕ} (mons : Vector Exponent n) (row : Vector F n) :
    evaluateRow mons row (X (R := F)) =
      ∑ i : Fin n, monomial (powers mons[i]) row[i] := by
  unfold evaluateRow
  rw [← List.sum_ofFn, List.ofFn_eq_map, List.sum_eq_foldr, List.foldr_map]
  congr 1
  funext i acc
  have h : ((row[i].val : ℕ) : Directions F) = C row[i] := by
    rw [← map_natCast C]
    simp
  rw [h]
  simp only [monomialValue, X_pow_eq_monomial, monomial_mul, mul_one, powers, C_mul_monomial]

def finiteQuadric (i : Fin 8) : Directions F := evaluateRow mons2 quadrics[i] X
def finiteCubic (i : Fin 8) : Directions F := evaluateRow mons3 cubics[i] X

def rowForm {R : Type*} [CommRing R] (q g : Fin 8 → Directions R) :
    MacaulayRow → Directions R
  | .inl (i, k) => q i * monomial (powers mons2[k]) 1
  | .inr (i, k) => g i * monomial (powers mons1[k]) 1

def selectedFromForms {R : Type*} [CommRing R] (q g : Fin 8 → Directions R) :
    Matrix (Fin 35) (Fin 35) R :=
  fun i j => coeff (powers mons4[j]) (rowForm q g pivotRows[i])

theorem finite_forms_selected : selectedFromForms finiteQuadric finiteCubic = selected := by
  ext i j
  change coeff (powers mons4[j]) (rowForm finiteQuadric finiteCubic pivotRows[i]) =
    macaulay pivotRows[i] j
  rcases pivotRows[i] with ⟨r, k⟩ | ⟨r, k⟩
  · simp only [rowForm, finiteQuadric, row_as_polynomial, Finset.sum_mul, monomial_mul,
      mul_one, coeff_sum, coeff_monomial, macaulay, powers_match]
  · simp only [rowForm, finiteCubic, row_as_polynomial, Finset.sum_mul, monomial_mul,
      mul_one, coeff_sum, coeff_monomial, macaulay, powers_match]

theorem reduce_selected_forms {B : Type*} [CommRing B]
    (red : B →+* F) (q g : Fin 8 → Directions B)
    (hq : ∀ i, map red (q i) = finiteQuadric i)
    (hg : ∀ i, map red (g i) = finiteCubic i) :
    red.mapMatrix (selectedFromForms q g) = selected := by
  rw [← finite_forms_selected]
  ext i j
  change red (coeff (powers mons4[j]) (rowForm q g pivotRows[i])) =
    coeff (powers mons4[j]) (rowForm finiteQuadric finiteCubic pivotRows[i])
  rw [← coeff_map]
  rcases pivotRows[i] with ⟨r, k⟩ | ⟨r, k⟩
  · simp [rowForm, hq]
  · simp [rowForm, hg]

/-- Once the characteristic-zero residuals reduce as polynomials to the
    certified expressions, the corresponding geometric minor is nonzero
    on an ordered sheet over a principal open of the parameter space. -/
theorem generic_minor_from_forms {B : Type*} [CommRing B]
    (f : Parameters →+* B) (hf : f.Flat) (hp : f.FinitePresentation)
    (red : B →+* F) (q g : Fin 8 → Directions B)
    (hq : ∀ i, map red (q i) = finiteQuadric i)
    (hg : ∀ i, map red (g i) = finiteCubic i) :
    ∃ d : Parameters, d ≠ 0 ∧ ∀ x : PrimeSpectrum Parameters, d ∉ x.asIdeal →
      ∃ y : PrimeSpectrum B, PrimeSpectrum.comap f y = x ∧
        (selectedFromForms q g).det ∉ y.asIdeal :=
  principal_open_of_residue f hf hp red
    (transfer_minor red _ (reduce_selected_forms red _ _ hq hg))

#print axioms row_as_polynomial
#print axioms finite_forms_selected
#print axioms generic_minor_from_forms

end

end OMA.SemiMagicCubes.OffJ
