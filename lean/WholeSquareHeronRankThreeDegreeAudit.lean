import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic

/-! The exact prime-factor implication used by the crossed flex identities,
and the two-candidate arithmetic at a simple branch residue. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronRankThreeDegreeAudit

/-- The two crossed identities force the two alternating direction
classes. Independence is needed only for the four listed adjacencies. -/
theorem crossed_flex_directions {M : Type*} [CommMonoidWithZero M] [IsCancelMulZero M]
    {a b c d e f : M} (pa : Prime a) (pb : Prime b) (pc : Prime c)
    (pd : Prime d) (pe : Prime e) (pf : Prime f)
    (first : a * e = b * f) (second : a * e = c * d)
    (naf : ¬ Associated a f) (nad : ¬ Associated a d)
    (neb : ¬ Associated e b) (nec : ¬ Associated e c) :
    Associated a b ∧ Associated a c ∧ Associated e f ∧ Associated e d ∧
      ¬ Associated a e := by
  have abf : a ∣ b * f := first ▸ dvd_mul_right a e
  have acd : a ∣ c * d := second ▸ dvd_mul_right a e
  have ebf : e ∣ b * f := first ▸ dvd_mul_left e a
  have ecd : e ∣ c * d := second ▸ dvd_mul_left e a
  have ab := (pa.dvd_mul.mp abf).resolve_right (fun h => naf (pa.associated_of_dvd pf h))
  have ac := (pa.dvd_mul.mp acd).resolve_right (fun h => nad (pa.associated_of_dvd pd h))
  have ef := (pe.dvd_mul.mp ebf).resolve_left (fun h => neb (pe.associated_of_dvd pb h))
  have ed := (pe.dvd_mul.mp ecd).resolve_left (fun h => nec (pe.associated_of_dvd pc h))
  have ab' := pa.associated_of_dvd pb ab
  exact ⟨ab', pa.associated_of_dvd pc ac, pe.associated_of_dvd pf ef,
    pe.associated_of_dvd pd ed, fun h => neb (h.symm.trans ab')⟩

/-- Two consecutive lifts of a simple residue cannot both have
evaluation divisible by the square of the modulus. Primality is
unneeded for this local Taylor step. -/
theorem two_lifts_simple (f : Polynomial ℤ) {a p : ℤ} (pn : p ≠ 0)
    (root : p ∣ f.eval a) (simple : ¬ p ∣ f.derivative.eval a) :
    (p ∣ f.eval a ∧ ¬ p^2 ∣ f.eval a) ∨
    (p ∣ f.eval (a + p) ∧ ¬ p^2 ∣ f.eval (a + p)) := by
  obtain ⟨c, eq⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add a p
  have quad : p^2 ∣ c * p^2 := dvd_mul_left _ _
  by_cases twice : p^2 ∣ f.eval a
  · right
    refine ⟨?_, ?_⟩
    · rw [← eq]
      have hp : p ∣ p^2 := ⟨p, pow_two p⟩
      exact dvd_add (dvd_add (hp.trans quad) (dvd_mul_left _ _)) root
    · intro other
      have diff : f.eval (a + p) - f.eval a - c * p^2 = f.derivative.eval a * p := by
        rw [← eq]
        ring
      have product := dvd_sub (dvd_sub other twice) quad
      rw [diff, pow_two] at product
      exact simple ((mul_dvd_mul_iff_right pn).mp product)
  · exact Or.inl ⟨root, twice⟩

#print axioms crossed_flex_directions
#print axioms two_lifts_simple

end OMA.SemiMagicCubes.WholeSquareHeronRankThreeDegreeAudit
