import WholeSquareOffJRank
import WholeSquareOffJJets
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Transfer of the certified minor to the generic point

The determinant is taken of the already certified selected matrix. Going down for
a flat chart preserves its nonvanishing above the generic point of the parameter ring.
-/

namespace OMA.SemiMagicCubes.OffJ

open PrimeSpectrum

local instance : Fact (Nat.Prime 101) := ⟨field_prime⟩

abbrev Parameters := MvPolynomial (Fin 4) ℤ

def specialParameters : Parameters →+* F :=
  MvPolynomial.eval₂Hom (Int.castRingHom F) (fun i => point[i])

theorem selected_det_ne_zero : selected.det ≠ 0 := by
  classical
  choose coeff hcoeff using macaulay_rank_35
  let B : Matrix (Fin 35) (Fin 35) F := fun i => coeff ((1 : Matrix (Fin 35) (Fin 35) F) i)
  have h : B * selected = 1 := by
    ext i j
    exact congrFun (hcoeff ((1 : Matrix (Fin 35) (Fin 35) F) i)) j
  intro hz
  have hd := congrArg Matrix.det h
  simp [Matrix.det_mul, hz] at hd

theorem tangent_det_ne_zero : tangentPivot.det ≠ 0 := by
  obtain ⟨B, h, _⟩ := tangent_pivot_invertible
  intro hz
  have hd := congrArg Matrix.det h
  simp [Matrix.det_mul, hz] at hd

/-- Every fixed affine chart coordinate used to divide in the ordered equations,
    and every scalar used in the coefficient-by-coefficient logarithm integral. -/
theorem residue_chart_denominators :
    (2 : F) ≠ 0 ∧ (3 : F) ≠ 0 ∧
    (∀ i : Fin 9, 3 * roots[i] ^ 2 ≠ 0) ∧
    (∀ (i : Fin 6) (j : Fin 3),
      let (t, z) := orderedPoints[i][j]
      lineCoeff i 2 ≠ 0 ∧ lineCoeff i 2 ^ 3 - lineCoeff i 0 ^ 3 ≠ 0 ∧
      lineCoeff i 0 * z ^ 2 - lineCoeff i 2 * t ^ 2 ≠ 0 ∧
      ∀ k : Fin 3, ((k.val + 1 : ℕ) : F) * z ^ 2 ≠ 0) ∧
    tangentPivot.det ≠ 0 := by
  refine ⟨by decide, by decide, (fun i => (root_chart i).2), ?_, tangent_det_ne_zero⟩
  intro i
  fin_cases i <;> decide

/-- The value-coordinate discriminant of every line is nonzero at the certificate point. -/
theorem residue_line_discriminants : ∀ i : Fin 6,
    (lineCoeff i 0 ^ 3 + lineCoeff i 1 ^ 3 - lineCoeff i 2 ^ 3) ^ 2 -
      4 * lineCoeff i 0 ^ 3 * lineCoeff i 1 ^ 3 ≠ 0 := by decide

theorem transfer_minor {B : Type*} [CommRing B]
    (red : B →+* F) (M : Matrix (Fin 35) (Fin 35) B)
    (hM : red.mapMatrix M = selected) :
    red M.det ≠ 0 := by
  rw [red.map_det, hM]
  exact selected_det_ne_zero

/-- A nonvanishing special-fiber section on a flat chart stays nonvanishing
    at a prime over the generic point of the base. -/
theorem generic_prime_of_residue {A B k : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [Field k] (f : A →+* B) (hf : f.Flat) (red : B →+* k)
    {g : B} (hg : red g ≠ 0) :
    ∃ q : PrimeSpectrum B, q.asIdeal.comap f = ⊥ ∧ g ∉ q.asIdeal := by
  let y : PrimeSpectrum B := ⟨RingHom.ker red, RingHom.ker_isPrime red⟩
  let x : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  have hxy : x ⤳ comap f y := (le_iff_specializes _ _).mp bot_le
  obtain ⟨q, hqy, hqx⟩ := hf.generalizingMap_comap hxy
  refine ⟨q, congrArg PrimeSpectrum.asIdeal hqx, ?_⟩
  intro hq
  exact hg ((le_iff_specializes _ _).mpr hqy hq)

/-- Rank is nonzero on the generic ordered chart whenever the integral matrix
    specializes entrywise to the certified matrix. -/
theorem generic_minor {B : Type*} [CommRing B] (f : Parameters →+* B) (hf : f.Flat)
    (red : B →+* F) (M : Matrix (Fin 35) (Fin 35) B)
    (hM : red.mapMatrix M = selected) :
    ∃ q : PrimeSpectrum B, q.asIdeal.comap f = ⊥ ∧ M.det ∉ q.asIdeal :=
  generic_prime_of_residue f hf red (transfer_minor red M hM)

/-- The prime over the zero ideal gives a characteristic-zero field in which
    the four parameter variables remain algebraically independent. -/
theorem field_of_generic_prime {B : Type} [CommRing B]
    (f : Parameters →+* B) (q : PrimeSpectrum B) (hq : q.asIdeal.comap f = ⊥)
    {g : B} (hg : g ∉ q.asIdeal) :
    ∃ (K : Type) (_ : Field K) (j : B →+* K),
      Function.Injective (j.comp f) ∧ j g ≠ 0 := by
  let K := FractionRing (B ⧸ q.asIdeal)
  let mk := Ideal.Quotient.mk q.asIdeal
  have hi : Function.Injective (algebraMap (B ⧸ q.asIdeal) K) := IsFractionRing.injective _ _
  refine ⟨K, inferInstance, (algebraMap _ K).comp mk, ?_, ?_⟩
  · apply hi.comp
    change Function.Injective (mk.comp f)
    rw [RingHom.injective_iff_ker_eq_bot]
    rw [← RingHom.comap_ker]
    simpa [mk] using hq
  · simpa only [RingHom.comp_apply, map_zero] using
      hi.ne (mt Ideal.Quotient.eq_zero_iff_mem.mp hg)

/-- A flat finitely presented chart with a good residue point has a principal
    open in the base covered by points on the nonvanishing locus. -/
theorem principal_open_of_residue {A B k : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [Field k] (f : A →+* B) (hf : f.Flat) (hp : f.FinitePresentation)
    (red : B →+* k) {g : B} (hg : red g ≠ 0) :
    ∃ d : A, d ≠ 0 ∧ ∀ x : PrimeSpectrum A, d ∉ x.asIdeal →
      ∃ q : PrimeSpectrum B, comap f q = x ∧ g ∉ q.asIdeal := by
  let : Algebra A B := f.toAlgebra
  let : Algebra.HasGoingDown A B :=
    Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mpr hf.generalizingMap_comap
  let : Algebra.FinitePresentation A B := RingHom.finitePresentation_algebraMap.mp hp
  let U : Set (PrimeSpectrum A) := comap f '' (basicOpen g : Set (PrimeSpectrum B))
  have ho : IsOpen U := isOpenMap_comap_of_hasGoingDown_of_finitePresentation _
    (isOpen_basicOpen)
  let x : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨q, hq, hn⟩ := generic_prime_of_residue f hf red hg
  have hqx : comap f q = x := PrimeSpectrum.ext hq
  have hx : x ∈ U := ⟨q, (mem_basicOpen _ _).mpr hn, hqx⟩
  obtain ⟨V, ⟨d, rfl⟩, hxd, hdU⟩ :=
    isTopologicalBasis_basic_opens.mem_nhds_iff.mp (ho.mem_nhds hx)
  refine ⟨d, ?_, ?_⟩
  · simpa [mem_basicOpen, x] using hxd
  · intro y hy
    obtain ⟨q, hqg, hqy⟩ := hdU ((mem_basicOpen _ _).mpr hy)
    exact ⟨q, hqy, (mem_basicOpen _ _).mp hqg⟩

#print axioms selected_det_ne_zero
#print axioms residue_chart_denominators
#print axioms residue_line_discriminants
#print axioms generic_minor
#print axioms field_of_generic_prime
#print axioms principal_open_of_residue

end OMA.SemiMagicCubes.OffJ
