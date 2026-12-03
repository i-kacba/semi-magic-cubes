import WholeSquareOffJTransfer
import Mathlib.FieldTheory.Finite.Basic

/-! The tangent pivot specializes by the order-one logarithm formula. -/

namespace OMA.SemiMagicCubes.OffJ

open scoped Ring BigOperators

local instance : Fact (Nat.Prime 101) := ⟨field_prime⟩

private def cellDirection (i : Fin 9) (j : Fin 4) : ℤ :=
  let e (k : Fin 4) : ℤ := if j = k then 1 else 0
  (gridValues 0 (e 0) (e 1) (e 2) (e 3))[i]

def pointDet {R : Type*} [CommRing R] (r : Fin 9 → R) (i : Fin 6)
    (t z : R) : R :=
  chartLineCoeff r i 0 * z ^ 2 - chartLineCoeff r i 2 * t ^ 2

/-- First coefficient of the pulled-back logarithm in one coordinate direction.
    The line equation gives its numerator after the factor z² cancels. -/
def tangentEntry {R : Type*} [CommRing R] (invUnit : R → R) (r : Fin 9 → R)
    (i : Fin 6) (t z : R) (j : Fin 4) : R :=
  let dr (k : Fin 9) := invUnit (3 * r k ^ 2) * (cellDirection k j : R)
  let du (k : Fin 3) :=
    let p := cellsOfLine i k
    dr p.1 * r p.2 + r p.1 * dr p.2
  let l := du 0 * t + du 1 + du 2 * z
  (-l) * invUnit (pointDet r i t z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem finite_tangent_formula : ∀ i j : Fin 4,
    let k : Fin 12 := i.castLE (by decide)
    let p := orderedPoints[logLine k][logPoint k]
    tangentEntry (fun a : F => a ^ 99) (fun a => roots[a]) (logLine k) p.1 p.2 j =
      tangentPivot i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem inv_eq_pow (a : F) : a⁻¹ = a ^ 99 := by
  by_cases h : a = 0
  · simp [h]
  · apply mul_left_cancel₀ h
    rw [mul_inv_cancel₀ h, ← pow_succ' a 99]
    exact (ZMod.pow_card_sub_one_eq_one h).symm

noncomputable def orderedTangentPivot {B : Type*} [CommRing B] {x : Fin 4 → B}
    (c : OrderedChart B x) : Matrix (Fin 4) (Fin 4) B :=
  fun i j =>
    let k : Fin 12 := i.castLE (by decide)
    let p := (logLine k, logPoint k)
    tangentEntry Ring.inverse c.r p.1 (c.t p) (c.z p) j

private theorem specialize_inverse {B : Type*} [CommRing B] (red : B →+* F)
    {a : B} (h : IsUnit a) :
    red (a⁻¹ʳ) = (red a)⁻¹ := by
  have hn := isUnit_iff_ne_zero.mp (h.map red)
  apply mul_left_cancel₀ hn
  rw [← map_mul, Ring.mul_inverse_cancel _ h, map_one, mul_inv_cancel₀ hn]

private theorem tangentEntry_map {R : Type*} [CommRing R] (red : R →+* F)
    (r : Fin 9 → R) (i : Fin 6) (t z : R) (j : Fin 4)
    (hr : ∀ k, IsUnit (3 * r k ^ 2)) (hd : IsUnit (pointDet r i t z)) :
    red (tangentEntry Ring.inverse r i t z j) =
      tangentEntry Inv.inv (red ∘ r) i (red t) (red z) j := by
  have du (a : Fin 3) :
      red (chartLineCoeff r i a) = chartLineCoeff (red ∘ r) i a := by
    unfold chartLineCoeff
    rcases cellsOfLine i a with ⟨_, _⟩
    apply map_mul
  have hδ : red (pointDet r i t z) = pointDet (red ∘ r) i (red t) (red z) := by
    simp [pointDet, du]
  have hi (k : Fin 9) :
      red ((3 * r k ^ 2)⁻¹ʳ) = (3 * (red (r k)) ^ 2)⁻¹ := by
    rw [specialize_inverse red (hr k), map_mul, map_pow, map_ofNat]
  simp only [tangentEntry, map_neg, map_mul, map_add, map_intCast, hi,
    specialize_inverse red hd, hδ, Function.comp_apply]

theorem tangentPivot_specializes {B : Type*} [CommRing B] {x : Fin 4 → B}
    (c : OrderedChart B x) (red : B →+* F) (hr : c.hasResidue red)
    (hu : ∀ k, IsUnit (3 * c.r k ^ 2))
    (hd : ∀ p : Fin 6 × Fin 3, IsUnit (pointDet c.r p.1 (c.t p) (c.z p))) :
    red.mapMatrix (orderedTangentPivot c) = tangentPivot := by
  ext i j
  let k : Fin 12 := i.castLE (by decide)
  let p := (logLine k, logPoint k)
  change red (tangentEntry Ring.inverse c.r p.1 (c.t p) (c.z p) j) = tangentPivot i j
  rw [tangentEntry_map red c.r p.1 (c.t p) (c.z p) j hu (hd p)]
  rw [show red ∘ c.r = (fun a => roots[a]) from funext hr.1, (hr.2 p).1, (hr.2 p).2]
  rw [show (Inv.inv : F → F) = (fun a => a ^ 99) from funext inv_eq_pow]
  exact finite_tangent_formula i j

theorem tangent_denominators_are_units {B : Type*} [CommRing B] {x : Fin 4 → B}
    (c : OrderedChart B x) (h : IsUnit (chartGuard c)) :
    (∀ k, IsUnit (3 * c.r k ^ 2)) ∧
      (∀ p : Fin 6 × Fin 3, IsUnit (pointDet c.r p.1 (c.t p) (c.z p))) := by
  unfold chartGuard at h
  obtain ⟨hl, hp⟩ := IsUnit.mul_iff.mp h
  have hs := (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hl).1).2
  constructor
  · intro k
    exact isUnit_of_dvd_unit
      (Finset.dvd_prod_of_mem (fun i : Fin 9 => 3 * c.r i ^ 2) (Finset.mem_univ k)) hs
  · intro p
    have hpt := isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (Finset.mem_univ p)) hp
    exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hpt).1).2

/-- The tangent pivot specializes by its explicit formula. The two remaining
    specialization premises are the higher corrected jet polynomials. -/
theorem certified_chart_open {B : Type} [CommRing B] (f : Parameters →+* B)
    (hf : f.Flat) (hp : f.FinitePresentation) (red : B →+* F)
    (c : OrderedChart B (chartParameters f)) (hr : c.hasResidue red)
    (hu : IsUnit (chartGuard c)) (q g : Fin 8 → Directions B)
    (hq : ∀ i, MvPolynomial.map red (q i) = finiteQuadric i)
    (hg : ∀ i, MvPolynomial.map red (g i) = finiteCubic i) :
    ∃ d : Parameters, d ≠ 0 ∧ ∀ x : PrimeSpectrum Parameters, d ∉ x.asIdeal →
      ∃ y : PrimeSpectrum B, PrimeSpectrum.comap f y = x ∧
        chartGuard c * (orderedTangentPivot c).det * (selectedFromForms q g).det ∉ y.asIdeal := by
  obtain ⟨hroots, hpoints⟩ := tangent_denominators_are_units c hu
  exact good_ordered_chart_open f hf hp red c hr (orderedTangentPivot c)
    (tangentPivot_specializes c red hr hroots hpoints) q g hq hg

#print axioms finite_tangent_formula
#print axioms tangentPivot_specializes
#print axioms certified_chart_open

end OMA.SemiMagicCubes.OffJ
