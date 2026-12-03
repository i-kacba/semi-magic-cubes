import WholeSquareOffJChartLift
import WholeSquareOffJMinorForms
import WholeSquareOffJJetLinearization

/-! The characteristic-zero transfer interface for the reviewed ordered chart. -/

namespace OMA.SemiMagicCubes.OffJ

open PrimeSpectrum MvPolynomial
open scoped BigOperators

local instance : Fact (Nat.Prime 101) := ⟨field_prime⟩

def chartDiscriminant {B : Type*} [CommRing B] (a b c : B) : B :=
  (a ^ 3 + b ^ 3 - c ^ 3) ^ 2 - 4 * a ^ 3 * b ^ 3

/-- Inverting this product keeps the same ordered affine chart. The tangent
    pivot determinant is handled separately, since it comes from the jets. -/
def chartGuard {B : Type*} [CommRing B] {x : Fin 4 → B} (c : OrderedChart B x) : B :=
  let u := chartLineCoeff c.r
  (2 : B) * 3 * (∏ i : Fin 9, 3 * c.r i ^ 2) *
  (∏ i : Fin 6, u i 2 * (u i 2 ^ 3 - u i 0 ^ 3) * chartDiscriminant (u i 0) (u i 1) (u i 2) *
    (c.t (i, 1) - c.t (i, 0)) * (c.t (i, 2) - c.t (i, 1)) * (c.t (i, 2) - c.t (i, 0))) *
  (∏ i : Fin 6 × Fin 3,
    (c.t i * (u i.1 0 * c.z i ^ 2 - u i.1 2 * c.t i ^ 2)) *
      ∏ k : Fin 3, ((k.val + 1 : ℕ) : B) * c.z i ^ 2)

def OrderedChart.mapTo {B C : Type*} [CommRing B] [CommRing C] {x : Fin 4 → B}
    (c : OrderedChart B x) (f : B →+* C) : OrderedChart C (f ∘ x) where
  r := f ∘ c.r
  t := f ∘ c.t
  z := f ∘ c.z
  cube i := by
    simpa only [Function.comp_apply, map_pow, map_gridValues] using congrArg f (c.cube i)
  line i := by
    simpa only [Function.comp_apply, map_add, map_mul, map_chartLine, map_zero] using
      congrArg f (c.line i)
  fermat i := by
    simpa only [Function.comp_apply, map_pow, map_add, map_one, map_zero] using
      congrArg f (c.fermat i)

theorem chartGuard_map {B C : Type*} [CommRing B] [CommRing C] {x : Fin 4 → B}
    (c : OrderedChart B x) (f : B →+* C) : chartGuard (c.mapTo f) = f (chartGuard c) := by
  simp only [chartGuard, chartDiscriminant, OrderedChart.mapTo, map_mul, map_pow, map_sub, map_add,
    map_prod, map_natCast, map_ofNat, map_chartLine, Function.comp_apply]

theorem chartGuard_reduces_nonzero {B : Type*} [CommRing B] {x : Fin 4 → B}
    (c : OrderedChart B x) (red : B →+* F) (hr : c.hasResidue red) :
    red (chartGuard c) ≠ 0 := by
  have hline (i : Fin 6) (j : Fin 3) :
      red (chartLineCoeff c.r i j) = lineCoeff i j := by
    unfold chartLineCoeff lineCoeff
    rcases cellsOfLine i j with ⟨a, b⟩
    rw [map_mul, hr.1, hr.1]
  have ht (i : Fin 6) (j : Fin 3) : red (c.t (i, j)) = orderedPoints[i][j].1 :=
    (hr.2 (i, j)).1
  have hz (i : Fin 6) (j : Fin 3) : red (c.z (i, j)) = orderedPoints[i][j].2 :=
    (hr.2 (i, j)).2
  rcases residue_chart_denominators with ⟨h2, h3, hroots, hl, _⟩
  simp only [chartGuard, chartDiscriminant, map_mul, map_pow, map_sub, map_add, map_prod,
    map_natCast, map_ofNat, hline, hr.1, ht, hz]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) ?_) ?_) ?_
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => hroots i
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    obtain ⟨hc, hd, _, _⟩ := hl i 0
    obtain ⟨h01, h12⟩ := point_order i
    have hn {a b : F} (h : a.val < b.val) : b - a ≠ 0 :=
      sub_ne_zero.mpr fun he => (ne_of_gt h) (congrArg ZMod.val he)
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hd)
        (residue_line_discriminants i)) (hn h01)) (hn h12)) (hn (h01.trans h12))
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    obtain ⟨_, _, hdet, hlogs⟩ := hl i.1 i.2
    exact mul_ne_zero (mul_ne_zero (line_chart i.1 i.2).2.2.1 hdet)
      (Finset.prod_ne_zero_iff.mpr fun j _ => hlogs j)

/-- Localize the flat chart at the product of its verified denominators. -/
theorem exists_flat_chart_with_units :
    ∃ (B : Type) (_ : CommRing B) (f : Parameters →+* B) (red : B →+* F),
      f.Flat ∧ f.FinitePresentation ∧ red.comp f = specialParameters ∧
      ∃ chart : OrderedChart B (chartParameters f),
        chart.hasResidue red ∧ IsUnit (chartGuard chart) := by
  obtain ⟨B, hB, f, red, hf, hp, hred, c, hr⟩ := exists_flat_chart
  let d := chartGuard c
  let C := Localization.Away d
  let loc := algebraMap B C
  have hd : IsUnit (red d) := isUnit_iff_ne_zero.mpr (chartGuard_reduces_nonzero c red hr)
  let red' : C →+* F := IsLocalization.Away.lift d hd
  have hred' : red'.comp loc = red := IsLocalization.Away.lift_comp d hd
  have hflat : loc.Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat C (Submonoid.powers d))
  have hpres : loc.FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr (IsLocalization.Away.finitePresentation d)
  refine ⟨C, inferInstance, loc.comp f, red', hf.comp hflat, hpres.comp hp, ?_,
    c.mapTo loc, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, hred', hred]
  · have h (y : B) : red' (loc y) = red y := congrFun (congrArg DFunLike.coe hred') y
    simpa only [OrderedChart.hasResidue, OrderedChart.mapTo, Function.comp_apply, h] using hr
  · have h : IsUnit (loc (chartGuard c)) := IsLocalization.Away.algebraMap_isUnit d
    exact (chartGuard_map c loc).symm ▸ h

/-- The only jet-specific inputs here identify the tangent and residual
    polynomials of one integral ordered chart with their certified reductions. -/
theorem good_ordered_chart_open {B : Type} [CommRing B] (f : Parameters →+* B)
    (hf : f.Flat) (hp : f.FinitePresentation) (red : B →+* F)
    (c : OrderedChart B (chartParameters f)) (hr : c.hasResidue red)
    (J : Matrix (Fin 4) (Fin 4) B) (hJ : red.mapMatrix J = tangentPivot)
    (q g : Fin 8 → Directions B)
    (hq : ∀ i, map red (q i) = finiteQuadric i)
    (hg : ∀ i, map red (g i) = finiteCubic i) :
    ∃ d : Parameters, d ≠ 0 ∧ ∀ x : PrimeSpectrum Parameters, d ∉ x.asIdeal →
      ∃ y : PrimeSpectrum B, comap f y = x ∧
        chartGuard c * J.det * (selectedFromForms q g).det ∉ y.asIdeal := by
  apply principal_open_of_residue f hf hp red
  rw [map_mul, map_mul, red.map_det J, hJ]
  exact mul_ne_zero (mul_ne_zero (chartGuard_reduces_nonzero c red hr) tangent_det_ne_zero)
    (transfer_minor red _ (reduce_selected_forms red _ _ hq hg))

theorem parameterPolynomial_rat_ne_zero {d : Parameters} (hd : d ≠ 0) :
    map (Int.castRingHom ℚ) d ≠ 0 := by
  have hi : Function.Injective (map (Int.castRingHom ℚ) (σ := Fin 4)) :=
    map_injective _ Int.cast_injective
  simpa only [map_zero] using hi.ne hd

#print axioms chartGuard_reduces_nonzero
#print axioms exists_flat_chart_with_units
#print axioms good_ordered_chart_open
#print axioms parameterPolynomial_rat_ne_zero

end OMA.SemiMagicCubes.OffJ
