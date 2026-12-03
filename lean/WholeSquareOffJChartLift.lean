import WholeSquareOffJGeneric
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RingHom.FinitePresentation

/-!
# Flat spreading out of the ordered chart

The roots are adjoined by monic equations and the affine denominators are
inverted. The fixed finite-field chart supplies the specialization of each
adjunction, so going down is available without a multivariate Hensel theorem.
-/

namespace OMA.SemiMagicCubes.OffJ

noncomputable section

open Polynomial
open scoped BigOperators Ring

local instance : Fact (Nat.Prime 101) := ⟨field_prime⟩

private theorem adjoinFin (n : ℕ) {R : Type} [CommRing R] (red : R →+* F)
    (p : Fin n → R[X]) (a : Fin n → F)
    (hm : ∀ i, (p i).Monic) (ha : ∀ i, (p i).eval₂ red (a i) = 0) :
    ∃ (B : Type) (_ : CommRing B) (f : R →+* B) (s : B →+* F),
      f.Flat ∧ f.FinitePresentation ∧ s.comp f = red ∧
      ∃ x : Fin n → B, ∀ i, (p i).eval₂ f (x i) = 0 ∧ s (x i) = a i := by
  induction n generalizing R with
  | zero =>
    exact ⟨R, ‹CommRing R›, RingHom.id R, red, RingHom.Flat.id R,
      (RingHom.finitePresentation_algebraMap).mpr inferInstance, rfl,
      Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let g := p 0
    let u := AdjoinRoot.of g
    let r := AdjoinRoot.lift red (a 0) (ha 0)
    have hru : r.comp u = red := AdjoinRoot.lift_comp_of _
    have hu : u.Flat := by
      change (algebraMap R (AdjoinRoot g)).Flat
      rw [RingHom.flat_algebraMap_iff]
      let := (hm 0).free_adjoinRoot
      exact Module.Flat.of_free
    have hup : u.FinitePresentation := by
      change (algebraMap R (AdjoinRoot g)).FinitePresentation
      rw [RingHom.finitePresentation_algebraMap]
      infer_instance
    obtain ⟨B, hB, f, s, hf, hfp, hsf, x, hx⟩ := ih r (fun i => (p i.succ).map u)
      (fun i => a i.succ) (fun i => (hm i.succ).map u) (fun i => by
        rw [Polynomial.eval₂_map, hru]
        exact ha i.succ)
    refine ⟨B, hB, f.comp u, s, hu.comp hf, hfp.comp hup, ?_,
      Fin.cases (f (AdjoinRoot.root g)) x, ?_⟩
    · rw [← RingHom.comp_assoc, hsf, hru]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change g.eval₂ (f.comp u) (f (AdjoinRoot.root g)) = 0 ∧
          s (f (AdjoinRoot.root g)) = a 0
        constructor
        · rw [← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
        · rw [← RingHom.comp_apply, hsf]
          exact AdjoinRoot.lift_root _
      · simpa only [Fin.cases_succ, Polynomial.eval₂_map] using hx j

/-- Adjoin a finite family of monic roots with prescribed residues. -/
private theorem adjoinFamily {I R : Type} [Fintype I] [CommRing R] (red : R →+* F)
    (p : I → R[X]) (a : I → F)
    (hm : ∀ i, (p i).Monic) (ha : ∀ i, (p i).eval₂ red (a i) = 0) :
    ∃ (B : Type) (_ : CommRing B) (f : R →+* B) (s : B →+* F),
      f.Flat ∧ f.FinitePresentation ∧ s.comp f = red ∧
      ∃ x : I → B, ∀ i, (p i).eval₂ f (x i) = 0 ∧ s (x i) = a i := by
  classical
  let e := Fintype.equivFin I
  obtain ⟨B, hB, f, s, hf, hfp, hsf, x, hx⟩ := adjoinFin (Fintype.card I) red
    (fun i => p (e.symm i)) (fun i => a (e.symm i))
    (fun i => hm (e.symm i)) (fun i => ha (e.symm i))
  exact ⟨B, hB, f, s, hf, hfp, hsf, x ∘ e,
    fun i => by simpa only [Equiv.symm_apply_apply, Function.comp_apply] using hx (e i)⟩

def chartLineCoeff {R : Type*} [CommRing R] (r : Fin 9 → R) (i : Fin 6) (j : Fin 3) : R :=
  let (a, b) := cellsOfLine i j
  r a * r b

private def lead {R : Type*} [CommRing R] (a c : R) : R := c ^ 3 - a ^ 3

/-- The monic equation after substituting T = (c³-a³)t in the affine line cubic. -/
private def monicLine {R : Type*} [CommRing R] (a b c : R) : R[X] :=
  X ^ 3 + (C (-3 * a ^ 2 * b) * X ^ 2 +
    C (lead a c * (-3 * a * b ^ 2)) * X + C (lead a c ^ 2 * (c ^ 3 - b ^ 3)))

private theorem monicLine_monic {R : Type*} [CommRing R] (a b c : R) :
    (monicLine a b c).Monic := by
  unfold monicLine
  apply Polynomial.monic_X_pow_add
  compute_degree
  decide

private theorem monicLine_eval {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b c : R) (t : S) :
    (monicLine a b c).eval₂ f (lead (f a) (f c) * t) =
      lead (f a) (f c) ^ 2 *
        (f c ^ 3 * (t ^ 3 + 1) - (f a * t + f b) ^ 3) := by
  simp only [monicLine, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  simp only [lead, map_mul, map_pow, map_sub, map_neg, map_ofNat]
  ring

private theorem localizeUnits {I R : Type} [Fintype I] [CommRing R]
    (red : R →+* F) (u : I → R) (hu : ∀ i, red (u i) ≠ 0) :
    ∃ (B : Type) (_ : CommRing B) (f : R →+* B) (s : B →+* F),
      f.Flat ∧ f.FinitePresentation ∧ s.comp f = red ∧ ∀ i, IsUnit (f (u i)) := by
  let d := ∏ i, u i
  have hd : IsUnit (red d) := by
    rw [isUnit_iff_ne_zero]
    simpa [d, map_prod] using Finset.prod_ne_zero_iff.mpr (fun i _ => hu i)
  let B := Localization.Away d
  let f := algebraMap R B
  let s : B →+* F := IsLocalization.Away.lift d hd
  refine ⟨B, inferInstance, f, s, ?_, ?_, IsLocalization.Away.lift_comp d hd, ?_⟩
  · exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B (Submonoid.powers d))
  · exact RingHom.finitePresentation_algebraMap.mpr (IsLocalization.Away.finitePresentation d)
  · intro i
    exact IsLocalization.Away.isUnit_of_dvd d (Finset.dvd_prod_of_mem u (Finset.mem_univ i))

structure OrderedChart (B : Type*) [CommRing B] (x : Fin 4 → B) where
  r : Fin 9 → B
  t : Fin 6 × Fin 3 → B
  z : Fin 6 × Fin 3 → B
  cube (i : Fin 9) : r i ^ 3 = (gridValues (1 : B) (x 0) (x 1) (x 2) (x 3))[i]
  line (i : Fin 6 × Fin 3) : chartLineCoeff r i.1 0 * t i +
    chartLineCoeff r i.1 1 + chartLineCoeff r i.1 2 * z i = 0
  fermat (i : Fin 6 × Fin 3) : t i ^ 3 + 1 + z i ^ 3 = 0

def chartParameters {B : Type*} [CommRing B] (f : Parameters →+* B) (i : Fin 4) : B :=
  f (MvPolynomial.X i)

def OrderedChart.hasResidue {B : Type*} [CommRing B] {x : Fin 4 → B}
    (c : OrderedChart B x) (red : B →+* F) : Prop :=
  (∀ i, red (c.r i) = roots[i]) ∧ (∀ i : Fin 6 × Fin 3,
    red (c.t i) = orderedPoints[i.1][i.2].1 ∧ red (c.z i) = orderedPoints[i.1][i.2].2)

theorem map_chartLine {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (r : Fin 9 → R) (i : Fin 6) (j : Fin 3) :
    f (chartLineCoeff r i j) = chartLineCoeff (f ∘ r) i j := by
  unfold chartLineCoeff
  rcases cellsOfLine i j with ⟨a, b⟩
  exact map_mul f (r a) (r b)

theorem map_gridValues {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b c d : R) (i : Fin 9) :
    f (gridValues (1 : R) a b c d)[i] =
      (gridValues (1 : S) (f a) (f b) (f c) (f d))[i] := by
  fin_cases i <;> simp [gridValues]

private theorem recoverPoint {B : Type*} [CommRing B] (a b c w : B)
    (hL : IsUnit (lead a c)) (hC : IsUnit c)
    (hw : (monicLine a b c).eval₂ (RingHom.id _) w = 0) :
    let t := (lead a c)⁻¹ʳ * w
    let z := c⁻¹ʳ * (-(a * t + b))
    lead a c * t = w ∧ c * z = -(a * t + b) ∧ t ^ 3 + 1 + z ^ 3 = 0 := by
  dsimp only
  set t := (lead a c)⁻¹ʳ * w
  set z := c⁻¹ʳ * (-(a * t + b))
  have ht : lead a c * t = w := Ring.mul_inverse_cancel_left _ _ hL
  have hz : c * z = -(a * t + b) := Ring.mul_inverse_cancel_left _ _ hC
  refine ⟨ht, hz, ?_⟩
  have he := monicLine_eval (RingHom.id B) a b c t
  simp only [RingHom.id_apply] at he
  rw [ht, hw] at he
  have hl : c ^ 3 * (t ^ 3 + 1) - (a * t + b) ^ 3 = 0 :=
    (hL.pow 2).mul_left_cancel (by simpa only [mul_zero] using he.symm)
  have hz3 := congrArg (fun x : B => x ^ 3) hz
  apply (hC.pow 3).mul_left_cancel
  rw [mul_zero]
  linear_combination hl + hz3

/-- The actual ordered coordinates lift to a flat finitely presented chart
    over the integral ring of four independent value parameters. -/
theorem exists_flat_chart :
    ∃ (B : Type) (_ : CommRing B) (f : Parameters →+* B) (red : B →+* F),
      f.Flat ∧ f.FinitePresentation ∧ red.comp f = specialParameters ∧
      ∃ chart : OrderedChart B (chartParameters f), chart.hasResidue red := by
  let x : Fin 4 → Parameters := MvPolynomial.X
  let P (i : Fin 9) : Parameters[X] :=
    X ^ 3 - C (gridValues (1 : Parameters) (x 0) (x 1) (x 2) (x 3))[i]
  have hP (i : Fin 9) : (P i).eval₂ specialParameters roots[i] = 0 := by
    simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    rw [map_gridValues]
    simp only [x, specialParameters, MvPolynomial.eval₂Hom_X']
    exact sub_eq_zero.mpr (root_chart i).1
  obtain ⟨R, hR, f, red, hf, hfp, hred, r, hr⟩ :=
    adjoinFamily specialParameters P (fun i => roots[i])
      (fun i => monic_X_pow_sub_C _ (by decide)) hP
  let c := chartLineCoeff r
  have hc (i : Fin 6) (j : Fin 3) : red (c i j) = lineCoeff i j := by
    rw [map_chartLine]
    have h : red ∘ r = fun i => roots[i] := funext fun i => (hr i).2
    rw [h]
    rfl
  let L (i : Fin 6) := lead (c i 0) (c i 2)
  let W (i : Fin 6 × Fin 3) : R[X] := monicLine (c i.1 0) (c i.1 1) (c i.1 2)
  let wF (i : Fin 6 × Fin 3) : F :=
    lead (lineCoeff i.1 0) (lineCoeff i.1 2) * orderedPoints[i.1][i.2].1
  have hW (i : Fin 6 × Fin 3) : (W i).eval₂ red (wF i) = 0 := by
    dsimp only [W, wF]
    simp only [← hc i.1 0, ← hc i.1 2]
    rw [monicLine_eval]
    simp only [hc]
    let t0 := orderedPoints[i.1][i.2].1
    let z0 := orderedPoints[i.1][i.2].2
    have hF : t0 ^ 3 + 1 + z0 ^ 3 = 0 := (line_chart i.1 i.2).1
    have hline : lineCoeff i.1 2 * z0 = -(lineCoeff i.1 0 * t0 + lineCoeff i.1 1) :=
      eq_neg_of_add_eq_zero_right (line_chart i.1 i.2).2.1
    have h := congrArg (fun x : F => x ^ 3) hline
    have he : lineCoeff i.1 2 ^ 3 * (t0 ^ 3 + 1) -
        (lineCoeff i.1 0 * t0 + lineCoeff i.1 1) ^ 3 = 0 := by
      linear_combination hF * lineCoeff i.1 2 ^ 3 - h
    change lead (lineCoeff i.1 0) (lineCoeff i.1 2) ^ 2 *
      (lineCoeff i.1 2 ^ 3 * (t0 ^ 3 + 1) -
        (lineCoeff i.1 0 * t0 + lineCoeff i.1 1) ^ 3) = 0
    rw [he, mul_zero]
  obtain ⟨S, hS, g, redS, hg, hgp, hSr, w, hw⟩ :=
    adjoinFamily red W wF (fun _ => monicLine_monic _ _ _) hW
  let d (i : Fin 6) := g (c i 2 * L i)
  have hd (i : Fin 6) : redS (d i) ≠ 0 := by
    change (redS.comp g) (c i 2 * L i) ≠ 0
    rw [hSr, map_mul]
    simp only [L, lead, map_sub, map_pow, hc]
    have h1 := (residue_chart_denominators.2.2.2.1 i 0)
    exact mul_ne_zero h1.1 h1.2.1
  obtain ⟨B, hB, j, redB, hj, hjp, hBj, hu⟩ := localizeUnits redS d hd
  let m := j.comp g
  let fB := m.comp f
  have hBm : redB.comp m = red := by rwa [← RingHom.comp_assoc, hBj]
  let s (i : Fin 6) (k : Fin 3) := m (c i k)
  let rB : Fin 9 → B := m ∘ r
  have hs (i : Fin 6) (k : Fin 3) : s i k = chartLineCoeff rB i k := map_chartLine m r i k
  have hU (i : Fin 6) : IsUnit (s i 2 * lead (s i 0) (s i 2)) := by
    simpa [s, m, d, L, lead] using hu i
  have hC (i : Fin 6) : IsUnit (s i 2) := (IsUnit.mul_iff.mp (hU i)).1
  have hL (i : Fin 6) : IsUnit (lead (s i 0) (s i 2)) := (IsUnit.mul_iff.mp (hU i)).2
  let t (i : Fin 6 × Fin 3) := (lead (s i.1 0) (s i.1 2))⁻¹ʳ * j (w i)
  let z (i : Fin 6 × Fin 3) := (s i.1 2)⁻¹ʳ * (-(s i.1 0 * t i + s i.1 1))
  have hpoint (i : Fin 6 × Fin 3) :
      lead (s i.1 0) (s i.1 2) * t i = j (w i) ∧
        s i.1 2 * z i = -(s i.1 0 * t i + s i.1 1) ∧ t i ^ 3 + 1 + z i ^ 3 = 0 := by
    apply recoverPoint _ _ _ _ (hL _) (hC _)
    have he := congrArg j (hw i).1
    rw [Polynomial.hom_eval₂, map_zero] at he
    dsimp only [W] at he
    simp only [monicLine, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at he ⊢
    simpa only [s, m, RingHom.comp_apply, RingHom.id_apply,
      map_neg, map_ofNat, map_sub, map_pow, map_mul, lead] using he
  refine ⟨B, hB, fB, redB, hf.comp (hg.comp hj), (hjp.comp hgp).comp hfp, ?_,
    ⟨rB, t, z, ?_, ?_, fun i => (hpoint i).2.2⟩, ?_⟩
  · rw [← RingHom.comp_assoc, hBm, hred]
  · intro i
    have he : r i ^ 3 = (gridValues (1 : R) (f (x 0)) (f (x 1)) (f (x 2)) (f (x 3)))[i] := by
      have hh := (hr i).1
      simp only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at hh
      rw [map_gridValues] at hh
      exact sub_eq_zero.mp hh
    simpa only [rB, Function.comp_apply, chartParameters, fB, RingHom.comp_apply, x,
      map_pow, map_gridValues] using congrArg m he
  · intro i
    simp only [← hs]
    rw [(hpoint i).2.1, add_neg_cancel]
  · constructor
    · intro i
      change (redB.comp m) (r i) = roots[i]
      rw [hBm, (hr i).2]
    · intro i
      have hrs (k : Fin 3) : redB (s i.1 k) = lineCoeff i.1 k := by
        change (redB.comp m) (c i.1 k) = _
        rw [hBm, hc]
      have ht := congrArg redB (hpoint i).1
      have hz := congrArg redB (hpoint i).2.1
      simp only [map_mul, lead, map_sub, map_pow, hrs, ← RingHom.comp_apply, hBj, (hw i).2] at ht
      have ht' : redB (t i) = orderedPoints[i.1][i.2].1 := by
        refine mul_left_cancel₀ (residue_chart_denominators.2.2.2.1 i.1 i.2).2.1 ?_
        exact ht
      simp only [map_mul, map_neg, map_add, hrs, ht'] at hz
      have hline := (line_chart i.1 i.2).2.1
      exact ⟨ht', mul_left_cancel₀ (residue_chart_denominators.2.2.2.1 i.1 i.2).1
        (hz.trans (eq_neg_of_add_eq_zero_right hline).symm)⟩

#print axioms exists_flat_chart

end

end OMA.SemiMagicCubes.OffJ
