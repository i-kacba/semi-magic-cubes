import WholeSquareAffineMinorCredit
import WholeSquareThreeMixed

/-! The two ordinary axial Vandermondes remove the ramified loss
from the affine mixed-minor credit. -/
namespace OMA.SemiMagicCubes.WholeSquareAffineMinorExact

open ResearchClaims CompatibleGap WholeSquareMixedMinor WholeSquarePrimitiveFiniteness
open Polynomial

def rootSpacings (g : Grid ℤ) : ℤ :=
  vdm (fun i => g i 0) * vdm (g 0)

theorem cube_spacings (g : Grid ℤ) :
    vdm (fun i => g i 0^3) * vdm (fun j => g 0 j^3) = SixGaps.gapProduct g := by
  simp only [vdm,SixGaps.gapProduct,SixGaps.gap,SixGaps.transpose,Fin.prod_univ_three,
    indexPair,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

theorem root_spacings_dvd_gap_product (g : Grid ℤ) : rootSpacings g ∣ SixGaps.gapProduct g := by
  have f (x y : ℤ) : x-y ∣ x^3-y^3 := ⟨x^2+x*y+y^2, by ring⟩
  have d (a : Fin 3 → ℤ) : vdm a ∣ vdm (fun i => a i^3) := by
    unfold vdm
    exact mul_dvd_mul (mul_dvd_mul (f (a 1) (a 0)) (f (a 2) (a 0))) (f (a 2) (a 1))
  rw [←cube_spacings]
  exact mul_dvd_mul (d _) (d _)

theorem three_root_spacings {g : Grid ℤ} (hg : SortedRootGrid g)
    (units : ∀ i j, ¬ (3 : ℤ) ∣ g i j) {n : ℕ} (dv : (3 : ℤ)^n ∣ rootSpacings g) :
    (3 : ℤ)^n ∣ minor g := by
  obtain ⟨P, close⟩ := ThreeGapDeterminant.root_interpolation (Matrix.of g)
    (RootDeterminant.additiveCubes_of_sortedRootGrid hg) units n
  let F : Grid ℤ := fun i j => (P.eval (C (g i 0))).eval (g 0 j)
  have d := WholeSquareThreeMixed.minor_congr (N := 3^n) (g := g) (f := F) (fun i j => by
    rw [Nat.cast_pow]
    exact (pow_dvd_pow _ (Nat.le_succ n)).trans (close i j))
  have pol : (3 : ℤ)^n ∣ minor F := dv.trans (WholeSquareThreeMixed.polynomial_minor P _ _)
  rw [Nat.cast_pow] at d
  norm_num only [Nat.cast_ofNat] at d
  simpa only [sub_add_cancel] using dvd_add d pol

theorem common_dvd_root_spacings {g : Grid ℤ} {D r : ℤ} (common : ∀ i j, D ∣ g i j-r) :
    D^6 ∣ rootSpacings g := by
  have e (i j k l : Fin 3) : D ∣ g i j-g k l := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (common i j) (common k l)
  unfold rootSpacings vdm
  have row : D^3 ∣ (g 1 0-g 0 0)*(g 2 0-g 0 0)*(g 2 0-g 1 0) := by
    simpa only [pow_succ, pow_zero, one_mul] using
      mul_dvd_mul (mul_dvd_mul (e 1 0 0 0) (e 2 0 0 0)) (e 2 0 1 0)
  have col : D^3 ∣ (g 0 1-g 0 0)*(g 0 2-g 0 0)*(g 0 2-g 0 1) := by
    simpa only [pow_succ, pow_zero, one_mul] using
      mul_dvd_mul (mul_dvd_mul (e 0 1 0 0) (e 0 2 0 0)) (e 0 2 0 1)
  rw [show (6:ℕ)=3+3 by decide, pow_add]
  exact mul_dvd_mul row col

/-- Every common ordinary step contributes its full sixth power. -/
theorem grid_credit {g : Grid ℤ} (hg : g ∈ candidates) {D r : ℤ}
    (common : ∀ i j, D ∣ g i j-r) : D^6 ∣ minor g := by
  have old := WholeSquareAffineMinorCredit.grid_credit hg common
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p n hp h
  have div : (p:ℤ)^n ∣ D^6 := Int.natAbs_dvd_natAbs.mp (by simpa using h)
  have pp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hp3 : p = 3
  · subst p
    by_cases hn : n = 0
    · simp [hn]
    have dD : (3:ℤ) ∣ D := by
      apply pp.dvd_of_dvd_pow
      exact (dvd_pow_self _ hn).trans div
    have units (i j : Fin 3) : ¬ (3:ℤ) ∣ g i j := by
      intro z
      have rr : (3:ℤ) ∣ r := by
        have e := dvd_sub z (dD.trans (common i j))
        rwa [sub_sub_cancel] at e
      exact hg.2 3 Nat.prime_three fun k l => by
        change (3:ℤ) ∣ g k l
        simpa only [sub_add_cancel] using dvd_add (dD.trans (common k l)) rr
    exact Int.natAbs_dvd_natAbs.mpr
      (show (3:ℤ)^n ∣ minor g from three_root_spacings hg.1 units (div.trans (common_dvd_root_spacings common)))
      |> fun q => by simpa using q
  · have nz : ¬ (p:ℤ) ∣ 531441 := by
      rw [show (531441:ℤ)=3^12 by decide]
      intro d
      have d' : p ∣ 3 := by exact_mod_cast pp.dvd_of_dvd_pow d
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp d')
    have d := ((pp.coprime_iff_not_dvd.mpr nz).pow_left (m := n)).dvd_of_dvd_mul_left
      (div.trans old)
    simpa using Int.natAbs_dvd_natAbs.mpr d

#print axioms three_root_spacings
#print axioms grid_credit
#print axioms cube_spacings
#print axioms root_spacings_dvd_gap_product
#print axioms common_dvd_root_spacings

end OMA.SemiMagicCubes.WholeSquareAffineMinorExact
