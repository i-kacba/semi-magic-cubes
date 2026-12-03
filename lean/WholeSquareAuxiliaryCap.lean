import WholeSquareAllSplitLocal
import WholeSquareSplitCorner

/-! Arithmetic limits of an auxiliary form taken from the determinant pencil. -/
namespace OMA.SemiMagicCubes.WholeSquareAuxiliaryCap

open ResearchClaims
open WholeSquareMixedMinor (minor m)

/-- Intersecting the unrestricted pencil with congruence modulo `v` has this exact image. -/
theorem pencil_image (K D v z : ℤ) :
    ((∃ a b : ℤ, z = a*K + b*D) ∧ v ∣ z) ↔
      lcm v (Int.gcd K D : ℤ) ∣ z := by
  constructor
  · rintro ⟨⟨a,b,rfl⟩,hd⟩
    exact lcm_dvd hd (dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _))
  · intro h
    obtain ⟨c,hc⟩ := (dvd_lcm_right v (Int.gcd K D : ℤ)).trans h
    refine ⟨⟨c * Int.gcdA K D, c * Int.gcdB K D, ?_⟩, (dvd_lcm_left _ _).trans h⟩
    rw [hc, Int.gcd_eq_gcd_ab]
    ring

def nonconstant31 : Grid (ZMod 31) := ![![1,17,11],![1,17,24],![4,8,6]]
def deep31 : Grid (ZMod 31) := WholeSquareAllSplitLocal.branch 5

/-- Powers divisible by three erase the phases. At all other powers this
determinant is a unit on the deep split model. -/
theorem deep_power_det {R : Type} [CommRing R] (z : R) (n : ℕ) :
    (Matrix.of fun i j => (WholeSquareAllSplitLocal.branch z i j)^n).det =
      (2 : R)^n * (3 : R)^n * (z^n-1)^2 := by
  simp [Matrix.det_fin_three, WholeSquareAllSplitLocal.branch, mul_pow]
  ring

theorem deep_power_unit (n : ℕ) (hn : ¬ 3 ∣ n) :
    (Matrix.of fun i j => (deep31 i j)^n).det ≠ 0 := by
  rw [deep31, deep_power_det]
  have hp : (5 : ZMod 31)^n ≠ 1 := by
    have eq : n = n % 3 + 3 * (n / 3) := by omega
    have base : (5 : ZMod 31)^3 = 1 := by decide
    have red : (5 : ZMod 31)^n = (5 : ZMod 31)^(n % 3) := by
      conv_lhs => rw [eq]
      rw [pow_add, pow_mul, base, one_pow, mul_one]
    have hpos : n % 3 ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
    rw [red]
    have cases : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases cases with h | h <;> rw [h] <;> decide
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
    (pow_ne_zero _ (sub_ne_zero.mpr hp))

theorem model_pencils :
    minor nonconstant31 = 1 ∧ (Matrix.of nonconstant31).det = 5 ∧
      minor deep31 = 1 ∧ (Matrix.of deep31).det = 3 := by decide +kernel

/-- The two pencil evaluations detect every nonzero vector of coefficients. -/
theorem pencil_not_both_zero (a b : ZMod 31) (hne : a ≠ 0 ∨ b ≠ 0) :
    a*minor nonconstant31 + b*(Matrix.of nonconstant31).det ≠ 0 ∨
      a*minor deep31 + b*(Matrix.of deep31).det ≠ 0 := by
  obtain ⟨k₁,d₁,k₂,d₂⟩ := model_pencils
  rw [k₁,d₁,k₂,d₂]
  by_contra! h
  obtain ⟨h₁,h₂⟩ := h
  have z : (2 : ZMod 31)*b = 0 := by linear_combination h₁-h₂
  have bz := (mul_eq_zero.mp z).resolve_left (by decide)
  have az : a = 0 := by simpa [bz] using h₁
  exact hne.elim (fun h => h az) (fun h => h bz)

def entryMinor {R : Type} [CommRing R] (g : Grid R) (r c : Fin 3) : R :=
  let i := (indexPair r).1
  let k := (indexPair r).2
  let j := (indexPair c).1
  let l := (indexPair c).2
  g i j * g k l - g i l * g k j

/-- Every fixed two-by-two root minor is a unit on at least one of the two models. -/
theorem entry_minor_test : ∀ r c : Fin 3,
    entryMinor nonconstant31 r c ≠ 0 ∨ entryMinor deep31 r c ≠ 0 := by decide +kernel

theorem additive_square_det {R : Type} [CommRing R] (A B : Fin 3 → R) :
    (Matrix.of fun i j => (A i + B j)^2).det =
      -2 * WholeSquareInertNonunitControl.gapProduct (Matrix.of fun i j => A i + B j) := by
  simp only [Matrix.det_fin_three, WholeSquareInertNonunitControl.gapProduct, Matrix.of_apply]
  ring

theorem additive_det_zero {R : Type} [CommRing R] (A B : Fin 3 → R) :
    (Matrix.of fun i j => A i + B j).det = 0 := by
  simp only [Matrix.det_fin_three, Matrix.of_apply]
  ring

#print axioms pencil_image
#print axioms deep_power_det
#print axioms deep_power_unit
#print axioms model_pencils
#print axioms pencil_not_both_zero
#print axioms entry_minor_test
#print axioms additive_det_zero
#print axioms additive_square_det

end OMA.SemiMagicCubes.WholeSquareAuxiliaryCap
