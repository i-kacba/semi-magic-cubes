import SixGapSharpness
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! The simultaneous reduction budget of the nine corner parameters. -/
namespace OMA.SemiMagicCubes.WholeSquarePivotDenominatorBalance

open Finset

abbrev I := Fin 3
abbrev Grid := I → I → ℤ

def gaps (x : I → ℤ) (i : I) := (x (i + 1) - x i) * (x (i + 2) - x i)
def vandermonde (x : I → ℤ) := (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)
def delta (F : Grid) := vandermonde (fun i => F i 0) * vandermonde (F 0)

def numerator (F : Grid) (i j : I) :=
  gaps (fun k => F k j) i * gaps (F i) j

def arms (F : Grid) (i j : I) :=
  (F i (j + 1) * F i (j + 2)) * (F (i + 1) j * F (i + 2) j)

def parameter (F : Grid) (i j : I) := Rat.divInt (numerator F i j) (arms F i j)

def loss (F : Grid) (i j : I) := Int.gcd (arms F i j) (numerator F i j)

theorem arms_pos {F : Grid} (pos : ∀ i j, 0 < F i j) (i j : I) : 0 < arms F i j := by
  unfold arms
  exact mul_pos (mul_pos (pos ..) (pos ..)) (mul_pos (pos ..) (pos ..))

private theorem additive_sub {F : Grid} (h : SixGapSharpness.IsAdditive F)
    (i j k l : I) : F k j - F i j = F k l - F i l := by
  have a := h k j
  have b := h i j
  have c := h k l
  have d := h i l
  omega

private theorem gap_product (x : I → ℤ) :
    (∏ i, gaps x i) = -(vandermonde x)^2 := by
  rw [Fin.prod_univ_three]
  change ((x 1 - x 0) * (x 2 - x 0)) * ((x 2 - x 1) * (x 0 - x 1)) *
    ((x 0 - x 2) * (x 1 - x 2)) = -((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1))^2
  ring

theorem numerator_product {F : Grid} (h : SixGapSharpness.IsAdditive F) :
    (∏ i, ∏ j, numerator F i j) = delta F ^ 6 := by
  let r : I → ℤ := fun i => F i 0
  let c : I → ℤ := F 0
  have eq (i j : I) : numerator F i j = gaps r i * gaps c j := by
    unfold numerator gaps r c
    have a k := additive_sub h i j k 0
    have b k : F i k - F i j = F 0 k - F 0 j := by
      have e := h i k
      have f := h i j
      omega
    rw [a, a, b, b]
  simp_rw [eq]
  calc
    (∏ i, ∏ j, gaps r i * gaps c j) = ((∏ i, gaps r i) * (∏ j, gaps c j))^3 := by
      simp only [Fin.prod_univ_three]
      ring
    _ = delta F ^ 6 := by
      rw [gap_product, gap_product]
      change (-(vandermonde r)^2 * -(vandermonde c)^2)^3 =
        (vandermonde r * vandermonde c)^6
      ring

theorem arm_product (F : Grid) :
    (∏ i, ∏ j, arms F i j) = (∏ i, ∏ j, F i j)^4 := by
  have h01 : (0 : I) + 1 = 1 := rfl
  have h02 : (0 : I) + 2 = 2 := rfl
  have h11 : (1 : I) + 1 = 2 := rfl
  have h12 : (1 : I) + 2 = 0 := rfl
  have h21 : (2 : I) + 1 = 0 := rfl
  have h22 : (2 : I) + 2 = 1 := rfl
  simp only [Fin.prod_univ_three, arms, h01, h02, h11, h12, h21, h22]
  ring

theorem value_balance {F : Grid} (h : SixGapSharpness.IsAdditive F) :
    (∏ i, ∏ j, parameter F i j) = (delta F : ℚ)^6 / (∏ i, ∏ j, (F i j : ℚ))^4 := by
  simp only [parameter, Rat.divInt_eq_div, Finset.prod_div_distrib, ← Int.cast_prod,
    ← Int.cast_pow, numerator_product h, arm_product]

theorem root_balance (u : Grid) (h : SixGapSharpness.IsAdditive (fun i j => u i j ^ 3)) :
    (∏ i, ∏ j, parameter (fun k l => u k l ^ 3) i j) =
      (delta (fun k l => u k l ^ 3) : ℚ)^6 / (∏ i, ∏ j, (u i j : ℚ))^12 := by
  rw [value_balance h]
  push_cast
  simp only [Finset.prod_pow, ← pow_mul]

theorem loss_balance {F : Grid} (pos : ∀ i j, 0 < F i j) :
    (∏ i, ∏ j, ((parameter F i j).den : ℤ)) * (∏ i, ∏ j, (loss F i j : ℤ)) =
      (∏ i, ∏ j, F i j)^4 := by
  have factor (i j : I) : ((parameter F i j).den : ℤ) * (loss F i j : ℤ) = arms F i j := by
    have hp := arms_pos pos i j
    have hn := Nat.div_mul_cancel (Int.gcd_dvd_natAbs_left (arms F i j) (numerator F i j))
    rw [parameter, Rat.den_divInt, if_neg hp.ne', loss, ← Int.natCast_mul, hn,
      Int.natAbs_of_nonneg hp.le]
  rw [← arm_product]
  simp_rw [← Finset.prod_mul_distrib, factor]

theorem numerator_loss_balance {F : Grid} (add : SixGapSharpness.IsAdditive F)
    (pos : ∀ i j, 0 < F i j) :
    (∏ i, ∏ j, (parameter F i j).num) * (∏ i, ∏ j, (loss F i j : ℤ)) = delta F ^ 6 := by
  have factor (i j : I) : (parameter F i j).num * (loss F i j : ℤ) = numerator F i j := by
    rw [parameter, Rat.num_divInt, Int.sign_eq_one_of_pos (arms_pos pos i j), one_mul, loss]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  rw [← numerator_product add]
  simp_rw [← Finset.prod_mul_distrib, factor]

private theorem gcd_depth {p : ℕ} [Fact p.Prime] {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (Int.gcd a b) = min (padicValInt p a) (padicValInt p b) := by
  change padicValInt p (Int.gcd a b : ℤ) = min (padicValInt p a) (padicValInt p b)
  have hg : (Int.gcd a b : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left b ha).ne'
  have depth {z : ℤ} (hz : z ≠ 0) {n : ℕ} (h : (p : ℤ)^n ∣ z) :
      n ≤ padicValInt p z :=
    ((padicValInt_dvd_iff _ _).mp h).resolve_left hz
  have d : (p : ℤ)^padicValInt p (Int.gcd a b : ℤ) ∣ (Int.gcd a b : ℤ) :=
    padicValInt_dvd _
  apply le_antisymm
  · exact le_min (depth ha (d.trans (Int.gcd_dvd_left _ _)))
      (depth hb (d.trans (Int.gcd_dvd_right _ _)))
  · exact depth hg (Int.dvd_coe_gcd
      ((pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd a))
      ((pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd b)))

theorem depth {p : ℕ} [Fact p.Prime] {n d : ℤ} (hn : n ≠ 0) (hd : d ≠ 0) :
    padicValNat p (Rat.divInt n d).den = padicValInt p d - padicValInt p n := by
  rw [Rat.den_divInt, if_neg hd, padicValNat.div_of_dvd (Int.gcd_dvd_natAbs_left _ _),
    gcd_depth hd hn]
  change padicValInt p d - min (padicValInt p d) (padicValInt p n) = _
  omega

theorem prime_power_retained {p k : ℕ} [Fact p.Prime] {n d : ℤ}
    (hn : ¬ (p : ℤ) ∣ n) (hd : d ≠ 0) (h : (p : ℤ)^k ∣ d) :
    (p : ℤ)^k ∣ ((Rat.divInt n d).den : ℤ) := by
  have hn' : n ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero _)
  have v := depth (p := p) hn' hd
  rw [padicValInt.eq_zero_of_not_dvd hn, Nat.sub_zero] at v
  apply (padicValInt_dvd_iff k _).mpr
  right
  rw [padicValInt, Int.natAbs_natCast, v]
  exact ((padicValInt_dvd_iff k d).mp h).resolve_left hd

/-- Every pivot has an arm in a fixed row. Pivots in the row use a horizontal arm. -/
theorem top_arm (F : Grid) (i j : I) : ∃ t, F 0 t ∣ arms F i j := by
  fin_cases i
  · exact ⟨j + 1, dvd_mul_of_dvd_left (dvd_mul_right _ _) _⟩
  · exact ⟨j, dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩
  · exact ⟨j, dvd_mul_of_dvd_right (dvd_mul_right _ _) _⟩

#print axioms numerator_product
#print axioms arm_product
#print axioms value_balance
#print axioms root_balance
#print axioms loss_balance
#print axioms numerator_loss_balance
#print axioms depth
#print axioms prime_power_retained
#print axioms top_arm

end OMA.SemiMagicCubes.WholeSquarePivotDenominatorBalance
