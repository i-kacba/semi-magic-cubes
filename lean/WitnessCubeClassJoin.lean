import WitnessAnchoredOrbitGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Cube-class invariants and exact third-cell tests for distinct chord marks. -/

namespace OMA.WitnessCubeClassJoin

open OMA.WitnessRankTwoGap (value)
open OMA.WitnessAnchoredOrbit (flip flip_preserves)

abbrev Point := ℚ × ℚ
abbrev Line := ℚ × ℚ × ℚ

def part (p d : ℕ) : ℕ := d / p ^ padicValNat p d

theorem part_mul_pow (p d : ℕ) [Fact p.Prime] (hd : d ≠ 0) :
    part p d * p ^ padicValNat p d = d :=
  Nat.div_mul_cancel (padicValNat_dvd_iff_le hd |>.mpr le_rfl)

theorem part_mul (p a b : ℕ) [Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    part p (a*b) = part p a * part p b := by
  have e := part_mul_pow p (a*b) (mul_ne_zero ha hb)
  have f : (part p a * part p b) * p ^ padicValNat p (a*b) = a*b := by
    rw [padicValNat.mul ha hb, pow_add]
    rw [mul_mul_mul_comm, part_mul_pow p a ha, part_mul_pow p b hb]
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : Nat.Prime p).pos _) (e.trans f.symm)

theorem part_nonzero_mod (p d : ℕ) [Fact p.Prime] (hd : d ≠ 0) :
    (part p d : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  intro h
  have hh : p ^ (padicValNat p d + 1) ∣ d := by
    calc
      _ = p ^ padicValNat p d * p := pow_succ _ _
      _ ∣ p ^ padicValNat p d * part p d := Nat.mul_dvd_mul (dvd_refl _) h
      _ = d := (mul_comm _ _).trans (part_mul_pow p d hd)
  exact pow_succ_padicValNat_not_dvd hd hh

def digit (p d : ℕ) : ℕ :=
  100 * (padicValNat p d % 3) + ((part p d : ZMod p) ^ ((p-1)/3)).val

theorem digit_mul_cube (p a b : ℕ) [Fact p.Prime] (hp : 3 ∣ p-1)
    (ha : a ≠ 0) (hb : b ≠ 0) : digit p (a*b^3) = digit p a := by
  have hv : padicValNat p (a*b^3)%3 = padicValNat p a%3 := by
    rw [padicValNat.mul ha (pow_ne_zero _ hb), padicValNat.pow]
    omega
  have hb₀ : (part p b : ZMod p) ≠ 0 := part_nonzero_mod p b hb
  have hpart : part p (b^3) = part p b ^ 3 := by
    simp [pow_succ, part_mul, hb]
  have hF : ((part p b : ZMod p)^3)^((p-1)/3) = 1 := by
    rw [← pow_mul, Nat.mul_comm, Nat.div_mul_cancel hp]
    exact ZMod.pow_card_sub_one_eq_one hb₀
  simp only [digit, hv, part_mul p a (b^3) ha (pow_ne_zero _ hb), hpart,
    Nat.cast_mul, Nat.cast_pow, mul_pow, hF, mul_one]

def primes : List ℕ := [7,13,19,31,37,43,61,67,73,79]
def signature (d : ℕ) : List ℕ := primes.map (fun p => digit p d)

def SameClass (a b : ℕ) : Prop := ∃ s : ℚ, 0 < s ∧ (a:ℚ)*s^3=b

theorem class_signature {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : SameClass a b) :
    signature a = signature b := by
  obtain ⟨s, hs, he⟩ := h
  have hd : (s.den:ℚ) ≠ 0 := by exact_mod_cast s.den_nz
  have hn := Rat.num_div_den s
  have hsn : (0:ℚ) < (s.num:ℚ) := by
    rw [← hn] at hs
    exact (div_pos_iff_of_pos_right (by exact_mod_cast s.den_pos)).mp hs
  have hsn' : 0 < s.num := by exact_mod_cast hsn
  have hn' : 0 < s.num.natAbs := Int.natAbs_pos.mpr hsn'.ne'
  have hcast : ((s.num.natAbs:ℕ):ℚ) = s.num := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hsn'.le]
  have cross : a*s.num.natAbs^3 = b*s.den^3 := by
    rw [← hn, div_pow, ← mul_div_assoc] at he
    have e : (a:ℚ)*(s.num:ℚ)^3 = (b:ℚ)*(s.den:ℚ)^3 :=
      (div_eq_iff (pow_ne_zero 3 hd)).mp he
    exact_mod_cast (show (a:ℚ)*(s.num.natAbs:ℚ)^3 = (b:ℚ)*(s.den:ℚ)^3 by
      rw [hcast]; exact e)
  unfold signature
  apply List.map_congr_left
  intro p hp
  have hpr : p.Prime ∧ 3 ∣ p-1 := by
    have all : primes.all (fun p => decide (p.Prime ∧ 3 ∣ p-1))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all _ hp)
  have : Fact p.Prime := ⟨hpr.1⟩
  rw [← digit_mul_cube p a s.num.natAbs hpr.2 ha hn'.ne', cross,
    digit_mul_cube p b s.den hpr.2 hb s.den_nz]

def cubeNat (a : ℕ) : Bool := (Nat.nthRoot 3 a)^3 == a
def cubeRat (a : ℚ) : Bool := cubeNat a.num.natAbs && cubeNat a.den

theorem cubeRat_of_cube (x : ℚ) : cubeRat (x^3) = true := by
  simp [cubeRat, cubeNat, Rat.den_pow, Rat.num_pow, Int.natAbs_pow, Nat.nthRoot_pow]

def root (a : ℚ) : ℚ := (Nat.nthRoot 3 a.num.natAbs : ℚ) / Nat.nthRoot 3 a.den

theorem root_of_positive_cube {x : ℚ} (h : 0 < x) : root (x^3) = x := by
  have hx : 0 ≤ x.num := Rat.num_nonneg.mpr h.le
  rw [root, Rat.num_pow, Rat.den_pow, Int.natAbs_pow, Nat.nthRoot_pow (by decide),
    Nat.nthRoot_pow (by decide)]
  have e : ((x.num.natAbs:ℕ):ℚ) = x.num := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hx]
  rw [e, Rat.num_div_den]

def chord (p q : Point) (minus : Bool) : Option Point :=
  (OMA.WitnessRankTwoGap.secant (1,1) p (if minus then flip q else q)).map flip

end OMA.WitnessCubeClassJoin

#print axioms OMA.WitnessCubeClassJoin.class_signature
#print axioms OMA.WitnessCubeClassJoin.cubeRat_of_cube
#print axioms OMA.WitnessCubeClassJoin.root_of_positive_cube
