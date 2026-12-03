import Mathlib

/-! # Coefficient classes of the exclusive diagonal cubic

For a third scale-133 row the primitive root steps `q, v - q, v` are `A·P₀³, B·P₁³, C·P₂³`,
with `A ∣ 3H`, `B ∣ 3(K-H)`, `C ∣ 3K` and `P₀, P₁, P₂` products of primes `≡ 1 (mod 3)`
(`RowLabelDenominators.Row.diagonal_twist`). This file proves, with every quantifier
explicit, that `(A, B, C)` is one of 44 triples (`mem_classes`). The tests are:

* pairwise coprime coefficients, from pairwise coprime terms;
* `A + B ≡ C (mod 18)`, since `P ≡ 1 (mod 6)` gives `P³ ≡ 1 (mod 18)`;
* `3 ∤ ABC` (a hypothesis here, discharged for rows in `ExclusiveDiagonalSieveRow`);
* at each split prime `l` dividing one coefficient, the ratio of the other two is a cube
  modulo `l`, tested by Euler's criterion.

The enumeration of all `32 · 48 · 128` divisor triples is checked by the kernel. -/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalSieve

open Pointwise

def divA : List ℕ := [
    1, 3, 7, 19, 21, 31, 37, 57, 93, 111, 133, 217,
    259, 399, 589, 651, 703, 777, 1147, 1767, 2109, 3441, 4123, 4921,
    8029, 12369, 14763, 21793, 24087, 65379, 152551, 457653]

def divB : List ℕ := [
    1, 3, 7, 19, 21, 49, 57, 61, 133, 147, 151, 183,
    399, 427, 453, 931, 1057, 1159, 1281, 2793, 2869, 2989, 3171, 3477,
    7399, 8113, 8607, 8967, 9211, 20083, 22197, 24339, 27633, 56791, 60249, 64477,
    140581, 170373, 175009, 193431, 421743, 451339, 525027, 1225063, 1354017, 3675189, 8575441, 25726323]

def divC : List ℕ := [
    1, 2, 3, 4, 6, 7, 8, 12, 13, 14, 19, 21,
    24, 26, 28, 38, 39, 42, 52, 56, 57, 76, 78, 84,
    91, 104, 114, 133, 152, 156, 168, 182, 228, 247, 266, 273,
    312, 364, 399, 456, 494, 532, 546, 631, 728, 741, 798, 988,
    1064, 1092, 1262, 1482, 1596, 1729, 1893, 1976, 2184, 2524, 2964, 3192,
    3458, 3786, 4417, 5048, 5187, 5928, 6916, 7572, 8203, 8834, 10374, 11989,
    13251, 13832, 15144, 16406, 17668, 20748, 23978, 24609, 26502, 32812, 35336, 35967,
    41496, 47956, 49218, 53004, 57421, 65624, 71934, 83923, 95912, 98436, 106008, 114842,
    143868, 155857, 167846, 172263, 196872, 229684, 251769, 287736, 311714, 335692, 344526, 459368,
    467571, 503538, 623428, 671384, 689052, 935142, 1007076, 1090999, 1246856, 1378104, 1870284, 2014152,
    2181998, 3272997, 3740568, 4363996, 6545994, 8727992, 13091988, 26183976]

/-- The 44 coefficient classes. -/
def classes : List (ℕ × ℕ × ℕ) := [
    (1, 1, 2), (1, 1, 38), (1, 1, 56), (1, 1, 182),
    (1, 1, 1064), (1, 1, 1262), (1, 1, 3458), (1, 1, 23978),
    (1, 1, 35336), (1, 1, 114842), (1, 1, 671384), (1, 1, 2181998),
    (1, 7, 8), (1, 61, 8), (1, 133, 8), (1, 151, 8),
    (1, 151, 26), (1, 151, 152), (1, 151, 494), (1, 1159, 8),
    (1, 2869, 8), (1, 451339, 8), (1, 8575441, 8), (7, 1, 8),
    (7, 19, 26), (19, 7, 26), (19, 61, 728), (19, 151, 8),
    (31, 1, 1976), (31, 7, 38), (31, 151, 2), (31, 151, 182),
    (37, 1, 38), (37, 7, 152), (37, 19, 56), (37, 19, 1262),
    (37, 49, 1976), (37, 140581, 1262), (133, 1, 8), (259, 1, 8),
    (1147, 931, 8), (1147, 64477, 65624), (4921, 1, 8), (8029, 151, 494)]

/-- Split primes dividing some coefficient. -/
def splitPrimes : List ℕ := [7, 13, 19, 31, 37, 61, 151, 631]

/-- Euler's test that `x / y` is a cube modulo `l`. -/
def cubeEq (l x y : ℕ) : Bool := (x % l) ^ ((l - 1) / 3) % l == (y % l) ^ ((l - 1) / 3) % l

def splitOK (A B C : ℕ) : Bool :=
  splitPrimes.all fun l =>
    (A % l != 0 || cubeEq l B C) && (B % l != 0 || cubeEq l A C) && (C % l != 0 || cubeEq l A B)

def admissible (A B C : ℕ) : Bool :=
  A.gcd B == 1 && A.gcd C == 1 && B.gcd C == 1 && (A + B) % 18 == C % 18 &&
    A * B * C % 3 != 0 && splitOK A B C

theorem enumeration :
    divA.all (fun A => divC.all fun C => divB.all fun B =>
      !admissible A B C || classes.contains (A, B, C)) = true := by
  decide +kernel

/- ## Divisors -/

theorem mem_divA {A : ℕ} (h : A ∣ 3 * 152551) : A ∈ divA := by
  have h' := Nat.mem_divisors.mpr ⟨h, by norm_num⟩
  rw [show 3 * 152551 = 3 * 7 * 19 * 31 * 37 by norm_num] at h'
  rw [Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul,
    Nat.Prime.divisors (by norm_num : Nat.Prime 3), Nat.Prime.divisors (by norm_num : Nat.Prime 7),
    Nat.Prime.divisors (by norm_num : Nat.Prime 19), Nat.Prime.divisors (by norm_num : Nat.Prime 31),
    Nat.Prime.divisors (by norm_num : Nat.Prime 37)] at h'
  have sub : (({1, 3} : Finset ℕ) * {1, 7} * {1, 19} * {1, 31} * {1, 37}) ⊆ divA.toFinset := by
    decide +kernel
  exact List.mem_toFinset.mp (sub h')

theorem mem_divB {B : ℕ} (h : B ∣ 3 * (8727992 - 152551)) : B ∈ divB := by
  have h' := Nat.mem_divisors.mpr ⟨h, by norm_num⟩
  rw [show 3 * (8727992 - 152551) = 3 * 7 * 7 * 19 * 61 * 151 by norm_num] at h'
  rw [Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul,
    Nat.Prime.divisors (by norm_num : Nat.Prime 3), Nat.Prime.divisors (by norm_num : Nat.Prime 7),
    Nat.Prime.divisors (by norm_num : Nat.Prime 19), Nat.Prime.divisors (by norm_num : Nat.Prime 61),
    Nat.Prime.divisors (by norm_num : Nat.Prime 151)] at h'
  have sub : (({1, 3} : Finset ℕ) * {1, 7} * {1, 7} * {1, 19} * {1, 61} * {1, 151}) ⊆
      divB.toFinset := by
    decide +kernel
  exact List.mem_toFinset.mp (sub h')

set_option maxRecDepth 100000 in
theorem mem_divC {C : ℕ} (h : C ∣ 3 * 8727992) : C ∈ divC := by
  have h' := Nat.mem_divisors.mpr ⟨h, by norm_num⟩
  rw [show 3 * 8727992 = 3 * 2 * 2 * 2 * 7 * 13 * 19 * 631 by norm_num] at h'
  rw [Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul,
    Nat.divisors_mul, Nat.divisors_mul,
    Nat.Prime.divisors (by norm_num : Nat.Prime 3), Nat.Prime.divisors (by norm_num : Nat.Prime 2),
    Nat.Prime.divisors (by norm_num : Nat.Prime 7), Nat.Prime.divisors (by norm_num : Nat.Prime 13),
    Nat.Prime.divisors (by norm_num : Nat.Prime 19),
    Nat.Prime.divisors (by norm_num : Nat.Prime 631)] at h'
  have sub : (({1, 3} : Finset ℕ) * {1, 2} * {1, 2} * {1, 2} * {1, 7} * {1, 13} * {1, 19} *
      {1, 631}) ⊆ divC.toFinset := by
    decide +kernel
  exact List.mem_toFinset.mp (sub h')

/- ## Soundness of the tests -/

theorem cube_mod {P : ℕ} (h3 : P % 3 = 1) (h2 : P % 2 = 1) : P ^ 3 % 18 = 1 := by
  have h : P % 18 = 1 ∨ P % 18 = 7 ∨ P % 18 = 13 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h <;> simp [h]

theorem not_dvd_of_coprime {l x y : ℕ} (hl : l.Prime) (hc : x.Coprime y) (hx : l ∣ x) :
    ¬ l ∣ y := by
  intro hy
  have d := Nat.dvd_gcd hx hy
  rw [hc.gcd_eq_one] at d
  exact hl.not_dvd_one d

theorem pow_eq_of_sq {l : ℕ} [Fact l.Prime] {e : ℕ} (he : 3 * e = l - 1) (hev : Even e)
    {x y X Y : ZMod l} (hX : X ≠ 0) (hY : Y ≠ 0) (h : (x * X ^ 3) ^ 2 = (y * Y ^ 3) ^ 2) :
    x ^ e = y ^ e := by
  obtain ⟨k, rfl⟩ := hev
  have hX1 : X ^ (3 * (k + k)) = 1 := by rw [he]; exact ZMod.pow_card_sub_one_eq_one hX
  have hY1 : Y ^ (3 * (k + k)) = 1 := by rw [he]; exact ZMod.pow_card_sub_one_eq_one hY
  have hk : ((x * X ^ 3) ^ 2) ^ k = ((y * Y ^ 3) ^ 2) ^ k := by rw [h]
  calc x ^ (k + k) = x ^ (k + k) * X ^ (3 * (k + k)) := by rw [hX1, mul_one]
    _ = ((x * X ^ 3) ^ 2) ^ k := by ring
    _ = ((y * Y ^ 3) ^ 2) ^ k := hk
    _ = y ^ (k + k) * Y ^ (3 * (k + k)) := by ring
    _ = y ^ (k + k) := by rw [hY1, mul_one]

theorem cube_ratio {l x y X Y : ℕ} (hl : l.Prime) (he : 3 * ((l - 1) / 3) = l - 1)
    (hev : Even ((l - 1) / 3)) (hx : ¬ l ∣ x * X ^ 3) (hy : ¬ l ∣ y * Y ^ 3)
    (h : ((x * X ^ 3 : ℕ) : ZMod l) ^ 2 = ((y * Y ^ 3 : ℕ) : ZMod l) ^ 2) :
    cubeEq l x y = true := by
  have : Fact l.Prime := ⟨hl⟩
  have hX : (X : ZMod l) ≠ 0 := fun h0 =>
    hx (dvd_mul_of_dvd_right (dvd_pow ((ZMod.natCast_eq_zero_iff X l).mp h0) (by norm_num)) x)
  have hY : (Y : ZMod l) ≠ 0 := fun h0 =>
    hy (dvd_mul_of_dvd_right (dvd_pow ((ZMod.natCast_eq_zero_iff Y l).mp h0) (by norm_num)) y)
  push_cast at h
  have hp := pow_eq_of_sq he hev hX hY h
  simp only [cubeEq, beq_iff_eq, ← Nat.pow_mod]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by push_cast; exact hp)

theorem split_facts : ∀ l ∈ splitPrimes,
    l.Prime ∧ 3 * ((l - 1) / 3) = l - 1 ∧ Even ((l - 1) / 3) := by
  intro l hl
  simp only [splitPrimes, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num, by decide⟩

/- ## Main theorem -/

/-- Every coefficient triple of a primitive solution with the stated support is one of the
44 listed classes. -/
theorem mem_classes {A B C P0 P1 P2 : ℕ}
    (hA : A ∣ 3 * 152551) (hB : B ∣ 3 * (8727992 - 152551)) (hC : C ∣ 3 * 8727992)
    (h0 : P0 % 3 = 1) (h1 : P1 % 3 = 1) (h2 : P2 % 3 = 1)
    (o0 : P0 % 2 = 1) (o1 : P1 % 2 = 1) (o2 : P2 % 2 = 1)
    (c01 : (A * P0 ^ 3).Coprime (B * P1 ^ 3)) (c02 : (A * P0 ^ 3).Coprime (C * P2 ^ 3))
    (c12 : (B * P1 ^ 3).Coprime (C * P2 ^ 3))
    (e : A * P0 ^ 3 + B * P1 ^ 3 = C * P2 ^ 3) (h3 : ¬ 3 ∣ A * B * C) :
    (A, B, C) ∈ classes := by
  have m0 : P0 ^ 3 ≡ 1 [MOD 18] := cube_mod h0 o0
  have m1 : P1 ^ 3 ≡ 1 [MOD 18] := cube_mod h1 o1
  have m2 : P2 ^ 3 ≡ 1 [MOD 18] := cube_mod h2 o2
  have sum : A + B ≡ C [MOD 18] := by
    calc A + B = A * 1 + B * 1 := by ring
      _ ≡ A * P0 ^ 3 + B * P1 ^ 3 [MOD 18] := ((m0.mul_left A).add (m1.mul_left B)).symm
      _ = C * P2 ^ 3 := e
      _ ≡ C * 1 [MOD 18] := m2.mul_left C
      _ = C := by ring
  have hab : A.Coprime B :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_right A _) (Nat.Coprime.coprime_dvd_right (dvd_mul_right B _) c01)
  have hac : A.Coprime C :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_right A _) (Nat.Coprime.coprime_dvd_right (dvd_mul_right C _) c02)
  have hbc : B.Coprime C :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_right B _) (Nat.Coprime.coprime_dvd_right (dvd_mul_right C _) c12)
  have split : splitOK A B C = true := by
    simp only [splitOK, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
    intro l hl
    obtain ⟨pl, he, hev⟩ := split_facts l hl
    have ez : ((A * P0 ^ 3 : ℕ) : ZMod l) + ((B * P1 ^ 3 : ℕ) : ZMod l) = ((C * P2 ^ 3 : ℕ) : ZMod l) := by
      rw [← Nat.cast_add, e]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases d : A % l = 0
      · right
        have dA : l ∣ A * P0 ^ 3 := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero d) _
        refine cube_ratio pl he hev (not_dvd_of_coprime pl c01 dA) (not_dvd_of_coprime pl c02 dA) ?_
        rw [(ZMod.natCast_eq_zero_iff _ _).mpr dA, zero_add] at ez
        rw [ez]
      · exact Or.inl d
    · by_cases d : B % l = 0
      · right
        have dB : l ∣ B * P1 ^ 3 := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero d) _
        refine cube_ratio pl he hev (not_dvd_of_coprime pl c01.symm dB) (not_dvd_of_coprime pl c12 dB) ?_
        rw [(ZMod.natCast_eq_zero_iff _ _).mpr dB, add_zero] at ez
        rw [ez]
      · exact Or.inl d
    · by_cases d : C % l = 0
      · right
        have dC : l ∣ C * P2 ^ 3 := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero d) _
        refine cube_ratio pl he hev (not_dvd_of_coprime pl c02.symm dC) (not_dvd_of_coprime pl c12.symm dC) ?_
        rw [(ZMod.natCast_eq_zero_iff _ _).mpr dC, add_eq_zero_iff_eq_neg] at ez
        rw [ez, neg_sq]
      · exact Or.inl d
  have adm : admissible A B C = true := by
    simp only [admissible, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, split, and_true]
    refine ⟨⟨⟨⟨hab, hac⟩, hbc⟩, sum⟩, ?_⟩
    exact fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
  have en := enumeration
  simp only [List.all_eq_true] at en
  have := en A (mem_divA hA) C (mem_divC hC) B (mem_divB hB)
  rw [adm, Bool.not_true, Bool.false_or] at this
  exact List.contains_iff_mem.mp this

end OMA.SemiMagicCubes.ExclusiveDiagonalSieve

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalSieve.enumeration
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonalSieve.mem_classes
