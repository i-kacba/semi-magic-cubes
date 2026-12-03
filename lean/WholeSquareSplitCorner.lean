import WholeSquareMixedResidualHeight
import DeterminantCredit
import MixedGapObstruction

/-! Prime powers shared by two conflicting cube-root branches at a common integer corner. -/

namespace OMA.SemiMagicCubes.WholeSquareSplitCorner

open ResearchClaims WholeSquareMixedResidualHeight MixedGapObstruction

def depth (x y z : ℤ) (p : ℕ) : ℕ :=
  min (padicValInt p (y^3-x^3)) (padicValInt p (z^3-x^3))

def weight (S : Finset ℕ) (x y z : ℤ) : ℤ := ∏ p ∈ S, (p:ℤ)^depth x y z p

private theorem to_norm {p n : ℕ} (hp : p.Prime) {x y : ℤ}
    (hy : ¬ (p:ℤ) ∣ y-x) (gap : (p:ℤ)^n ∣ y^3-x^3) :
    (p:ℤ)^n ∣ quad x y := by
  apply (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hy).pow_left).dvd_of_dvd_mul_right
  rwa [show quad x y*(y-x) = y^3-x^3 by unfold quad; ring]

/-- This congruence uses only the depth common to the two cube gaps. -/
theorem corner_dvd {p : ℕ} (hp : p.Prime) (x y z : ℤ)
    (hy : ¬ (p:ℤ) ∣ y-x) (hz : ¬ (p:ℤ) ∣ z-x) :
    (p:ℤ)^depth x y z p ∣ (y-z)*(x+y+z) := by
  let : Fact p.Prime := ⟨hp⟩
  have a := to_norm (n := depth x y z p) hp hy
    ((pow_dvd_pow (p:ℤ) (min_le_left _ _)).trans (padicValInt_dvd (y^3-x^3)))
  have b := to_norm (n := depth x y z p) hp hz
    ((pow_dvd_pow (p:ℤ) (min_le_right _ _)).trans (padicValInt_dvd (z^3-x^3)))
  rw [show (y-z)*(x+y+z) = quad x y-quad x z by unfold quad; ring]
  exact dvd_sub a b

/-- At p ≠ 3 a common nontrivial unit branch puts the entire power in the difference;
distinct branches put it in the sum of the three roots. -/
theorem branch_factors {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (x y z : ℤ)
    (uy : ¬ (p:ℤ) ∣ y) (hy : ¬ (p:ℤ) ∣ y-x) (hz : ¬ (p:ℤ) ∣ z-x)
    (hit : (p:ℤ) ∣ y^3-x^3) :
    ((p:ℤ) ∣ y-z → (p:ℤ)^depth x y z p ∣ y-z) ∧
    (¬ (p:ℤ) ∣ y-z → (p:ℤ)^depth x y z p ∣ x+y+z) := by
  let : Fact p.Prime := ⟨hp⟩
  have pp := Nat.prime_iff_prime_int.mp hp
  have both := corner_dvd hp x y z hy hz
  constructor
  · intro same
    have q := to_norm (n := 1) hp hy (by simpa using hit)
    have nz : ¬ (p:ℤ) ∣ x+y+z := by
      intro sum
      have yz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr same
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr sum
      have hq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (show (p:ℤ) ∣ quad x y by simpa using q)
      unfold quad at hq
      push_cast at yz h hq
      have ex : (x : ZMod p) = -2*y := by linear_combination h + yz
      have three : (3 : ZMod p) ≠ 0 := by
        intro e
        have pd : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast e)
        exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp pd)
      have dy : (y : ZMod p) ≠ 0 := fun h => uy ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
      apply mul_ne_zero three (pow_ne_zero 2 dy)
      rw [ex] at hq
      linear_combination hq
    exact (pp.coprime_iff_not_dvd.mpr nz).pow_left.dvd_of_dvd_mul_right both
  · intro diff
    exact (pp.coprime_iff_not_dvd.mpr diff).pow_left.dvd_of_dvd_mul_left both

/-- All the selected prime powers divide one nonzero integer when y and z are distinct
and all three roots are positive. -/
theorem weight_dvd (S : Finset ℕ) (x y z : ℤ)
    (conflict : ∀ p ∈ S, p.Prime ∧ ¬ (p:ℤ) ∣ y-x ∧ ¬ (p:ℤ) ∣ z-x) :
    weight S x y z ∣ (y-z)*(x+y+z) := by
  apply DeterminantCredit.combine_primes
  · exact fun p h => (conflict p h).1
  · exact fun p h => corner_dvd (conflict p h).1 x y z (conflict p h).2.1 (conflict p h).2.2

theorem weight_height {g : Grid ℤ} (hg : SortedRootGrid g) (i j k l : Fin 3)
    (hik : i ≠ k) (S : Finset ℕ)
    (conflict : ∀ p ∈ S, p.Prime ∧ ¬ (p:ℤ) ∣ g i l-g i j ∧ ¬ (p:ℤ) ∣ g k j-g i j) :
    let M := weight S (g i j) (g i l) (g k j)
    M < 3*(g 2 2)^2 ∧ 600*M^2 < 9*(minGap g)^3 := by
  let x := g i j
  let y := g i l
  let z := g k j
  let Z := g 2 2
  let M := weight S x y z
  have xh : 0 < x := hg.2.1 _ _
  have yh : 0 < y := hg.2.1 _ _
  have zh : 0 < z := hg.2.1 _ _
  have Zp : 0 < Z := hg.2.1 _ _
  have same : y ≠ z := fun e => hik (hg.1 e).1
  have big (a b : Fin 3) : g a b ≤ Z := ((hg.2.2.1 a).monotone (show b ≤ 2 by omega)).trans
    ((hg.2.2.2.1 2).monotone (show a ≤ 2 by omega))
  have xmax : x ≤ Z := big i j
  have ymax : y ≤ Z := big i l
  have zmax : z ≤ Z := big k j
  have ds : |y-z| < Z := abs_lt.mpr ⟨by omega,by omega⟩
  have ss : 0 < x+y+z := by omega
  have capS : x+y+z ≤ 3*Z := by omega
  have positive : 0 < |(y-z)*(x+y+z)| := abs_pos.mpr (mul_ne_zero (sub_ne_zero.mpr same) ss.ne')
  have dv : M ∣ |(y-z)*(x+y+z)| := by
    have h := weight_dvd S x y z conflict
    rcases le_or_gt 0 ((y-z)*(x+y+z)) with pos | neg
    · simpa only [abs_of_nonneg pos] using h
    · simpa only [abs_of_neg neg, dvd_neg] using h
  have size := Int.le_of_dvd positive dv
  rw [abs_mul, abs_of_pos ss] at size
  have m : M < 3*Z^2 := by
    calc
      M ≤ |y-z| * (x+y+z) := size
      _ < Z*(x+y+z) := mul_lt_mul_of_pos_right ds ss
      _ ≤ Z*(3*Z) := mul_le_mul_of_nonneg_left capS Zp.le
      _ = _ := by ring
  have mp : 0 ≤ M := Finset.prod_nonneg fun p _ => by positivity
  have square := pow_lt_pow_left₀ m mp (by decide : 2 ≠ 0)
  have sharp := WholeSquareSharpAxialGap.axial_bound hg (minGap_axial g)
  change M < 3*Z^2 ∧ 600*M^2 < 9*(minGap g)^3
  refine ⟨m,?_⟩
  have s : 600*M^2 < 9*(600*Z^4) := by nlinarith only [square]
  exact s.trans (mul_lt_mul_of_pos_left (sharp.2.trans sharp.1) (by decide))

/-- The nonuniform row example gives an explicit control over the field of 31 elements. -/
theorem nonconstant_at_thirty_one :
    let g : Grid (ZMod 31) := ![![1,17,11],![1,17,24],![4,8,6]]
    (∀ i j, g i j^3+g 0 0^3 = g i 0^3+g 0 j^3) ∧
      (∀ j, g 0 j^3 = g 1 j^3) ∧ g 1 0=g 0 0 ∧ g 1 1=g 0 1 ∧
      g 1 2=5*g 0 2 ∧ g 1 2≠g 0 2 ∧ (Matrix.of g).det=5 ∧ WholeSquareMixedMinor.minor g=1 := by
  decide +kernel

#print axioms corner_dvd
#print axioms branch_factors
#print axioms weight_dvd
#print axioms weight_height
#print axioms nonconstant_at_thirty_one

end OMA.SemiMagicCubes.WholeSquareSplitCorner
