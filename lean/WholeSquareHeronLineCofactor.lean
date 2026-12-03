import WholeSquareHeronTwoLineHeight
import WholeSquareRectangleCofactorCover

/-! Opposite-pair weights in the two-line reconstruction and a local
obstruction to using their internal differences as a cofactor carrier. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronLineCofactor

open WholeSquareUnitaryCubes (I)
open WholeSquareUnitaryScale (ZTable)
open WholeSquareRarityCornerProduct (Physical)
open WholeSquareHeronGlobalMenu (Square)
open WholeSquareHeronTwoLineHeight (edge side opposite_pair)

theorem normalized_column_gcd {g : ZTable} {d a b : ℤ} {j : I}
    (ha : d * a = g 0 j * g 1 j) (hb : d * b = g 0 j * g 2 j) :
    d.natAbs * Int.gcd a b = (g 0 j).natAbs * Int.gcd (g 1 j) (g 2 j) := by
  rw [← Int.gcd_mul_left, ha, hb, Int.gcd_mul_left]

theorem opposite_gcd_balance {g : ZTable} {d : ℤ} {e : I → ℤ}
    (he : ∀ j, d * e j = edge g j) (j : I) :
    d.natAbs * Int.gcd (e j) (e (j+1)) =
      (g 0 (j+2)).natAbs * Int.gcd (g 0 (j+1)) (g 0 j) := by
  have cyc : j + 1 + 2 = j := by fin_cases j <;> decide
  rw [← Int.gcd_mul_left, he, he, edge, edge, cyc,
    show j+1+1=j+2 by fin_cases j <;> decide, mul_comm (g 0 (j+1)), Int.gcd_mul_left]

theorem opposite_cube_difference {g : ZTable} {d : ℤ} {e : I → ℤ}
    (he : ∀ j, d * e j = edge g j) (j : I) :
    d^3 * (e j^3 - e (j+1)^3) =
      g 0 (j+2)^3 * (g 0 (j+1)^3 - g 0 j^3) := by
  have cyc : j + 1 + 2 = j := by fin_cases j <;> decide
  rw [mul_sub, ← mul_pow, ← mul_pow, he, he, edge, edge, cyc,
    show j+1+1=j+2 by fin_cases j <;> decide]
  ring

/-- Away from the common scale and the complementary root, the normalized
opposite cube gap carries precisely the original transversal cube gap. -/
theorem opposite_cube_dvd_iff {g : ZTable} {d n : ℤ} {e : I → ℤ}
    (he : ∀ j, d * e j = edge g j) (j : I)
    (hd : IsCoprime n d) (hx : IsCoprime n (g 0 (j+2))) :
    n ∣ e j^3 - e (j+1)^3 ↔ n ∣ g 0 (j+1)^3 - g 0 j^3 := by
  have balance := opposite_cube_difference he j
  constructor
  · intro hn
    exact hx.pow_right.dvd_of_dvd_mul_left (balance ▸ dvd_mul_of_dvd_right hn _)
  · intro hn
    exact hd.pow_right.dvd_of_dvd_mul_left (balance.symm ▸ dvd_mul_of_dvd_right hn _)

/-- Every common cube-value modulus contributes six copies to the squared
opposite-gap product on a chosen line, when it is coprime to its scale. -/
theorem common_modulus_budget {g : ZTable} {d n : ℤ} {e : I → ℤ}
    (he : ∀ j, d * e j = edge g j) (hd : IsCoprime n d)
    (same : ∀ j, n ∣ g 0 j^3 - g 0 0^3) :
    n^6 ∣ (∏ j, (e j^3 - e (j+1)^3))^2 := by
  have every (j : I) : n ∣ e j^3 - e (j+1)^3 := by
    apply (hd.pow_right (n := 3)).dvd_of_dvd_mul_left
    rw [opposite_cube_difference he j]
    apply dvd_mul_of_dvd_right _ _
    convert dvd_sub (same (j+1)) (same j) using 1
    · ring
  have product : n^3 ∣ ∏ j, (e j^3 - e (j+1)^3) := by
    rw [Fin.prod_univ_three, show n^3 = n*n*n by ring]
    exact mul_dvd_mul (mul_dvd_mul (every 0) (every 1)) (every 2)
  simpa only [← pow_mul] using pow_dvd_pow_of_dvd product 2

/-- In a primitive square a common cube modulus is coprime to every
reconstruction scale, since it is coprime to every root. -/
theorem primitive_common_modulus_budget (g : Square) {d n : ℤ} {e : I → ℤ}
    (he : ∀ j, d * e j = edge g.val j)
    (same : ∀ i j, n ∣ g.val i j^3 - g.val 0 0^3) :
    n^6 ∣ (∏ j, (e j^3 - e (j+1)^3))^2 := by
  apply common_modulus_budget he _ (same 0)
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra ne
  obtain ⟨p, hp, pd⟩ := Nat.exists_prime_and_dvd ne
  have pi : (p : ℤ) ∣ (Int.gcd n d : ℤ) := Int.natCast_dvd.mpr pd
  have pn := pi.trans (Int.gcd_dvd_left n d)
  have pd' := pi.trans (Int.gcd_dvd_right n d)
  have prime := Nat.prime_iff_prime_int.mp hp
  have divEdge : (p : ℤ) ∣ g.val 0 1 * g.val 0 2 := by
    rw [show g.val 0 1 * g.val 0 2 = edge g.val 0 by rfl, ← he]
    exact dvd_mul_of_dvd_left pd' _
  obtain ⟨j, pj⟩ : ∃ j : I, (p : ℤ) ∣ g.val 0 j := by
    rcases prime.dvd_mul.mp divEdge with h | h
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  have three : (3 : ℕ) ≠ 0 := by decide
  have p0 : (p : ℤ) ∣ g.val 0 0 ^ 3 := by
    simpa only [sub_sub_cancel] using dvd_sub (dvd_pow pj three) (pn.trans (same 0 j))
  apply g.property.1 p hp
  intro i j
  apply prime.dvd_of_dvd_pow (n := 3)
  simpa only [sub_add_cancel] using dvd_add (pn.trans (same i j)) p0

theorem mixed_cube_difference {g : ZTable} {S d : ℤ} (h : Physical g S)
    {a b e : I → ℤ} (ha : ∀ j, g 0 j * g 1 j = d * a j)
    (hb : ∀ j, g 0 j * g 2 j = d * b j) (hd : d ≠ 0)
    (he : ∀ j, d * e j = edge g j) (j : I) :
    e j^3 - e (j+1)^3 = side a b (j+1) - side a b j := by
  have eq (k : I) :
      2 * (d*e k)^3 = d^3*(side a b (k+1)+side a b (k+2)-side a b k) := by
    rw [he]
    exact opposite_pair h ha hb k
  have h0 := eq j
  have h1 := eq (j+1)
  have cyc : j + 1 + 2 = j := by fin_cases j <;> decide
  rw [cyc, show j+1+1=j+2 by fin_cases j <;> decide] at h1
  apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℤ) ≠ 0 by decide) (pow_ne_zero 3 hd))
  linear_combination h0 - h1

section Local

open WholeSquareCrossNormSparse (sparseValues sparseResidue sparse_residue_data)
open WholeSquareRectangleCofactorCover (all_minor_unit_lift)
open WholeSquareCrossNormCoupling (X)
open SixGapSharpness (indexPair)

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

/-- The original physical order, with the option to exchange the two axes. -/
def physicalOrder {R : Type*} (swap : Bool) (g : I → I → R) : I → I → R :=
  fun i j =>
    let c := cell (if swap then (j,i) else (i,j))
    g c.1 c.2

/-- Difference of cubes of products of complementary roots in a shared line,
expressed in the cube values before dividing by the common scale. -/
def oppositeDelta {R : Type*} [Ring R] (v : I → I → R) (i j : I) : R :=
  v i (j+2) * (v i (j+1) - v i j)

/-- Difference of two cubed product entries within one packet. -/
def packetDelta {R : Type*} [Ring R] (v : I → I → R) (i j : I) : R :=
  v i j * v (i+1) j - v i (j+1) * v (i+1) (j+1)

private theorem sparse_at_zero : ∀ (swap : Bool) (i j : I),
    let v := physicalOrder swap (fun i j => (sparseValues 0 i j : ZMod (43^2)))
    oppositeDelta v i j ≠ 0 ∧ packetDelta v i j ≠ 0 := by
  decide +kernel

/-- Every fixed line and packet comparison from this list has depth at most
one, on the full nine-root lift with an arbitrarily deep private gap. -/
theorem sparse_uncovered_profiles {s : ℕ} (hs : 2 ≤ s) :
    ∃ g : I → I → ℤ_[43],
      (∀ i j, g i j^3 = (sparseValues (43^s) i j : ℤ_[43])) ∧
      (∀ i j, PadicInt.toZMod (g i j) = sparseResidue true i j) ∧
      PadicInt.toZMod (Matrix.of g).det ≠ 0 ∧
      PadicInt.toZMod (WholeSquareMixedMinor.minor g) ≠ 0 ∧
      (∀ i j : I,
        PadicInt.toZMod (X
          (g (indexPair i).1 (indexPair j).1) (g (indexPair i).1 (indexPair j).2)
          (g (indexPair i).2 (indexPair j).1) (g (indexPair i).2 (indexPair j).2)) ≠ 0) ∧
      (∀ i j, PadicInt.toZMod (g i j) ≠ 0) ∧
      ∀ (swap : Bool) (i j : I),
        let v := physicalOrder swap (fun i j => g i j^3)
        ¬ (43 : ℤ_[43])^2 ∣ oppositeDelta v i j ∧
          ¬ (43 : ℤ_[43])^2 ∣ packetDelta v i j := by
  obtain ⟨g, cubes, res, dt, mt, mins⟩ := all_minor_unit_lift (s := s) (by omega)
  refine ⟨g, cubes, res, dt, mt, mins,
    fun i j => (res i j).symm ▸ (sparse_residue_data true).1 i j, ?_⟩
  let red : ℤ_[43] →+* ZMod (43^2) := PadicInt.toZModPow 2
  have hz : (43 : ZMod (43^2))^2 = 0 := by decide
  have ht : (43 : ZMod (43^2))^s = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [pow_add, hz, zero_mul]
  have eq (i j : I) : red (g i j ^ 3) = (sparseValues 0 i j : ZMod (43^2)) := by
    rw [cubes, map_intCast]
    fin_cases i <;> fin_cases j <;>
      simp [sparseValues, WholeSquareCrossNormSparse.offset, Int.cast_pow, ht] <;> decide
  intro swap i j
  have mapped (i j : I) :
      red (physicalOrder swap (fun i j => g i j^3) i j) =
        physicalOrder swap (fun i j => (sparseValues 0 i j : ZMod (43^2))) i j :=
    eq _ _
  have vanishes {x : ℤ_[43]} (h : (43 : ℤ_[43])^2 ∣ x) : red x = 0 := by
    obtain ⟨y, rfl⟩ := h
    rw [map_mul, map_pow, map_ofNat, hz, zero_mul]
  constructor
  · intro h
    apply (sparse_at_zero swap i j).1
    simpa only [oppositeDelta, map_mul, map_sub, mapped] using vanishes h
  · intro h
    apply (sparse_at_zero swap i j).2
    simpa only [packetDelta, map_mul, map_sub, mapped] using vanishes h

end Local

#print axioms normalized_column_gcd
#print axioms opposite_gcd_balance
#print axioms opposite_cube_difference
#print axioms opposite_cube_dvd_iff
#print axioms common_modulus_budget
#print axioms primitive_common_modulus_budget
#print axioms mixed_cube_difference
#print axioms sparse_uncovered_profiles

end OMA.SemiMagicCubes.WholeSquareHeronLineCofactor
