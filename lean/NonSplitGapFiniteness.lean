import OneGapFiniteness
import OneGapDenominator

/-! An effective finite set of cell values from one rational axial gap when
no root denominator contains a prime congruent to one modulo three. -/

namespace OMA.SemiMagicCubes.NonSplitGapFiniteness

open ResearchClaims OneGapFiniteness

def Allowed (u : ℚ) : Prop := ∀ p : ℕ, p.Prime → p ∣ u.den → p % 3 ≠ 1

/-- Clearing the denominator of the gap allows the integer-gap pair search to be reused. -/
def rationalStarts (h : ℚ) : Finset ℚ :=
  let H := h.num.toNat * h.den ^ 2
  (OneGapDenominator.search H (Nat.nthRoot 3 H + 1)).toFinset.image fun z =>
    (z.1 : ℚ) / z.2 / h.den

theorem mem_rationalStarts {u v : ℚ} (hu : 0 < u) (huv : u < v) (pu : Allowed u) :
    u ∈ rationalStarts (v^3 - u^3) := by
  let h := v^3-u^3
  let d := h.den
  let H := h.num.toNat * d^2
  have pos : 0 < h := sub_pos.mpr ((Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)) huv)
  have dp : (0 : ℚ) < d := by exact_mod_cast h.den_pos
  let x : ℚ := u*d
  let y : ℚ := v*d
  have xp : 0 < x := mul_pos hu dp
  have xy : x < y := mul_lt_mul_of_pos_right huv dp
  have den : Allowed x := by
    have dvd : x.den ∣ u.den := by simpa [x] using Rat.mul_den_dvd u (d : ℚ)
    exact fun p hp he => pu p hp (he.trans dvd)
  have id : y^3-x^3 = (H : ℚ) := by
    have n : (h.num.toNat : ℚ) = h.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr pos).le
    dsimp [H,y,x]
    push_cast
    rw [n, ← Rat.mul_den_eq_num h]
    dsimp [d,h]
    ring
  have mem := OneGapDenominator.mem_search (H := H) (Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) H).le xp xy id den
  apply Finset.mem_image.mpr ⟨(x.num.toNat,x.den), List.mem_toFinset.mpr mem, ?_⟩
  change (x.num.toNat : ℚ) / x.den / d = u
  have n : (x.num.toNat : ℚ) = x.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr xp).le
  rw [n,Rat.num_div_den]
  exact (div_eq_iff dp.ne').mpr rfl

theorem cells_in_finite_search {g : Grid ℚ} (hg : SortedRootGrid g)
    (hp : ∀ i l, Allowed (g i l)) {j k : Fin 3} (hjk : j < k) {h : ℚ}
    (hh : g 0 k^3 - g 0 j^3 = h) (i l : Fin 3) :
    g i l ^ 3 ∈ candidateCubes rationalStarts h :=
  cells_mem (fun a b c _ => mem_rationalStarts a b c) hg hp hjk hh i l

/-- The other gaps, height, and number and exponents of nonsplit primes are unrestricted. -/
theorem one_gap_finite (h : ℚ) {j k : Fin 3} (hjk : j < k) :
    {g : Grid ℚ | SortedRootGrid g ∧ (∀ i l, Allowed (g i l)) ∧
      g 0 k ^ 3 - g 0 j ^ 3 = h}.Finite := by
  apply finite_grids_of_finite_starts _ h hjk
  intro q _
  apply (rationalStarts q).finite_toSet.subset
  rintro u ⟨hu,pu,v,huv,_,he⟩
  rw [← he]
  exact mem_rationalStarts hu huv pu

#print axioms mem_rationalStarts
#print axioms cells_in_finite_search
#print axioms one_gap_finite

end OMA.SemiMagicCubes.NonSplitGapFiniteness
