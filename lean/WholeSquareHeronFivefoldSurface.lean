import Mathlib

/-! Algebra of fixed-packet slices on a physical surface of span five. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronFivefoldSurface

/-- Matching the two cubic branch triples on the auxiliary line reads the
parameter up to inversion. An equal parameter fixes the scale on the cubes. -/
theorem auxiliary_branch_matching {F : Type*} [Field F] {c d k : F}
    (hc : c ≠ 0) (hd : d ≠ 0) (hc₂ : c^2 ≠ 1)
    (matching : (d = k*c ∧ d^2 = k*c^2) ∨ (d = k*c^2 ∧ d^2 = k*c)) :
    (d = c ∨ d = c⁻¹) ∧ (d = c → k = 1) := by
  rcases matching with ⟨first, second⟩ | ⟨first, second⟩
  · have eq : d*d = d*c := by
      calc
        d*d = k*c^2 := by simpa [pow_two] using second
        _ = d*c := by rw [first]; ring
    have same := mul_left_cancel₀ hd eq
    have one : k = 1 := by
      apply mul_right_cancel₀ hc
      rw [← first, one_mul, same]
    exact ⟨Or.inl same, fun _ => one⟩
  · have eq : d^2*c = d := by
      calc
        d^2*c = k*c^2 := by rw [second]; ring
        _ = d := first.symm
    have inv : d*c = 1 := mul_left_cancel₀ hd (by simpa [pow_two, mul_assoc] using eq)
    have opposite : d = c⁻¹ := by
      calc
        d = d*c*c⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
        _ = c⁻¹ := by rw [inv, one_mul]
    refine ⟨Or.inr opposite, ?_⟩
    intro same
    rw [same, ← pow_two] at inv
    exact (hc₂ inv).elim

/-- A common auxiliary value after rescaling gives the same Cayley reading
when the two slice parameters are equal and different from one. -/
theorem auxiliary_recovers_reading {F : Type*} [Field F] {c z z' : F}
    (hc : c ≠ 1) (hz : z ≠ 1) (hz' : z' ≠ 1)
    (same : (z-c)/(z-1) = (z'-c)/(z'-1)) : z = z' := by
  have cleared := (div_eq_div_iff (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hz')).mp same
  have zero : (c-1)*(z-z') = 0 := by linear_combination cleared
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr hc))

/-- In the missing row the Cayley coordinate in a column is the inverse
of the product of the two known readings. -/
theorem missing_abscissa {F : Type*} [Field F] {g : F}
    (hg : g ≠ 0) (h1 : g ≠ 1) :
    64*g⁻¹/(g⁻¹-1)^2 = 64*g/(1-g)^2 := by
  have hn : 1-g ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hv : g⁻¹-1 = (1-g)/g := by
    rw [← div_sub_div_same, one_div, div_self hg]
  rw [hv, div_pow]
  field_simp [hg, hn]

/-- Along a simple divisor of 1-g with g a unit the Kummer cube
has order -2, which cannot be the order of a cube. -/
theorem private_place_not_cube (v vg : ℤ) (hv : v = 1) (unit : vg = 0) :
    ¬ ∃ order : ℤ, 3*order = vg-2*v := by omega

/-- With at most one rank-two packet on each axis, the number of such
packets is zero, one or two. In the last case they are perpendicular. -/
theorem packet_configuration {rows cols : ℕ} (hr : rows ≤ 1) (hc : cols ≤ 1) :
    (rows = 0 ∧ cols = 0) ∨ ((rows = 1 ∧ cols = 0) ∨ (rows = 0 ∧ cols = 1)) ∨
      (rows = 1 ∧ cols = 1) := by omega

/-- A threefold with a rank-two packet would need its frozen
surface of span six inside the corresponding packet kernel. -/
theorem rank_two_threefold_span {ambient kernel : ℕ}
    (dimension : kernel+2 = ambient) (frozen : 6 ≤ kernel) : 8 ≤ ambient := by omega

#print axioms auxiliary_branch_matching
#print axioms auxiliary_recovers_reading
#print axioms missing_abscissa
#print axioms private_place_not_cube
#print axioms packet_configuration
#print axioms rank_two_threefold_span

end OMA.SemiMagicCubes.WholeSquareHeronFivefoldSurface
