import WholeSquarePerpendicularLabelHeight
import Mathlib.FieldTheory.Minpoly.Basic

/-! The two opposite covers of the grid and the last rectangle of an eight-cube array. -/
namespace OMA.SemiMagicCubes.WholeSquarePerpendicularLabel

open ResearchClaims Polynomial

private theorem crossed_contents_coprime {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {d e : ℤ}
    (d₀ : d ∣ g 0 0) (dh : d ∣ g 0 2) (dv : d ∣ g 1 0)
    (eh : e ∣ g 0 1) (ev : e ∣ g 2 0) : IsCoprime d e := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp hd he
  have rows (i : Fin 3) : (p:ℤ) ∣ g i 0 := by
    fin_cases i
    · exact hd.trans d₀
    · exact hd.trans dv
    · exact he.trans ev
  have cols (j : Fin 3) : (p:ℤ) ∣ g 0 j := by
    fin_cases j
    · exact hd.trans d₀
    · exact he.trans eh
    · exact hd.trans dh
  have rp (i) : (p:ℤ) ∣ g i 0^3-g 0 0^3 :=
    dvd_sub (dvd_pow (rows i) (by decide)) (dvd_pow (rows 0) (by decide))
  have cp (j) : (p:ℤ) ∣ g 0 j^3-g 0 0^3 :=
    dvd_sub (dvd_pow (cols j) (by decide)) (dvd_pow (rows 0) (by decide))
  exact prim p hp (PrimitiveRoots.common_prime_of_gap_content hg hp rp cp (rows 0))

/-- The multiplicative rectangle inequality uses only the two boundary cubes
and the ninth value. It is also valid for an algebraic ninth root. -/
theorem boundary_product_lt {F : Type*} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {a x y z : F} (ax : a < x) (ay : a < y)
    (cube : z^3 + a^3 = x^3 + y^3) : a*z < x*y := by
  have mono := Odd.strictMono_pow (R := F) (by decide : Odd 3)
  have h := mul_pos (sub_pos.mpr (mono ax)) (sub_pos.mpr (mono ay))
  have eq : (x*y)^3-(a*z)^3=(x^3-a^3)*(y^3-a^3) := by
    linear_combination -a^3*cube
  rw [← eq, sub_pos] at h
  exact mono.lt_iff_lt.mp h

/-- The crossed opposite cover gives the same height bound as the diagonal
cover, using the product of the primitive rectangle heights. -/
theorem crossed_rectangle_height {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {d e M N : ℤ} (dp : 0 < d) (ep : 0 < e)
    (d₀ : d ∣ g 0 0) (dh : d ∣ g 0 2) (dv : d ∣ g 1 0)
    (e₀ : e ∣ g 0 0) (eh : e ∣ g 0 1) (ev : e ∣ g 2 0)
    (north : g 0 2 ≤ d*M) (west : g 2 0 ≤ e*N) : g 2 2 < M*N := by
  have ap := hg.2.1 0 0
  have xp := hg.2.1 0 2
  have yp := hg.2.1 2 0
  have mp := pos_of_mul_pos_right (xp.trans_le north) dp.le
  have np := pos_of_mul_pos_right (yp.trans_le west) ep.le
  have co := crossed_contents_coprime hg prim d₀ dh dv eh ev
  have de : d*e ≤ g 0 0 := Int.le_of_dvd ap (co.mul_dvd d₀ e₀)
  have cube : g 2 2 ^ 3 + g 0 0 ^ 3 = g 0 2 ^ 3 + g 2 0 ^ 3 := by
    rw [add_comm (g 0 2 ^ 3)]
    exact hg.2.2.2.2 2 2
  have xy := boundary_product_lt (hg.2.2.1 0 (by decide : (0:Fin 3)<2))
    (hg.2.2.2.1 0 (by decide : (0:Fin 3)<2)) cube
  apply lt_of_mul_lt_mul_left _ ap.le
  calc
    g 0 0 * g 2 2 < g 0 2 * g 2 0 := xy
    _ ≤ (d*M)*(e*N) := mul_le_mul north west yp.le (mul_nonneg dp.le mp.le)
    _ = (d*e)*(M*N) := by ring
    _ ≤ g 0 0*(M*N) := mul_le_mul_of_nonneg_right de (mul_nonneg mp.le np.le)

section MissingCorner
variable {F : Type*} [Field F]

private def missingValue (a b c : F) : F := b^3+c^3-a^3

private def clearedX (a b c d : F) : F :=
  (b^2*(b+c)-a^3)*d + a*missingValue a b c - a*c^2*(b+c)

private def clearedY (a b c d : F) : F :=
  a*b*d^2 - a^2*c*d + b*missingValue a b c - (c-b)*b*c*(b+c) - a^3*c

private theorem clear_missing_label {a b c d : F} (cube : d^3 = missingValue a b c)
    (nz : (a+d)^3-(b+c)^3 ≠ 0) :
    ((a+d)^3-(b+c)^3)*labelX a b c d = 3*clearedX a b c d ∧
    ((a+d)^3-(b+c)^3)*labelY a b c d = 3*clearedY a b c d := by
  unfold labelX labelY clearedX clearedY
  constructor <;> field_simp [nz] <;> dsimp [missingValue] at cube ⊢
  · linear_combination (d-a + 3*a)*cube
  · linear_combination (c-b + 3*b)*cube

/-- Rationality of a slope in the missing rectangle requires rationality
of the ninth root. This version spells out the degree-three hypothesis. -/
theorem missing_slope_not_rational [CharZero F] [Algebra ℚ F] {a b c : ℚ} {d : F}
    (a0 : a ≠ 0) (b0 : b ≠ 0)
    (cube : d^3 = (b:F)^3 + (c:F)^3 - (a:F)^3)
    (nz : ((a:F)+d)^3-((b:F)+(c:F))^3 ≠ 0)
    (degree : (minpoly ℚ d).natDegree = 3) (u : ℚ) :
    labelY (a:F) (b:F) (c:F) d ≠ (u:F)*labelX (a:F) (b:F) (c:F) d := by
  intro h
  have ⟨hx,hy⟩ := clear_missing_label cube nz
  have hclear : clearedY (a:F) (b:F) (c:F) d = (u:F)*clearedX (a:F) (b:F) (c:F) d := by
    rw [h] at hy
    linear_combination (1/3 : F)*(u:F)*hx - (1/3 : F)*hy
  let p : ℚ[X] := C (a*b)*X^2 + C (-a^2*c-u*(b^2*(b+c)-a^3))*X +
    C (b*missingValue a b c-(c-b)*b*c*(b+c)-a^3*c -
      u*(a*missingValue a b c-a*c^2*(b+c)))
  have eval : aeval d p = 0 := by
    rw [show aeval d p = (a*b : ℚ) • d^2 +
        (-a^2*c-u*(b^2*(b+c)-a^3) : ℚ) • d +
        algebraMap ℚ F (b*missingValue a b c-(c-b)*b*c*(b+c)-a^3*c -
          u*(a*missingValue a b c-a*c^2*(b+c))) by simp [p, Algebra.smul_def]]
    have mapq (q : ℚ) : algebraMap ℚ F q = (q : F) := by
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ F) q
    simp only [Algebra.smul_def, mapq, missingValue]
    push_cast
    dsimp only [clearedX, clearedY, missingValue] at hclear
    linear_combination hclear
  have c2 : p.coeff 2 = a*b := by
    simp only [p, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have p0 : p ≠ 0 := by
    intro e
    rw [e, coeff_zero] at c2
    exact (mul_ne_zero a0 b0) c2.symm
  have p2 : p.natDegree ≤ 2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    simp only [p, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, h0, h1, h2,
      if_false, add_zero]
  have hm := natDegree_le_of_dvd (minpoly.dvd ℚ d eval) p0
  omega

/-- A noncube rational value has cubic minimal polynomial for every cube root. -/
theorem cube_root_degree [CharZero F] [Algebra ℚ F] {W : ℚ} {w : F}
    (hw : w^3 = (W:F)) (noncube : ∀ r : ℚ, r^3 ≠ W) :
    (minpoly ℚ w).natDegree = 3 := by
  let p : ℚ[X] := X^3-C W
  have deg : p.natDegree = 3 := natDegree_X_pow_sub_C
  have irr : Irreducible p := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [deg])
    intro r hr
    apply noncube r
    exact sub_eq_zero.mp (by simpa [p, IsRoot] using hr)
  have e : aeval w p = 0 := by
    have mapq (q : ℚ) : algebraMap ℚ F q = (q : F) := by
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ F) q
    simp [p, mapq, hw]
  have eq := minpoly.eq_of_irreducible_of_monic irr e (monic_X_pow_sub_C W (by decide : 3 ≠ 0))
  rw [← eq, deg]

end MissingCorner

#print axioms boundary_product_lt
#print axioms crossed_rectangle_height
#print axioms clear_missing_label
#print axioms missing_slope_not_rational
#print axioms cube_root_degree
end OMA.SemiMagicCubes.WholeSquarePerpendicularLabel
