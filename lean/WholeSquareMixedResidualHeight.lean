import WholeSquareMixedHeight
import WholeSquareMixedVandermondeArithmetic
import WholeSquareUniformGap
import WholeSquareSharpAxialGap

/-! Scale-homogeneous bounds for the gap product and its residual modulo the mixed minor. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedResidualHeight

open ResearchClaims WholeSquareMixedMinor WholeSquareMixedVandermonde WholeSquarePrimitiveFiniteness

private theorem span_cube_lt_gap {a b s : ℤ} (ha : 0 < a) (ab : a < b) (hs : s < b-a) :
    s^3 < b^3-a^3 := by
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  exact (cube hs).trans (by
    nlinarith only [mul_pos (mul_pos ha (ha.trans ab)) (sub_pos.mpr ab)])

private theorem rectangle_spans {g : Grid ℤ} (hg : SortedRootGrid g)
    {i k j l : Fin 3} (ik : i < k) (jl : j < l) :
    let s := g i l + g k j - g i j - g k l
    0 < s ∧ s^3 < g k 0^3 - g i 0^3 ∧ s^3 < g 0 l^3 - g 0 j^3 := by
  let s := g i l + g k j - g i j - g k l
  have sa : 0 < s := mixed_difference_pos _ _ _ _ (hg.2.1 i j)
    (hg.2.2.1 i jl) (hg.2.2.2.1 j ik) (by linarith only [AxialSearch.rectangle hg i k j l])
  have v : s < g k j - g i j := by
    dsimp [s]
    linarith only [hg.2.2.2.1 l ik]
  have h : s < g i l - g i j := by
    dsimp [s]
    linarith only [hg.2.2.1 k jl]
  have vg := span_cube_lt_gap (hg.2.1 i j) (hg.2.2.2.1 j ik) v
  have hg' := span_cube_lt_gap (hg.2.1 i j) (hg.2.2.1 i jl) h
  exact ⟨sa, by linarith only [vg,AxialSearch.rectangle hg i k j 0],
    by linarith only [hg',AxialSearch.rectangle hg i 0 j l]⟩

private theorem axis_bound {f : Grid ℤ} {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (first : x^3 < SixGaps.gap f 0) (outer : (x+y)^3 < SixGaps.gap f 1)
    (last : y^3 < SixGaps.gap f 2) :
    x^3*(x+y)^3*y^3 < ∏ s, SixGaps.gap f s := by
  have sum := pow_pos (add_pos hx hy) 3
  have fp := (pow_pos hx 3).trans first
  rw [Fin.prod_univ_three]
  calc
    _ < (SixGaps.gap f 0*(x+y)^3)*y^3 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right first sum) (pow_pos hy 3)
    _ < (SixGaps.gap f 0*SixGaps.gap f 1)*y^3 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left outer fp) (pow_pos hy 3)
    _ < _ := mul_lt_mul_of_pos_left last (mul_pos fp (sum.trans outer))

/-- The gap product dominates the ninth power of the mixed minor. -/
theorem minor_ninth {g : Grid ℤ} (hg : SortedRootGrid g) :
    64*(minor g)^9 < SixGaps.gapProduct g := by
  let x := m g 0 0
  let y := m g 1 1
  let S := WholeSquareMixedHeight.outer g
  let T := x^3*(x+y)^3*y^3
  have i01 : (0 : Fin 3) < 1 := by decide
  have i12 : (1 : Fin 3) < 2 := by decide
  have i02 : (0 : Fin 3) < 2 := by decide
  have first : 0 < x ∧ x^3 < SixGaps.gap g 0 ∧ x^3 < SixGaps.gap (SixGaps.transpose g) 0 :=
    rectangle_spans hg i01 i01
  have last : 0 < y ∧ y^3 < SixGaps.gap g 2 ∧ y^3 < SixGaps.gap (SixGaps.transpose g) 2 :=
    rectangle_spans hg i12 i12
  have outside : 0 < S ∧ S^3 < SixGaps.gap g 1 ∧ S^3 < SixGaps.gap (SixGaps.transpose g) 1 :=
    rectangle_spans hg i02 i02
  have p01 : 0 < m g 0 1 := (rectangle_spans hg i01 i12).1
  have p10 : 0 < m g 1 0 := (rectangle_spans hg i12 i01).1
  have sum : x + m g 0 1 + m g 1 0 + y = S := WholeSquareMixedDistortion.mixed_sum g
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have both : (x+y)^3 ≤ S^3 := cube.monotone (by linarith only [sum,p01,p10])
  have v : T < ∏ s, SixGaps.gap g s :=
    axis_bound first.1 last.1 first.2.1 (both.trans_lt outside.2.1) last.2.1
  have h : T < ∏ s, SixGaps.gap (SixGaps.transpose g) s :=
    axis_bound first.1 last.1 first.2.2 (both.trans_lt outside.2.2) last.2.2
  have tp : 0 < T := mul_pos
    (mul_pos (pow_pos first.1 3) (pow_pos (add_pos first.1 last.1) 3)) (pow_pos last.1 3)
  have det : minor g < x*y := by
    change x*y - m g 0 1*m g 1 0 < x*y
    exact sub_lt_self _ (mul_pos p01 p10)
  have amgm : 4*(x*y) ≤ (x+y)^2 := by nlinarith only [sq_nonneg (x-y)]
  have powered := cube.monotone amgm
  calc
    _ < 64*(x*y)^9 := mul_lt_mul_of_pos_left
      ((Odd.strictMono_pow (R := ℤ) (by decide : Odd 9)) det) (by decide)
    _ = (4*(x*y))^3*(x^6*y^6) := by ring
    _ ≤ ((x+y)^2)^3*(x^6*y^6) := mul_le_mul_of_nonneg_right powered
      (mul_nonneg (pow_nonneg first.1.le 6) (pow_nonneg last.1.le 6))
    _ = T*T := by unfold T; ring
    _ < _ := (mul_lt_mul_of_pos_right v tp).trans (mul_lt_mul_of_pos_left h (tp.trans v))

/-- The ninth power of the residual dominates the eighth power of the gap product. -/
theorem residual_ninth {g : Grid ℤ} (hg : SortedRootGrid g) :
    64*(SixGaps.gapProduct g)^8 < (residual g)^9 := by
  let Δ := SixGaps.gapProduct g
  let d := captured g
  let R := residual g
  have dp : 0 ≤ d := by unfold d captured; positivity
  have le : d ≤ minor g := Int.le_of_dvd (minor_pos_int hg) (Int.gcd_dvd_right _ _)
  have low : 64*d^9 < Δ := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dp le 9) (by decide)).trans_lt (minor_ninth hg)
  have fac : Δ = d*R := residual_factor g
  have scaled : Δ*(64*Δ^8) < Δ*R^9 := by
    calc
      _ = 64*Δ^9 := by ring
      _ = (64*d^9)*R^9 := by rw [fac,mul_pow,←mul_assoc]
      _ < _ := mul_lt_mul_of_pos_right low (pow_pos (residual_pos hg) 9)
  exact lt_of_mul_lt_mul_left scaled (ResidualGapProduct.gapProduct_pos hg).le

theorem height_lower {g : Grid ℤ} (hg : SortedRootGrid g) :
    64*(g 2 2)^96 < 64*(SixGaps.gapProduct g)^8 ∧
    64*(g 2 2)^96 < (residual g)^9 := by
  have lower : (g 2 2)^12 < SixGaps.gapProduct g := WholeSquareUniformGap.height_twelfth hg
  have powered : ((g 2 2)^12)^8 < (SixGaps.gapProduct g)^8 :=
    pow_lt_pow_left₀ lower (pow_nonneg (hg.2.1 2 2).le 12) (by decide)
  have bound : 64*(g 2 2)^96 < 64*(SixGaps.gapProduct g)^8 := by
    simpa only [← pow_mul] using mul_lt_mul_of_pos_left powered (by decide : (0 : ℤ) < 64)
  exact ⟨bound, bound.trans (residual_ninth hg)⟩

/-- The smallest axial gap is attained among the four adjacent pairs. -/
def minGap (g : Grid ℤ) : ℤ :=
  min (min (SixGaps.gap g 0) (SixGaps.gap g 2))
    (min (SixGaps.gap (SixGaps.transpose g) 0) (SixGaps.gap (SixGaps.transpose g) 2))

theorem minGap_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < minGap g :=
  lt_min (lt_min (ResidualGapProduct.gap_pos hg 0).1 (ResidualGapProduct.gap_pos hg 2).1)
    (lt_min (ResidualGapProduct.gap_pos hg 0).2 (ResidualGapProduct.gap_pos hg 2).2)

private theorem minGap_le (g : Grid ℤ) (s : Fin 3) (hs : s ≠ 1) :
    minGap g ≤ SixGaps.gap g s ∧ minGap g ≤ SixGaps.gap (SixGaps.transpose g) s := by
  have v : minGap g ≤ min (SixGaps.gap g 0) (SixGaps.gap g 2) := min_le_left _ _
  have h : minGap g ≤ min (SixGaps.gap (SixGaps.transpose g) 0)
      (SixGaps.gap (SixGaps.transpose g) 2) := min_le_right _ _
  fin_cases s
  · exact ⟨v.trans (min_le_left _ _),h.trans (min_le_left _ _)⟩
  · exact (hs rfl).elim
  · exact ⟨v.trans (min_le_right _ _),h.trans (min_le_right _ _)⟩

theorem minGap_axial (g : Grid ℤ) : WholeSquarePrimitiveFiniteness.Axial g (minGap g) := by
  have combine {a b : ℤ} (ha : Axial g a) (hb : Axial g b) : Axial g (min a b) := by
    rcases le_total a b with h | h
    · simpa only [min_eq_left h] using ha
    · simpa only [min_eq_right h] using hb
  exact combine (combine ⟨0,1,by decide,Or.inr rfl⟩ ⟨1,2,by decide,Or.inr rfl⟩)
    (combine ⟨0,1,by decide,Or.inl rfl⟩ ⟨1,2,by decide,Or.inl rfl⟩)

theorem minimum_lower {g : Grid ℤ} (hg : SortedRootGrid g) :
    2^22*(minGap g)^48 < (residual g)^9 := by
  let H := minGap g
  have hp := minGap_pos hg
  have floor : 4*H^6 ≤ SixGaps.gapProduct g := WholeSquareUniformGap.product_floor hp (minGap_le g)
  have powered := pow_le_pow_left₀ (by positivity : 0 ≤ 4*H^6) floor 8
  calc
    _ = 64*(4*H^6)^8 := by change (2 : ℤ)^22*H^48 = _; ring
    _ ≤ 64*(SixGaps.gapProduct g)^8 := mul_le_mul_of_nonneg_left powered (by decide)
    _ < _ := residual_ninth hg

/-- A bound on the actual residual suffices. -/
theorem residual_fifth_power_cap {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (cap : residual g ≤ C*(minGap g)^5) : 2^22*(minGap g)^3 < C^9 := by
  let H := minGap g
  have hp : 0 < H := minGap_pos hg
  have powered := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 9)).monotone cap
  have scaled : (2^22*H^3)*H^45 < C^9*H^45 := by
    calc
      _ = 2^22*H^48 := by ring
      _ < (residual g)^9 := minimum_lower hg
      _ ≤ (C*H^5)^9 := powered
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right scaled (pow_nonneg hp.le 45)

/-- Any multiplicative saving over the critical ninth-power bound is bounded absolutely. -/
theorem critical_saving {g : Grid ℤ} (hg : SortedRootGrid g) {L C : ℤ}
    (pos : 0 < L) (cap : L*(residual g)^9 ≤ C*(minGap g)^48) : 2^22*L < C := by
  have lt := (mul_lt_mul_of_pos_left (minimum_lower hg) pos).trans_le cap
  apply lt_of_mul_lt_mul_right _ (pow_nonneg (minGap_pos hg).le 48)
  linarith only [lt]

/-- Convert a fifth-power residual cap directly into an explicit height cutoff. -/
theorem height_of_residual_cap {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (cap : residual g ≤ C*(minGap g)^5) :
    2^22*972*(g 2 2-1)^4 < C^9 := by
  have gap := (WholeSquareSharpAxialGap.axial_bound hg (minGap_axial g)).1
  have lt := mul_lt_mul_of_pos_left gap (by decide : (0:ℤ) < 2^22)
  rw [← mul_assoc] at lt
  exact lt.trans (residual_fifth_power_cap hg cap)

/-- Bounding the full product supported on the remaining primes is sufficient as well. -/
theorem fifth_power_cap {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ}
    (cap : uncoveredProduct g ≤ C*(minGap g)^5) : 2^22*(minGap g)^3 < C^9 := by
  have up : 0 < uncoveredProduct g := by
    linarith only [uncovered_lower hg,pow_pos (hg.2.1 0 0) 16]
  exact residual_fifth_power_cap hg ((Int.le_of_dvd up (residual_dvd_uncovered hg)).trans cap)

theorem finite_of_uniform_cap {C : ℤ}
    (cap : ∀ g ∈ WholeSquarePrimitiveFiniteness.candidates, uncoveredProduct g ≤ C*(minGap g)^5) :
    WholeSquarePrimitiveFiniteness.candidates.Finite := by
  apply WholeSquarePrimitiveFiniteness.finite_iff_bounded_gap.mpr
  refine ⟨C^9,fun g hg => ⟨minGap g,minGap_axial g,?_⟩⟩
  have hp := minGap_pos hg.1
  have one : 1 ≤ minGap g := by omega
  have cube : minGap g ≤ (minGap g)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ one (show 1 ≤ 3 by decide)
  have stronger : (minGap g)^3 ≤ 2^22*(minGap g)^3 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (by decide : (1 : ℤ) ≤ 2^22) (pow_nonneg hp.le 3)
  exact (cube.trans stronger).trans (fifth_power_cap hg.1 (cap g hg)).le

#print axioms minor_ninth
#print axioms residual_ninth
#print axioms height_lower
#print axioms minimum_lower
#print axioms residual_fifth_power_cap
#print axioms critical_saving
#print axioms height_of_residual_cap
#print axioms fifth_power_cap
#print axioms finite_of_uniform_cap

end OMA.SemiMagicCubes.WholeSquareMixedResidualHeight
