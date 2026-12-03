import WholeSquareCriticalHeronNonzero

/-! A polynomial height bound in the critical gap ratio, valid on both
discriminant branches. All exponents and constants are integral. -/
namespace OMA.SemiMagicCubes.WholeSquareCriticalGapPolynomial

open ResearchClaims WholeSquareFarArmSteps WholeSquarePrimitiveFiniteness
open WholeSquareWideArithmetic

def multiplier : ℤ := 301*540^6
def coefficient : ℤ := 175000000000000*multiplier^71

private theorem multiplier_pos : 1 ≤ multiplier := by norm_num [multiplier]
private theorem coefficient_pos : 1 ≤ coefficient :=
  one_le_mul_of_one_le_of_one_le (by decide) (one_le_pow₀ multiplier_pos)

theorem bounded_steps {g : Grid ℤ} (hg : SortedRootGrid g) {T K : ℤ}
    (steps : ∀ i, g i 1-g i 0 ≤ T) (span : g 2 2-g 0 2 ≤ K) :
    height g ≤ 175000000000000*(T+K)^71 := by
  by_cases zero : WholeSquareCriticalHeron.gridDisc g = 0
  · have h := WholeSquareCriticalHeron.grid_zero hg zero
    have a1 : 1 ≤ g 0 1-g 0 0 := sub_pos.mpr (hg.2.2.1 0 (by decide))
    have k1 : 1 ≤ K :=
      (sub_pos.mpr (hg.2.2.2.1 2 (show (0:Fin 3)<2 by decide)) : 0 < g 2 2-g 0 2).trans_le span
    have t1 := a1.trans (steps 0)
    have z1 : 1 ≤ height g := hg.2.1 2 2
    calc
      height g ≤ height g ^4 := by simpa using pow_le_pow_right₀ z1 (show 1 ≤ 4 by decide)
      _ ≤ (g 0 1-g 0 0)^21 := h.le
      _ ≤ (T+K)^21 := pow_le_pow_left₀ (by omega) (by linarith only [steps 0,k1]) _
      _ ≤ (T+K)^71 := pow_le_pow_right₀ (by omega) (by decide)
      _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (by omega) _) (by decide)
  · exact WholeSquareCriticalHeronNonzero.grid_height_cleared hg steps span zero

private theorem first_gap {C : ℤ} (c1 : 1 ≤ C) (g : Grid ℤ) (hg : SortedRootGrid g)
    (cap : (gapH g 0 1)^3 ≤ C*(height g)^4) : height g ≤ coefficient*C^355 := by
  let a := stepH g 0 1
  let b := stepV g 1 2
  let k := stepV g 0 2
  have a1 : 1 ≤ a := sub_pos.mpr (hg.2.2.1 2 (by decide))
  have b1 : 1 ≤ b := sub_pos.mpr (hg.2.2.2.1 2 (by decide))
  have bk : b ≤ k := by
    have e := hg.2.2.2.1 2 (show (0:Fin 3)<1 by decide)
    change g 0 2 < g 1 2 at e
    dsimp [b,k,stepV,farV]
    omega
  have k1 := b1.trans bk
  have joint := (critical_span_product (AxialSearch.transpose_grid hg)).trans_le cap
  change a^3*k^2*(height g)^4 < C*(height g)^4 at joint
  have budget := (lt_of_mul_lt_mul_right joint (pow_nonneg (show 0 ≤ height g from (hg.2.1 2 2).le) 4)).le
  have ac : a ≤ C := calc
    a ≤ a^3 := by simpa using pow_le_pow_right₀ a1 (show 1 ≤ 3 by decide)
    _ ≤ a^3*k^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ k1)
    _ ≤ _ := budget
  have kc : k ≤ C := calc
    k ≤ k^2 := by simpa using pow_le_pow_right₀ k1 (show 1 ≤ 2 by decide)
    _ ≤ a^3*k^2 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ a1)
    _ ≤ _ := budget
  let m := 12*a*(45*a*b)
  let l := 100*m^6
  have m1 : 1 ≤ m := by change 0 < 12*a*(45*a*b); positivity
  have l1 : 1 ≤ l := by change 0 < 100*m^6; positivity
  have lbound : l ≤ 100*540^6*C^4 := calc
    l = 100*540^6*(a^12*b^6) := by dsimp [m,l]; ring
    _ ≤ 100*540^6*(a^12*k^8) := by
      have e := (pow_le_pow_left₀ (by omega : 0 ≤ b) bk 6).trans (pow_le_pow_right₀ k1 (show 6≤8 by decide))
      gcongr
    _ = 100*540^6*(a^3*k^2)^4 := by ring
    _ ≤ _ := by gcongr
  let W := multiplier*C^5
  have w1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le multiplier_pos (one_le_pow₀ c1)
  have c5 : C ≤ C^5 := by simpa using pow_le_pow_right₀ c1 (show 1≤5 by decide)
  have total : 3*a*l+k ≤ W := calc
    _ ≤ 3*C*(100*540^6*C^4)+C^5 := add_le_add (by gcongr) (kc.trans c5)
    _ ≤ W := by dsimp [W,multiplier]; nlinarith only [pow_nonneg (show 0 ≤ C by omega) 5]
  have lw : l ≤ W := by
    have le := le_mul_of_one_le_left (by omega : 0 ≤ l) (show 1 ≤ 3*a by omega)
    omega
  have mw : m ≤ W := by
    have e : m ≤ m^6 := by simpa using pow_le_pow_right₀ m1 (show 1≤6 by decide)
    dsimp [l] at lw
    omega
  have z : height g ≤ 175000000000000*W^71 := by
    obtain small | steps := one_incident_three_steps hg (show (1:Fin 3)<2 by decide) (show (0:Fin 3)<1 by decide)
    · change height g ≤ max (l^2) (m^21) at small
      apply small.trans
      apply (max_le _ _).trans (le_mul_of_one_le_left (show 0 ≤ W^71 by positivity) (by decide : (1:ℤ) ≤ 175000000000000))
      · exact (pow_le_pow_left₀ (by omega) lw 2).trans (pow_le_pow_right₀ w1 (show 2≤71 by decide))
      · exact (pow_le_pow_left₀ (by omega) mw 21).trans (pow_le_pow_right₀ w1 (show 21≤71 by decide))
    · have h := bounded_steps hg (T := 3*a*l) (K := k) steps (by rfl)
      exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) total _) (by decide))
  calc
    height g ≤ 175000000000000*W^71 := z
    _ = coefficient*C^355 := by dsimp [coefficient,W]; rw [mul_pow,←pow_mul]; ring

theorem height_bound {g : Grid ℤ} (hg : SortedRootGrid g) {C H : ℤ} (c1 : 1 ≤ C)
    (axis : Axial g H) (cap : H^3 ≤ C*(height g)^4) :
    height g ≤ coefficient*C^355 := by
  have e := height_of_critical_gap_of_first (first_gap c1) hg axis cap
  have cc : C ≤ C^355 := by simpa using pow_le_pow_right₀ c1 (show 1≤355 by decide)
  exact e.trans (max_le (cc.trans (le_mul_of_one_le_left (by positivity) coefficient_pos)) le_rfl)

/-- Every axial cube gap gains a positive power over the fourth-power estimate. -/
theorem gap_power {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ} (axis : Axial g H) :
    (height g)^1421 ≤ coefficient*2^355*H^1065 := by
  let Z := height g
  have zp : 0 < Z := hg.2.1 2 2
  have z4 : 0 < Z^4 := pow_pos zp _
  have low : Z^4 ≤ H^3 := (fourth_lt_cube hg axis).le
  let C := H^3 / Z^4 + 1
  have c1 : 1 ≤ C := by dsimp [C]; have := Int.ediv_nonneg (z4.le.trans low) z4.le; omega
  have cap : H^3 ≤ C*Z^4 := by
    dsimp [C]
    have eq := Int.emod_add_ediv_mul (H^3) (Z^4)
    have lt := Int.emod_lt_of_pos (H^3) z4
    rw [add_mul,one_mul]
    omega
  have cost : C*Z^4 ≤ 2*H^3 := by
    have low' := Int.ediv_mul_le (H^3) z4.ne'
    dsimp [C]; rw [add_mul,one_mul]; omega
  calc
    Z^1421 = Z*(Z^4)^355 := by rw [←pow_mul]; ring
    _ ≤ (coefficient*C^355)*(Z^4)^355 := mul_le_mul_of_nonneg_right (height_bound hg c1 axis cap) (by positivity)
    _ = coefficient*(C*Z^4)^355 := by rw [mul_pow]; ring
    _ ≤ coefficient*(2*H^3)^355 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cost _) (by have := coefficient_pos; omega)
    _ = coefficient*2^355*H^1065 := by rw [mul_pow,←pow_mul,mul_assoc]

/-- An upper gap estimate slightly above the critical exponent still
yields a computable box, linear in the constant of its powered form. -/
theorem height_of_supercritical_gap {g : Grid ℤ} (hg : SortedRootGrid g) {H C : ℤ}
    (axis : Axial g H) (cap : H^2130 ≤ C*(height g)^2841) :
    height g ≤ (coefficient*2^355)^2*C := by
  let Z := height g
  let B := coefficient*2^355
  have zp : 0 < Z := hg.2.1 2 2
  have low : Z^1421 ≤ B*H^1065 := gap_power hg axis
  have sq := pow_le_pow_left₀ (pow_nonneg zp.le 1421) low 2
  have big : Z*Z^2841 ≤ (B^2*C)*Z^2841 := calc
    Z*Z^2841 = (Z^1421)^2 := by rw [←pow_mul,←pow_succ']
    _ ≤ (B*H^1065)^2 := sq
    _ = B^2*H^2130 := by rw [mul_pow,←pow_mul]
    _ ≤ B^2*(C*Z^2841) := mul_le_mul_of_nonneg_left cap (sq_nonneg _)
    _ = _ := by rw [mul_assoc]
  exact le_of_mul_le_mul_right big (pow_pos zp _)

#print axioms bounded_steps
#print axioms height_bound
#print axioms gap_power
#print axioms height_of_supercritical_gap

end OMA.SemiMagicCubes.WholeSquareCriticalGapPolynomial
