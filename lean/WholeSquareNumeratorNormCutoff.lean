import WholeSquareNumeratorNormSaving

/-! Numerical upper bounds and a conditional integer height cutoff. -/
namespace OMA.SemiMagicCubes.WholeSquareNumeratorNormMedian

open ResearchClaims WholeSquareQuarticNumerator WholeSquarePhasePartition

private theorem med_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < medianQuotient g := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) (i : Fin 3) : 0<c f i / u f i := by
    have dn (j : Fin 3) := (pair_nz hf i j).1
    have cn : c f i ≠ 0 := lcmThree_ne_zero (Nat.gcd_ne_zero_left (dn 0))
      (Nat.gcd_ne_zero_left (dn 0)) (Nat.gcd_ne_zero_left (dn 1))
    have un : u f i ≠ 0 := gcdThree_ne_zero (dn 0)
    have ud : u f i ∣ c f i :=
      (Nat.gcd_dvd_left _ _).trans ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero cn) ud) (Nat.pos_of_ne_zero un)
  unfold medianQuotient both
  exact mul_pos (Finset.prod_pos fun i _ => Int.natCast_pos.mpr (axis hg i))
    (Finset.prod_pos fun i _ => Int.natCast_pos.mpr (axis (f:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) i))

def credit (g : Grid ℤ) := (cancelled g 1)^2 * medianQuotient g

private theorem credit_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<credit g := by
  have gp : 0 < cancelled g 1 := by
    unfold cancelled
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (charge g 1) (packet_pos hg).ne'
  exact mul_pos (pow_pos gp _) (med_pos hg)

theorem weighted_upper {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    16*(numerator g 1)^10 * (credit g)^5 < 3^120*(g 2 2)^239 := by
  have h := whole_saving hg prim (V:=1) one_ne_zero
  rw [one_pow] at h
  calc
    _ = 16*(numerator g 1 * cancelled g 1)^10 * medianQuotient g ^5 := by unfold credit; ring
    _ < _ := h

theorem uniform_upper {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    16*(numerator g 1)^10 < 3^120*(g 2 2)^239 := by
  have pos := credit_pos hg
  have one : (1:ℤ) ≤ credit g := by omega
  have five : (1:ℤ) ≤ credit g ^5 := by simpa using pow_le_pow_left₀ (by decide : (0:ℤ)≤1) one 5
  have le := mul_le_mul_of_nonneg_left five (show 0≤16*(numerator g 1)^10 by positivity)
  rw [mul_one] at le
  exact le.trans_lt (weighted_upper hg prim)

theorem credit_cap {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    16^11 * (credit g)^5 < 3^120*(g 2 2)^159 := by
  let Z := g 2 2
  have zp : 0<Z := hg.2.1 2 2
  have low := numerator_floor hg (by decide : (0:ℤ)<1)
  have low' : 16*Z^8<numerator g 1 := by
    calc
      _ = (4*Z^4)^2 := by ring
      _ < _ := by simpa only [one_mul] using low
  have strict := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ low' (by positivity) (by decide : (10:ℕ)≠0)) (by decide : (0:ℤ)<16))
    (pow_pos (credit_pos hg) 5)
  apply lt_of_mul_lt_mul_left (a:=Z^80) _ (pow_nonneg zp.le _)
  calc
    _ = 16*(16*Z^8)^10 * (credit g)^5 := by ring
    _ < _ := strict
    _ < _ := weighted_upper hg prim
    _ = Z^80 * (3^120 * Z^159) := by change 3^120*Z^239 = _; ring

/-- A lower estimate for the actual cancellation and the step median on
all grids gives an integer search ceiling, with no unspecified constants. -/
theorem cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {C : ℤ} (cp : 0<C) (paid : (g 2 2)^32 ≤ C * credit g) :
    16^11 * g 2 2 < 3^120*C^5 := by
  let Z := g 2 2
  have zp : 0<Z := hg.2.1 2 2
  have lower := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg zp.le 32) paid 5)
    (by decide : (0:ℤ)≤16^11)
  have upper := mul_lt_mul_of_pos_right (credit_cap hg prim) (pow_pos cp 5)
  apply lt_of_mul_lt_mul_left (a:=Z^159) _ (pow_nonneg zp.le _)
  calc
    _ = 16^11*(Z^32)^5 := by ring
    _ ≤ _ := lower
    _ = (16^11*(credit g)^5)*C^5 := by ring
    _ < _ := upper
    _ = Z^159 * (3^120*C^5) := by change 3^120*Z^159*C^5 = _; ring

#print axioms weighted_upper
#print axioms uniform_upper
#print axioms credit_cap
#print axioms cutoff

end OMA.SemiMagicCubes.WholeSquareNumeratorNormMedian
