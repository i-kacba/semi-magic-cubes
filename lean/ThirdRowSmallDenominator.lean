import ThirdRowDenominator
import ThirdColumnCompletion

/-! Complete search of third rows of small reduced root denominator, at scale 133. -/

namespace OMA.SemiMagicCubes.ThirdRowDenominator

private def stepOK (w h : ℕ) : Bool :=
  let D := 152551*w^3
  if D % h ≠ 0 then true else
    let s := Nat.sqrt ((4*(D/h)-h^2)/3)
    let a := (s-h)/2
    if (a+h)^3 ≠ a^3+D then true else
      decide (a = 24*w ∨ 3*a = 115*w) || ThirdColumn.notCube (a^3+8727992*w^3)

private def rowOK (w : ℕ) : Bool := (List.range (54*w)).all (stepOK w)

private theorem classify {w a b c : ℕ} (hw : 0 < w) (ha : 0 < a) (ok : rowOK w = true)
    (hb : b^3 = a^3+152551*w^3) (hc : c^3 = a^3+8727992*w^3) :
    a = 24*w ∨ 3*a = 115*w := by
  let D := 152551*w^3
  have hp : 0 < D := by dsimp [D]; positivity
  have hab : a < b := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    omega
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  have hh : 0 < h := by omega
  have e : (a+h)^3 = a^3+D := hb
  have hcube := ThirdColumn.cube_lt_of_pair ha hh e
  have bound : h < 54*w := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [mul_pow]; dsimp [D] at hcube; omega
  have hOK := List.all_eq_true.mp ok h (List.mem_range.mpr bound)
  obtain ⟨hd,hs⟩ := (AxialSearch.divisor_square_iff hh).mp e
  have sq : (4*(D/h)-h^2)/3 = (2*a+h)^2 := by omega
  have start : (Nat.sqrt ((4*(D/h)-h^2)/3) - h)/2 = a := by rw [sq,Nat.sqrt_eq']; omega
  change (if D % h ≠ 0 then true else _) = true at hOK
  simp only [Nat.mod_eq_zero_of_dvd hd,ne_eq,not_true_eq_false,if_false] at hOK
  change (if _ ≠ _ then true else _) = true at hOK
  rw [start,if_neg (not_not_intro e)] at hOK
  rcases Bool.or_eq_true_iff.mp hOK with known | bad
  · exact of_decide_eq_true known
  · exact False.elim (ThirdColumn.notCube_spec bad c hc)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem table : (List.range 102).all rowOK = true := by decide +kernel

/-- Only the two known starting roots occur for w up to 101; a,b,c have no size cutoff. -/
theorem small_root_den {w a b c : ℕ} (hw : 0 < w) (hbnd : w ≤ 101) (ha : 0 < a)
    (hb : b^3 = a^3+152551*w^3) (hc : c^3 = a^3+8727992*w^3) :
    a = 24*w ∨ 3*a = 115*w :=
  classify hw ha (List.all_eq_true.mp table w (List.mem_range.mpr (by omega))) hb hc

/-- The reduced base denominator bound is exactly the corresponding bound at scale 133. -/
theorem small_base_den {T : ℚ} (h : Compatible T) (hbnd : T.den ≤ 133*101^3) :
    T = 13824/133 ∨ T = 1520875/3591 := by
  obtain ⟨ht,a,b,c,w,hw,ha,hd,hb,hc⟩ := compatible_iff.mp h
  have wle : w ≤ 101 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    omega
  have hpos := Rat.num_pos.mpr ht
  have hnum : T.num = (a:ℤ)^3 := by
    have := congrArg (fun n : ℕ => (n:ℤ)) ha
    simpa [Int.natAbs_of_nonneg hpos.le] using this
  have apos : 0 < a := by
    by_contra! hz
    have eq : a = 0 := by omega
    rw [hnum,eq] at hpos
    norm_num at hpos
  have value : T*((133:ℚ)*w^3) = (a:ℚ)^3 := by
    have := T.mul_den_eq_num
    rw [hd,hnum] at this
    exact_mod_cast this
  rcases small_root_den hw wle apos hb hc with e | e
  · left
    have eq : (a:ℚ)^3 = (24*w : ℚ)^3 := by exact_mod_cast congrArg (·^3) e
    rw [eq] at value
    have nz : (w:ℚ)^3 ≠ 0 := by positivity
    apply (eq_div_iff (by norm_num)).mpr
    apply mul_right_cancel₀ nz
    linear_combination value
  · right
    have eq : (3*a : ℚ)^3 = (115*w : ℚ)^3 := by exact_mod_cast congrArg (·^3) e
    have nz : (w:ℚ)^3 ≠ 0 := by positivity
    apply (eq_div_iff (by norm_num)).mpr
    apply mul_right_cancel₀ nz
    linear_combination 27*value + eq

#print axioms small_root_den
#print axioms small_base_den

end OMA.SemiMagicCubes.ThirdRowDenominator
