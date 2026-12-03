import ResidualRowNorms
import ExclusiveDiagonalSignatureRow

/-! Rows whose primitive denominator is divisible by three. -/

namespace OMA.SemiMagicCubes.ResidualRowThree

open RowLabelDenominators ResidualRowNorms

private theorem complementary_cube (r : Row) (i : Fin 4) :
    3*((((∏ j : Fin 4, r.rootDen j)/r.rootDen i : ℕ) : ZMod 27))^3 = 3 := by
  let D := ∏ j : Fin 4, r.rootDen j
  have one (j : Fin 4) := (ExclusiveDiagonalSieveRow.rootDen_mod r j).1
  have dm : D%3=1 := by
    change (∏ j : Fin 4, r.rootDen j)%3=1
    rw [Fin.prod_univ_four]
    have m (j : Fin 4) : r.rootDen j ≡ 1 [MOD 3] := one j
    exact (((m 0).mul (m 1)).mul (m 2)).mul (m 3)
  have prod := Nat.div_mul_cancel (Finset.dvd_prod_of_mem r.rootDen (Finset.mem_univ i))
  have cp := congrArg (·%3) prod
  change (D/r.rootDen i*r.rootDen i)%3 = D%3 at cp
  rw [Nat.mul_mod,one,dm,Nat.mul_one,Nat.mod_mod] at cp
  let k := (D/r.rootDen i)/3
  have eq : D/r.rootDen i=3*k+1 := by dsimp [k]; omega
  have finite : ∀ x : ZMod 27, 3*(3*x+1)^3=3 := by decide
  change 3*((D/r.rootDen i : ℕ) : ZMod 27)^3=3
  rw [eq]; push_cast; apply finite

/-- The first and outer gap coefficients have the same ratio modulo nine as H and K. -/
theorem outer_ratio (r : Row) (s : r.Differences) (hw : 3∣r.w) :
    r.H*s.twist 2 ≡ r.K*s.twist 0 [MOD 9] := by
  obtain ⟨e,_,he⟩ := ResidualRowDenominator.residual_multiplier r s
  obtain ⟨first,_,outer⟩ := norm_equations r s he
  obtain ⟨k,hk⟩ := hw
  have wc : (r.w : ZMod 27)^3 = 0 := by
    rw [hk]; push_cast; exact (by decide : ∀ x : ZMod 27, (3*x)^3=0) _
  have au : 9*(r.a : ZMod 27) ≠ 0 := by
    intro h
    have d : 27∣9*r.a := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact h)
    have a3 : 3∣r.a := by omega
    exact Nat.prime_three.not_dvd_one (r.cop.gcd_eq_one ▸ Nat.dvd_gcd a3 ⟨k,hk⟩)
  have cell (i : Fin 4) {y g A : ℕ} (eq : y^3=r.a^3+g*r.w^3)
      (row : 3*g*((∏ j : Fin 4,r.rootDen j)/r.rootDen i)^3=e*A*norm r.a y) :
      (3:ZMod 27)*g=e*A*(3*(r.a : ZMod 27)^2) := by
    have yc := congrArg (fun z : ℕ => (z : ZMod 27)) eq
    push_cast at yc; rw [wc,mul_zero,add_zero] at yc
    have sq : ∀ x y : ZMod 27, 9*x≠0 → y^3=x^3 → x^2+x*y+y^2=3*x^2 := by decide
    have cast := congrArg (fun z : ℕ => (z : ZMod 27)) row
    unfold ResidualRowNorms.norm at cast
    push_cast at cast
    rw [mul_right_comm (3:ZMod 27) (g:ZMod 27),complementary_cube, sq _ _ au yc] at cast
    exact cast
  have a := cell 0 r.hb first
  have c := cell 2 r.hc outer
  apply Nat.ModEq.mul_left_cancel' (c:=3) (by decide)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  linear_combination (s.twist 2 : ZMod 27)*a - (s.twist 0 : ZMod 27)*c

def threeClasses : List (ℕ × ℕ × ℕ) := [(1,151,26),(1,7,8),(1147,64477,65624)]

/-- The complete residue test among the seven candidate classes. -/
theorem classes_filter : ExclusiveDiagonalSignature.seven.filter
    (fun t => (152551*t.2.2)%9 == (8727992*t.1)%9) = threeClasses := by decide

theorem row_classes (r : Row) (hH : r.H=152551) (hK : r.K=8727992) (hw : 3∣r.w) :
    (r.differences.twist 0,r.differences.twist 1,r.differences.twist 2) ∈ threeClasses := by
  rw [←classes_filter,List.mem_filter]
  constructor
  · exact ExclusiveDiagonalSignatureRow.row_seven r hH hK
  · apply beq_iff_eq.mpr
    simpa [Nat.ModEq,hH,hK] using outer_ratio r r.differences hw

def multipliers : List ℕ := [1,3,7,19,21,57,133,399]

theorem divisor_399 (e : ℕ) : e∣399 ↔ e ∈ multipliers := by
  by_cases le : e≤399
  · exact (by decide +kernel : ∀ i : Fin 400, i.val∣399 ↔ i.val∈multipliers) ⟨e,by omega⟩
  · constructor
    · intro d; exact (le (Nat.le_of_dvd (by decide) d)).elim
    · intro m; simp [multipliers] at m; omega

theorem scale133_multiplier (r : Row) (s : r.Differences) (hH : r.H=152551) (hK : r.K=8727992) :
    ∃ e ∈ multipliers, 3*s.h=e*(r.w/∏ i : Fin 4,r.rootDen i)^3 ∧ (3∣e ↔ ¬3∣r.w) := by
  obtain ⟨e,d,he⟩ := ResidualRowDenominator.residual_multiplier r s
  rw [hH,hK] at d
  exact ⟨e,(divisor_399 e).mp d,he,three_dvd_multiplier_iff r s he (by rw [hH,hK]; decide)⟩

#print axioms divisor_399
#print axioms scale133_multiplier

#print axioms outer_ratio
#print axioms classes_filter
#print axioms row_classes

end OMA.SemiMagicCubes.ResidualRowThree
