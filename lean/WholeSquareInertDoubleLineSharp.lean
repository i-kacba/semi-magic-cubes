import WholeSquareInertNonunitControl
import WholeSquareMixedVandermonde

/-! A 5-adic double line that attains the valuation loss of ten times the common depth. -/
namespace OMA.SemiMagicCubes.WholeSquareInertDoubleLineSharp

open Matrix
open WholeSquareInertNonunitControl (Mat gapProduct principal_root_congr)
open WholeSquareMixedMinor WholeSquareMixedVandermonde

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local notation "R" => ℤ_[5]
local notation "red" => PadicInt.toZMod

def values {A : Type} [Ring A] (T : A) : Mat A :=
  !![T, 2*T, T+1; 8*T, 9*T, 8*T+1; 27*T, 28*T, 27*T+1]

private theorem is_unit {x : R} (h : red x ≠ 0) : IsUnit x := by
  by_contra hn
  have dv := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hn)
  rcases dv with ⟨y,hy⟩
  apply h
  rw [hy, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

private theorem exact_factor {x : R} (n : ℕ) (u : red x ≠ 0) :
    (5^n*x : R) ≠ 0 ∧ (5^n*x : R).valuation = n := by
  have x0 := (is_unit u).ne_zero
  have h0 : x.valuation = 0 := by
    by_contra h
    have d := (PadicInt.mem_span_pow_iff_le_valuation x x0 1).2 (by omega)
    rw [pow_one, Ideal.mem_span_singleton] at d
    rcases d with ⟨y,hy⟩
    exact u (by rw [hy, map_mul, map_natCast, ZMod.natCast_self, zero_mul])
  have v := PadicInt.valuation_p_pow_mul n x x0
  rw [h0, add_zero] at v
  exact ⟨mul_ne_zero (pow_ne_zero _ (by norm_num)) x0, v⟩

private theorem close_to_one {t : R} (ht : red t = 0) (a : R) :
    ∃ z q : R, z^3 = a*t^3+1 ∧ z=1+t^3*q := by
  have derivative : ‖3*(1:R)^2‖ = 1 := by
    simpa using PadicInt.isUnit_iff.mp (is_unit (x := 3) (by rw [map_ofNat]; decide))
  obtain ⟨z,hz⟩ : ∃ z : R, z^3 = a*t^3+1 := by
    apply SixGapSharpness.hensel_cube (a := 1)
    rw [derivative]
    simp only [one_pow]
    rw [PadicInt.norm_lt_one_iff_dvd]
    have dvd : ((5 : ℕ) : R) ∣ t := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
      exact ht
    rw [show (1:R)-(a*t^3+1) = -(a*t^3) by ring, dvd_neg]
    exact dvd_mul_of_dvd_right (dvd_pow dvd (by decide : (3:ℕ) ≠ 0)) _
  have hn : (-z)^3=(-a)*t^3-1 := by rw [neg_pow, hz]; ring
  obtain ⟨q,hq⟩ := principal_root_congr (p := 5) (by decide) hn
  exact ⟨z,-q,hz,by linear_combination -hq⟩

private theorem red_root {x : R} {n a : ℕ} (h : x^3=(n:R)) (h' : (a:ZMod 5)^3=(n:ZMod 5)) :
    red x = (a:ZMod 5) := by
  apply (by decide : Function.Injective (fun y : ZMod 5 => y^3))
  have e := congrArg red h
  simp only [map_pow,map_natCast] at e
  exact e.trans h'.symm

/-- All six nonunit roots have depth s. The three remaining roots are units.
The six-gap valuation is 12s and the mixed minor has valuation 2s. -/
theorem sharp_example {s : ℕ} (hs : 0 < s) :
    let t := (5 : R)^s
    ∃ g : ResearchClaims.Grid R, (∀ i j, g i j ^ 3 = values (t^3) i j) ∧
      (∀ i j : Fin 3, j ≠ 2 → g i j ≠ 0 ∧ (g i j).valuation = s) ∧
      (∀ i, IsUnit (g i 2)) ∧
      (gapProduct (values (t^3))).valuation = 12*s ∧
      minor g ≠ 0 ∧ (minor g).valuation = 2*s := by
  let t := (5 : R)^s
  have ht : red t = 0 := by
    rw [map_pow, show red (5:R)=0 by rw [map_ofNat]; decide, zero_pow hs.ne']
  obtain ⟨a,ha⟩ := SixGapSharpness.cube_of_mod_p (p := 5) (u := 2) (a := 3) (by decide) (by decide)
  obtain ⟨b,hb⟩ := SixGapSharpness.cube_of_mod_p (p := 5) (u := 9) (a := 4) (by decide) (by decide)
  obtain ⟨c,hc⟩ := SixGapSharpness.cube_of_mod_p (p := 5) (u := 28) (a := 2) (by decide) (by decide)
  have a3 : a^3 = (2:R) := by simpa using ha
  have b3 : b^3 = (9:R) := by simpa using hb
  have c3 : c^3 = (28:R) := by simpa using hc
  have ar : red a = 3 := red_root (n:=2) (a:=3) a3 (by decide)
  have br : red b = 4 := red_root (n:=9) (a:=4) b3 (by decide)
  have cr : red c = 2 := red_root (n:=28) (a:=2) c3 (by decide)
  obtain ⟨z₀,q₀,h₀,e₀⟩ := close_to_one ht 1
  obtain ⟨z₁,q₁,h₁,e₁⟩ := close_to_one ht 8
  obtain ⟨z₂,q₂,h₂,e₂⟩ := close_to_one ht 27
  let g : ResearchClaims.Grid R := !![t,t*a,z₀; 2*t,t*b,z₁; 3*t,t*c,z₂]
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · change ∀ i j, g i j ^ 3 = values (t^3) i j
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [g, values, a3,b3,c3,h₀,h₁,h₂,mul_pow] <;> ring
  · have nz1 : red (1:R) ≠ 0 := by simp
    have nz2 : red (2:R) ≠ 0 := by rw [map_ofNat]; decide
    have nz3 : red (3:R) ≠ 0 := by rw [map_ofNat]; decide
    have nza : red a ≠ 0 := by rw [ar]; decide
    have nzb : red b ≠ 0 := by rw [br]; decide
    have nzc : red c ≠ 0 := by rw [cr]; decide
    have depth {x : R} (h : red x ≠ 0) : t*x ≠ 0 ∧ (t*x).valuation = s := exact_factor s h
    intro i j hj
    fin_cases i <;> fin_cases j
    · change t ≠ 0 ∧ t.valuation = s
      simpa only [mul_one] using depth nz1
    · exact depth nza
    · exact (hj rfl).elim
    · change 2*t ≠ 0 ∧ (2*t).valuation = s
      simpa only [mul_comm t (2:R)] using depth nz2
    · exact depth nzb
    · exact (hj rfl).elim
    · change 3*t ≠ 0 ∧ (3*t).valuation = s
      simpa only [mul_comm t (3:R)] using depth nz3
    · exact depth nzc
    · exact (hj rfl).elim
  · intro i
    apply is_unit
    fin_cases i <;> simp [g,e₀,e₁,e₂,ht]
  · have e : gapProduct (values (t^3)) = t^12*(3458*(1-t^3)) := by
      simp [gapProduct, values]
      ring
    rw [e, show t^12 = (5:R)^(12*s) by dsimp [t]; rw [← pow_mul, Nat.mul_comm]]
    apply (exact_factor _ ?_).2
    rw [map_mul, map_sub, map_pow, ht, zero_pow (by decide : (3:ℕ) ≠ 0), map_one, sub_zero, mul_one, map_ofNat]
    decide
  · let U := (b-a-1)*(-2+t^2*(q₂-q₀))-(c-a-2)*(-1+t^2*(q₁-q₀))
    have e : minor g = t^2*U := by
      rw [corner_minor]
      change (t*b-2*t-t*a+t)*(z₂-3*t-z₀+t)-(z₁-2*t-z₀+t)*(t*c-3*t-t*a+t) = _
      rw [e₀,e₁,e₂]
      dsimp only [U]
      ring
    rw [e, show t^2 = (5:R)^(2*s) by dsimp [t]; rw [← pow_mul, Nat.mul_comm]]
    apply exact_factor
    dsimp [U]
    simp only [map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,map_neg,ar,br,cr,ht,
      zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, add_zero]
    decide

theorem sharp_deficit {s : ℕ} (hs : 0 < s) :
    let t := (5 : R)^s
    ∃ g : ResearchClaims.Grid R, (∀ i j, g i j ^ 3 = values (t^3) i j) ∧
      (gapProduct (values (t^3))).valuation - (minor g).valuation = 10*s := by
  obtain ⟨g,hg,_,_,d,_,k⟩ := sharp_example hs
  refine ⟨g,hg,?_⟩
  rw [d,k]
  omega

#print axioms sharp_example
#print axioms sharp_deficit

end OMA.SemiMagicCubes.WholeSquareInertDoubleLineSharp
