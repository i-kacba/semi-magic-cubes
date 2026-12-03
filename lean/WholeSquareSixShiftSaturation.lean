import WholeSquareSixShiftArithmetic

/-! Reduced abscissae of small height and saturation of the named Mordell generator. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftSaturation

open WholeSquareSixShiftArithmetic
open WholeSquareSixShiftBands
open ExclusiveDiagonalHeight (H)

theorem den_powers {x y : ℚ} (e : y^2=x^3+9) :
    ∃ D : ℕ, y.den=D^3 ∧ x.den=D^2 := by
  apply Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow (by decide : Nat.Coprime 2 3)
  simpa [Rat.den_pow] using congrArg Rat.den e

theorem integral_model {x y : ℚ} (e : y^2=x^3+9) {D : ℕ}
    (vd : y.den=D^3) (ad : x.den=D^2) : y.num^2=x.num^3+9*(D:ℤ)^6 := by
  have a := x.mul_den_eq_num
  have v := y.mul_den_eq_num
  rw [ad] at a; rw [vd] at v; push_cast at a v
  exact_mod_cast (show (y.num:ℚ)^2=(x.num:ℚ)^3+9*(D:ℚ)^6 by
    rw [←a,←v]; linear_combination (D:ℚ)^6*e)

theorem small_X {x y : ℚ} (e : y^2=x^3+9) (m : H x≤6) :
    x= -2 ∨ x=0 ∨ x=3 ∨ x=6 := by
  obtain ⟨D,vd,ad⟩ := den_powers e
  have den := (le_max_right x.num.natAbs x.den).trans m
  have num := (le_max_left x.num.natAbs x.den).trans m
  have bound : -6≤x.num ∧ x.num≤6 := by omega
  have pos := x.den_pos
  rw [ad] at pos den
  have dsmall : D=1 ∨ D=2 := by
    by_contra! h
    have d : 3≤D := by
      have dn : D≠0 := by rintro rfl; simp at pos
      omega
    nlinarith [Nat.pow_le_pow_left d 2]
  have z := integral_model e vd ad
  have lim : y.num^2≤792 := by
    have ac := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone bound.2
    rcases dsmall with h|h <;> rw [h] at z <;> norm_num at z ac <;> linarith
  have small : |y.num|≤29 := by
    rw [abs_le]
    constructor <;> by_contra! g
    · nlinarith [mul_self_le_mul_self (by decide : (0:ℤ)≤30) (by omega : 30≤ -y.num)]
    · nlinarith [mul_self_le_mul_self (by decide : (0:ℤ)≤30) (by omega : 30≤y.num)]
  have odd : D=2 → x.num%2=1 := by
    intro hd
    obtain ⟨u,v,bez⟩ := Rat.isCoprime_num_den x
    rw [ad,hd] at bez
    by_contra! no
    have div : 2∣x.num := by omega
    obtain ⟨k,hk⟩ := div
    rw [hk] at bez
    norm_num at bez
    have : 2*(u*k+v*2)=1 := by linear_combination bez
    omega
  obtain ⟨d1,menu⟩ := small_saturation x.num |y.num| D bound dsmall
    ⟨abs_nonneg _,small⟩ (by simpa using z) odd
  have xx : x=(x.num:ℚ) := by simpa [ad,d1] using x.num_div_den.symm
  rw [xx]; exact_mod_cast menu

theorem same_X {x y v : ℚ} (e : y^2=x^3+9) (f : v^2=x^3+9) :
    point x y e=point x v f ∨ point x y e= -point x v f := by
  have z : (y-v)*(y+v)=0 := by linear_combination e-f
  rcases mul_eq_zero.mp z with g|g
  · have eq : y=v := by linarith
    subst y; exact Or.inl rfl
  · rw [neg_chart]
    have eq : y= -v := by linarith
    subst y; exact Or.inr rfl

theorem value_zero (h : HeightLaw) : h.value 0=0 := by simpa using h.scale 0 B

theorem value_neg (h : HeightLaw) (P : E.Point) : h.value (-P)=h.value P := by
  simpa using h.scale (-1) P

theorem value_translate (h : HeightLaw) (P : E.Point) (j : ℤ) :
    h.value (P+j • T)=h.value P := by
  have eq : (3:ℤ) • (P+j • T)=(3:ℤ) • P := by
    rw [zsmul_add,←mul_zsmul,mul_comm (3:ℤ) j,mul_zsmul,three_T,zsmul_zero,add_zero]
  have rr := congrArg h.value eq
  rw [h.scale,h.scale] at rr
  norm_num at rr
  linarith

theorem small_values (h : HeightLaw) {P : E.Point} (m : H (X P)≤6) :
    h.value P=0 ∨ h.value P=h.value B := by
  by_cases zero : P=0
  · exact Or.inl (zero ▸ value_zero h)
  obtain ⟨x,y,e,rfl⟩ := affine_of_nonzero zero
  have vt : h.value T=0 := by simpa [value_zero h] using value_translate h 0 1
  have plus : h.value (B+T)=h.value B := by simpa using value_translate h B 1
  have minus : h.value (B-T)=h.value B := by simpa [sub_eq_add_neg] using value_translate h B (-1)
  have both {x y v : ℚ} (e : y^2=x^3+9) (f : v^2=x^3+9) :
      h.value (point x y e)=h.value (point x v f) := by
    rcases same_X e f with eq|eq
    · rw [eq]
    · rw [eq,value_neg]
  rcases small_X e m with rfl|rfl|rfl|rfl
  · exact Or.inr ((both e (v:= -1) (by norm_num)).trans (B_add_T ▸ plus))
  · exact Or.inl ((both e (v:=3) (by norm_num)).trans vt)
  · exact Or.inr (both e (v:=6) (by norm_num))
  · exact Or.inr ((both e (v:= -15) (by norm_num)).trans (B_sub_T ▸ minus))

theorem small_height (h : HeightLaw) {P : E.Point} (small : h.value P<1/6) : H (X P)≤6 := by
  have acc := (abs_le.mp (h.precise P)).2
  unfold naive at acc
  by_contra! large
  have pow := Nat.pow_le_pow_left (show 7≤H (X P) by omega) 3
  have cmp := Real.logb_le_logb_of_le (b:=(2:ℝ)) (by norm_num) (by positivity : (0:ℝ)<2^8)
    (show (2:ℝ)^8≤(H (X P):ℝ)^3 by exact_mod_cast (show 2^8≤H (X P)^3 by omega))
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at cmp
  norm_num at cmp
  linarith

/-- A rank-one presentation modulo the named flex, with arbitrary generator. -/
def RankOneModuloT : Prop := ∃ G : E.Point, ∀ P : E.Point, ∃ n j : ℤ, P=n • G+j • T

theorem saturated (h : HeightLaw) (rank : RankOneModuloT) (P : E.Point) :
    ∃ n j : ℤ, P=n • B+j • T := by
  obtain ⟨G,span⟩ := rank
  obtain ⟨m,j,base⟩ := span B
  obtain ⟨u,v,rep⟩ := span P
  have eq : h.value B=(m:ℝ)^2*h.value G := by
    calc h.value B = h.value (m • G+j • T) := congrArg h.value base
         _ = _ := (value_translate h _ _).trans (h.scale _ _)
  have hb := h.base
  have mp : m=1 ∨ m= -1 := by
    by_contra! bad
    by_cases zero : m=0
    · rw [zero] at eq; norm_num at eq; linarith
    have m2 : (4:ℝ)≤(m:ℝ)^2 := by
      have mi : (4:ℤ)≤ m^2 := by
        rcases le_or_gt m 0 with neg|pos
        · nlinarith [mul_self_le_mul_self (by decide : (0:ℤ)≤2) (by omega : 2≤ -m)]
        · nlinarith [mul_self_le_mul_self (by decide : (0:ℤ)≤2) (by omega : 2≤ m)]
      exact_mod_cast mi
    have gp : 0<h.value G := pos_of_mul_pos_right (show 0<(m:ℝ)^2*h.value G by linarith) (sq_nonneg _)
    have sm : h.value G<1/6 := by nlinarith [mul_le_mul_of_nonneg_right m2 gp.le]
    rcases small_values h (small_height h sm) with gz|gb
    · rw [gz,mul_zero] at eq; linarith [hb.1]
    · linarith [hb.1]
  rcases mp with rfl|rfl
  · refine ⟨u,v-u*j,?_⟩
    rw [base,rep,one_zsmul,zsmul_add,←mul_zsmul,sub_zsmul]; abel
  · refine ⟨-u,v+u*j,?_⟩
    rw [base,rep,neg_one_zsmul,zsmul_add,zsmul_neg,neg_zsmul,neg_neg,←mul_zsmul,add_zsmul]
    rw [neg_mul]; simp; abel

#print axioms den_powers
#print axioms integral_model
#print axioms small_X
#print axioms same_X
#print axioms value_zero
#print axioms value_neg
#print axioms value_translate
#print axioms small_values
#print axioms small_height
#print axioms saturated

end OMA.SemiMagicCubes.WholeSquareSixShiftSaturation
