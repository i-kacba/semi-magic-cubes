import WholeSquareFourCubeEisenstein
import WholeSquareSixShiftArithmetic

/-! The conjugate flex on y² = x³ - 243 and an explicit forward isogeny preimage. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftDual
open RectangleQuotientRankDual RectangleQuotientRankFactorization

theorem unit_three {A V D : ℤ} (e : V^2+243*D^6=A^3) (cop : IsCoprime V D) : ¬(3:ℤ)∣V := by
  rintro ⟨v,hv⟩
  have divA : (3:ℤ)∣A := Int.prime_three.dvd_of_dvd_pow (n:=3)
    ⟨3*v^2+81*D^6,by rw [←e,hv]; ring⟩
  obtain ⟨a,ha⟩ := divA
  have one : v^2=3*a^3-27*D^6 := by rw [hv,ha] at e; nlinarith only [e]
  obtain ⟨s,hs⟩ := Int.prime_three.dvd_of_dvd_pow (n:=2)
    (show (3:ℤ)∣v^2 from ⟨a^3-9*D^6,by linarith⟩)
  have two : a^3=3*s^2+9*D^6 := by rw [hs] at one; nlinarith only [one]
  obtain ⟨b,hb⟩ := Int.prime_three.dvd_of_dvd_pow (n:=3)
    (show (3:ℤ)∣a^3 from ⟨s^2+3*D^6,by linarith⟩)
  have three : s^2=9*b^3-3*D^6 := by rw [hb] at two; nlinarith only [two]
  obtain ⟨r,hr⟩ := Int.prime_three.dvd_of_dvd_pow (n:=2)
    (show (3:ℤ)∣s^2 from ⟨3*b^3-D^6,by linarith⟩)
  have dd : (3:ℤ)∣D := Int.prime_three.dvd_of_dvd_pow (n:=6)
    ⟨b^3-r^2,by rw [hr] at three; nlinarith only [three]⟩
  exact Int.prime_three.not_isUnit (cop.isUnit_of_dvd' ⟨v,hv⟩ dd)

theorem odd_factor {A V D : ℤ} (e : V^2+243*D^6=A^3) (cop : IsCoprime V D) :
    ¬(2:ℤ)∣V+27*D^3 := by
  rintro ⟨q,hq⟩
  have test : ∀ a v d : ZMod 8, v^2+243*d^6=a^3 → 4*(v+27*d^3)=0 →
      4*v=0 ∧ 4*d=0 := by decide +kernel
  have n : ((4*(V+27*D^3):ℤ):ZMod 8)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr ⟨q,by rw [hq]; ring⟩
  push_cast at n
  obtain ⟨v,d⟩ := test A V D (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 8) e) n
  have even (t : ℤ) (h : 4*(t:ZMod 8)=0) : (2:ℤ)∣t := by
    obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*t) 8).mp (by push_cast; exact h)
    omega
  exact Int.prime_two.not_isUnit (cop.isUnit_of_dvd' (even _ v) (even _ d))

set_option backward.isDefEq.respectTransparency false in
theorem dual_cube {A V D : ℤ} (e : V^2+243*D^6=A^3) (cop : IsCoprime V D) :
    ∃ a b : ℤ, (V+9*D^3,18*D^3)=zcube (a,b) := by
  let L := V+27*D^3
  have c2 : IsCoprime L (2:ℤ) := (Int.prime_two.coprime_iff_not_dvd.mpr (odd_factor e cop)).symm
  have c3 : IsCoprime L (3:ℤ) := by
    apply (Int.prime_three.coprime_iff_not_dvd.mpr _).symm
    intro h
    exact unit_three e cop (by dsimp [L] at h; obtain ⟨k,hk⟩ := h; exact ⟨k-9*D^3,by linarith⟩)
  have cd : IsCoprime L D := by
    rw [show L=V+(27*D^2)*D by dsimp [L]; ring]
    exact cop.add_mul_right_left _
  have cc : IsCoprime L (2*3^3*D^3) := (c2.mul_right (c3.pow_right)).mul_right cd.pow_right
  have other : IsCoprime L (27*D^3-V) := by
    rw [show 27*D^3-V=2*3^3*D^3-L*1 by dsimp [L]; ring]
    exact IsCoprime.sub_mul_left_right_iff.mpr cc
  let K := CyclotomicField 3 ℚ
  have hζ := IsCyclotomicExtension.zeta_spec (n:=3) ℚ K
  exact WholeSquareFourCubeEisenstein.extracted_cube hζ (a:=L) (b:=27*D^3-V) other
    (by dsimp [L]; ring) (by ring)
    (fun h => unit_three e cop (by obtain ⟨k,hk⟩ := h; exact ⟨k-3*D^3,by linarith⟩))
    ⟨6*D^3,by ring⟩ (v:=A) (by dsimp [znorm]; linear_combination e)

theorem dual_preimage {x y : ℚ} (e : y^2=x^3-243) :
    ∃ u v : ℚ, u≠0 ∧ v^2=u^3+9 ∧ x=(u^3+36)/u^2 := by
  obtain ⟨D,yd,xd⟩ : ∃ D : ℕ, y.den=D^3 ∧ x.den=D^2 := by
    apply Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow (by decide : Nat.Coprime 2 3)
    simpa [Rat.den_pow] using congrArg Rat.den e
  have dn : (D:ℚ)≠0 := by
    have := y.den_pos
    rw [yd] at this
    exact_mod_cast (show D≠0 by rintro rfl; simp at this)
  have X := x.mul_den_eq_num
  have Y := y.mul_den_eq_num
  rw [xd] at X; rw [yd] at Y
  push_cast at X Y
  have integral : y.num^2+243*(D:ℤ)^6=x.num^3 := by
    exact_mod_cast (show (y.num:ℚ)^2+243*(D:ℚ)^6=(x.num:ℚ)^3 by
      rw [←X,←Y]; linear_combination (D:ℚ)^6*e)
  have co := Rat.isCoprime_num_den y
  rw [yd,Nat.cast_pow] at co
  have cop : IsCoprime y.num (D:ℤ) := co.of_mul_right_right (y:=((D:ℤ)^2))
  obtain ⟨a,b,ab⟩ := dual_cube integral cop
  have norms := congrArg znorm ab
  have n : x.num=a^2-a*b+b^2 := by
    apply (Odd.pow_inj (R:=ℤ) (by decide : Odd 3)).mp
    rw [←integral]
    dsimp [znorm,zcube,zmul] at norms
    linear_combination norms
  have imag := congrArg Prod.snd ab
  dsimp [zcube,zmul] at imag
  let s : ℚ := ((a:ℚ)-b/2)/D
  let t : ℚ := (b:ℚ)/(2*D)
  have norm : x=s^2+3*t^2 := by
    have nr : (x.num:ℚ)=(a:ℚ)^2-a*b+b^2 := by exact_mod_cast n
    dsimp [s,t]; field_simp [dn]; linear_combination 4*(X.trans nr)
  have coeff : t*(s^2-t^2)=3 := by
    have im : 18*(D:ℚ)^3=3*(a:ℚ)*b*(a-b) := by exact_mod_cast (show 18*(D:ℤ)^3=3*a*b*(a-b) by linear_combination imag)
    dsimp [s,t]; field_simp [dn]; linear_combination -4*im/3
  have tn : t≠0 := by rintro h; rw [h] at coeff; norm_num at coeff
  refine ⟨3/t,3*s/t,div_ne_zero (by norm_num) tn,?_,?_⟩
  · field_simp [tn]; linear_combination 9*coeff
  · rw [norm]; field_simp [tn]; linear_combination 9*coeff

#print axioms unit_three
#print axioms odd_factor
#print axioms dual_cube
#print axioms dual_preimage
end OMA.SemiMagicCubes.WholeSquareSixShiftDual

