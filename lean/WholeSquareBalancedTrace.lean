import WholeSquareBalancedRay
import CubeProgressions

/-! Quadratic traces in the exact equal-cycle fibre of primitive identity one. -/
namespace OMA.SemiMagicCubes.WholeSquareBalancedTrace
open WholeSquareHesseCusp (Scores)

def coord (p : ℤ) := 2*p^3-1

theorem cayley {u p q r : ℤ} (st : Scores 1 u u p q r) :
    (coord r-coord p*coord q)^2=(coord p^2-1)*(coord q^2-1) := by
  have prod : u^2=p*q*r := by linear_combination st.prod
  have eq : p^3+q^3+r^3-1=2*u^3 := by linear_combination -st.cubes
  have e : (p^3+q^3+r^3-1)^2=4*(p*q*r)^3 := by rw [eq,←prod]; ring
  dsimp only [coord]
  linear_combination 4*e

theorem trace_factors (t : ℤ) :
    (t^3-3*t)+2=(t+2)*(t-1)^2 ∧ ((t^2-2)^2-2)+2=(t^2-2)^2 := by
  constructor <;> ring

/-- The projective denominator of a triple trace leaves only divisors of 12. -/
theorem triple_thue {l d a b : ℤ} (lp : 2<l) (bp : 0<b) (cop : IsCoprime a b)
    (ratio : d*b=a*(l-1)) (eq : 4*d^3=(l+2)*(l-1)^2) :
    0<4*a^3-b^3 ∧ 4*a^3-b^3 ∣ 12 := by
  have e := congrArg (fun x : ℤ => x^3) ratio
  have h : (4*a^3-b^3)*(l-1)=3*b^3 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (show l-1≠0 by omega))
    linear_combination b^3*eq-4*e
  have pos := pos_of_mul_pos_left (h ▸ (show 0<3*b^3 by positivity)) (by omega : 0≤l-1)
  have dvd : 4*a^3-b^3 ∣ 3*b^3 := ⟨_,h.symm⟩
  have cop' : IsCoprime (a^3) (b^3) := cop.pow_left.pow_right
  obtain ⟨x,y,z⟩ := cop'
  refine ⟨pos,?_⟩
  obtain ⟨c,hc⟩ := dvd
  exact ⟨3*x+c*(x+4*y),by linear_combination -12*z+(x+4*y)*hc⟩

/-- Fourfold traces land on the single Mordell curve Y² = X³ + 8
once the positive cube with square value is written d=x². -/
theorem fourth_mordell {l x : ℤ} (lp : 2<l) (xp : 0<x)
    (eq : 4*(x^2)^3=(l^2-2)^2) : (2*l)^2=(2*x)^3+8 := by
  have h : (2*x^3)^2=(l^2-2)^2 := by linear_combination eq
  have ll : 0≤l^2-2 := by nlinarith
  have pp : 0≤2*x^3 := by positivity
  have e := (sq_eq_sq₀ pp ll).mp h
  linear_combination -4*e

/-- On the exact diagonal, no Vieta reflection in an odd cubed
coordinate can preserve the rational-cube condition. -/
theorem no_vieta_cube {u r A : ℚ} (up : 0<u) (ru : r≠u) (ap : A≠0)
    (e : A+r^3=2*u^3) : ¬ ∃ z : ℚ, (r*z)^3=A^2 := by
  rintro ⟨z,h⟩
  have nz : r*z≠0 := by intro n; rw [n] at h; norm_num at h; exact ap (by simpa using h.symm)
  have th : (A/(r*z))^3=A := by
    rw [div_pow,h]; field_simp [ap]
  have prog := CubeProgressions.rational_cube_progression.mp
    (show (A/(r*z))^3+r^3=2*u^3 by rw [th]; exact e)
  rcases prog with ⟨_,x⟩|⟨x,_⟩
  · exact ru x.symm
  · exact up.ne' x

theorem diagonal_square {k u p q r : ℤ} (st : Scores k u u p q r) :
    k^3*(p^3+q^3+r^3-k^3)^2=4*(p*q*r)^3 := by
  rw [←st.prod,show p^3+q^3+r^3-k^3=2*u^3 by linear_combination -st.cubes]
  ring

/-- All three swap scores yield the same square class of d(d³-k³). -/
theorem square_class_product {k u p q r : ℤ} (st : Scores k u u p q r) :
    (k^3*(p^3+q^3+r^3-k^3)-2*p^3*q^3)^2=4*p^3*q^3*(p^3-k^3)*(q^3-k^3) := by
  linear_combination k^3*(diagonal_square st)

theorem no_double_tie {k u p r : ℤ} (st : Scores k u u p p r) : False := by
  have kp := st.kp
  have pk := st.kp'
  have qu := st.qu
  have vr := st.vr
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have f : (r^3-k^3)*((r*k)^3-(2*p^3-k^3)^2)=0 := by linear_combination diagonal_square st
  have e := (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr (mono (pk.trans (qu.trans vr))).ne')
  have pa : 0<2*p^3-k^3 := by linarith only [mono pk,pow_pos (kp.trans pk) 3]
  apply no_vieta_cube (u:=(u:ℚ)) (r:=(r:ℚ)) (A:=((2*p^3-k^3:ℤ):ℚ))
    (by exact_mod_cast ((kp.trans pk).trans qu)) (by exact_mod_cast vr.ne') (by exact_mod_cast pa.ne')
    (by exact_mod_cast (show 2*p^3-k^3+r^3=2*u^3 by linear_combination -st.cubes))
  exact ⟨k,by exact_mod_cast (sub_eq_zero.mp e)⟩

#print axioms diagonal_square
#print axioms square_class_product
#print axioms no_double_tie

#print axioms no_vieta_cube
#print axioms cayley
#print axioms trace_factors
#print axioms triple_thue
#print axioms fourth_mordell
end OMA.SemiMagicCubes.WholeSquareBalancedTrace
