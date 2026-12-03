import Mathlib
import Mathlib.NumberTheory.MahlerMeasure
import CubeProgressions
import WholeSquareTwistMenuDescentHesse

/-! The 2-division parameter of a real Hesse cubic has strictly smaller
multiplicative height. The genuine integer-polynomial Mahler measure is used. -/
namespace OMA.SemiMagicCubes.WholeSquareTwistMenuDescentHeight
open Polynomial
noncomputable section

def cubic (v u : ℤ) : ℤ[X] := C v*X^3-C u*X+C (2*v)

theorem real_roots {l : ℝ} (h : 3<l) :
    ∃ a b c : ℝ, a< -2 ∧ 0<b ∧ b<1 ∧ 1<c ∧
      a+b+c=0 ∧ a*b+a*c+b*c= -l ∧ a*b*c= -2 ∧ (-a)*c=l-b^2 := by
  let f (x : ℝ) := x^3-l*x+2
  have cont : Continuous f := by dsimp [f]; fun_prop
  have hp : 0<l*(l-2)*(l+1) := by exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have lo : f (-l)<0 := by dsimp [f]; nlinarith [hp]
  have hi : 0<f l := by dsimp [f]; nlinarith [hp, sq_nonneg l]
  have a2 : 0<f (-2) := by dsimp [f]; linarith
  have z0 : 0<f 0 := by norm_num [f]
  have z1 : f 1<0 := by dsimp [f]; linarith
  obtain ⟨a,hal,ha⟩ := intermediate_value_Ioo (show -l≤ -2 by linarith) cont.continuousOn ⟨lo,a2⟩
  obtain ⟨b,hb,hb0⟩ := intermediate_value_Ioo' (show (0:ℝ)≤1 by norm_num) cont.continuousOn ⟨z1,z0⟩
  obtain ⟨c,hc,hc0⟩ := intermediate_value_Ioo (show 1≤l by linarith) cont.continuousOn ⟨z1,hi⟩
  dsimp [f] at ha hb0 hc0
  have diff (x : ℝ) (hx : x^3-l*x+2=0) (hn : x≠b) : x^2+x*b+b^2=l := by
    apply eq_of_sub_eq_zero
    apply (mul_eq_zero.mp (show (x-b)*(x^2+x*b+b^2-l)=0 by linear_combination hx-hb0)).resolve_left
    exact sub_ne_zero.mpr hn
  have ax := diff a ha (by linarith [hal.2,hb.1])
  have cx := diff c hc0 (by linarith [hc.1,hb.2])
  have sm : a+b+c=0 := (mul_eq_zero.mp (show (a-c)*(a+b+c)=0 by linear_combination ax-cx)).resolve_left
    (sub_ne_zero.mpr (by linarith [hal.2,hc.1]))
  have ac : (-a)*c=l-b^2 := by linear_combination ax-a*sm
  exact ⟨a,b,c,hal.2,hb.1,hb.2,hc.1,sm,by linear_combination b*sm-ac,by linear_combination hb0-b*ac,ac⟩

theorem measure_formula (v u : ℤ) (hv : (0:ℝ)<v) (l : ℝ) (h : 3<l) (hu : (u:ℝ)=v*l) :
    ∃ b : ℝ, 0<b ∧ b<1 ∧
      ((cubic v u).map (Int.castRingHom ℂ)).mahlerMeasure=(u:ℝ)-v*b^2 := by
  obtain ⟨a,b,c,ha,hb,hb',hc,sm,pa,pr,ac⟩ := real_roots h
  have su : (a:ℂ)+b+c=0 := by exact_mod_cast sm
  have pe : (a:ℂ)*b+a*c+(b:ℂ)*c= -l := by exact_mod_cast pa
  have po : (a:ℂ)*b*c= -2 := by exact_mod_cast pr
  have vu : (u:ℂ)=(v:ℂ)*l := by exact_mod_cast hu
  have fac : (cubic v u).map (Int.castRingHom ℂ)=
      C (v:ℂ)*(X-C (a:ℂ))*(X-C (b:ℂ))*(X-C (c:ℂ)) := by
    apply Polynomial.funext; intro z
    simp [cubic]
    linear_combination (v:ℂ)*z^2*su-(v:ℂ)*z*pe+(v:ℂ)*po-z*vu
  refine ⟨b,hb,hb',?_⟩
  rw [fac]
  simp only [mahlerMeasure_mul,mahlerMeasure_X_sub_C,mahlerMeasure_const,Complex.norm_real,Real.norm_eq_abs]
  rw [Complex.norm_intCast,abs_of_neg (show a<0 by linarith), abs_of_pos hb, abs_of_pos (show 0<c by linarith),
    max_eq_right (show 1≤ -a by linarith),max_eq_left hb'.le,max_eq_right hc.le]
  rw [abs_of_pos hv]
  linear_combination (v:ℝ)*ac-hu

/-- Each primitive irreducible factor gives the d-th power of the absolute
multiplicative height of any of its roots by the Mahler formula. -/
theorem factor_measure_lt (v u : ℤ) (hv : (0:ℝ)<v) (l : ℝ) (h : 3<l) (hu : (u:ℝ)=v*l)
    (f q : ℤ[X]) (fac : cubic v u=f*q) (qn : q≠0) :
    (f.map (Int.castRingHom ℂ)).mahlerMeasure<(u:ℝ) := by
  obtain ⟨b,hb,_,e⟩ := measure_formula v u hv l h hu
  have strict : ((cubic v u).map (Int.castRingHom ℂ)).mahlerMeasure<(u:ℝ) := by
    rw [e]; linarith [mul_pos hv (sq_pos_of_pos hb)]
  rw [fac,Polynomial.map_mul,mahlerMeasure_mul] at strict
  have one := one_le_mahlerMeasure_of_ne_zero qn
  exact (le_mul_of_one_le_right (mahlerMeasure_nonneg _) one).trans_lt strict

/-- Two different rational 2-division roots cannot occupy the same ordinary
cube class. This rules out two different synchronized repeated-coordinate
triples on the rational Hesse cubic. -/
theorem rational_root_classes {l k w t : ℚ} (ek : k^3-l*k+2=0)
    (ew : w^3-l*w+2=0) (e : k=w*t^3) : k=w := by
  by_contra ne
  have wn : w≠0 := by rintro rfl; norm_num at ew
  have kn : k≠0 := by rintro rfl; norm_num at ek
  have tn : t≠0 := by intro z; exact kn (by simp [e,z])
  have a : k*w*(k+w)=2 := sub_eq_zero.mp
    ((mul_eq_zero.mp (show (k-w)*(k*w*(k+w)-2)=0 by linear_combination w*ek-k*ew)).resolve_left (sub_ne_zero.mpr ne))
  rw [e] at a
  have ap : t^3+1^3=2*(1/(t*w))^3 := by field_simp [tn,wn]; linear_combination a
  rcases CubeProgressions.rational_cube_progression.mp ap with ⟨ta,oa⟩|⟨z,_⟩
  · have eq : t=1 := ta.trans oa
    exact ne (by simp [e,eq])
  · exact (one_div_ne_zero (mul_ne_zero tn wn)) z

/-- For the primitive minimal polynomial of any chosen root, the last input
is the standard formula for absolute multiplicative height. In lowest terms
with v positive, the rational parameter has height u because S/T exceeds 3. -/
theorem grid_parameter_height {g : ResearchClaims.Grid ℚ} (hg : g∈WholeSquareProjectiveUniform.normalized)
    {u v : ℤ} (hv : (0:ℚ)<v)
    (hu : (u:ℚ)=v*(WholeSquareTwistMenuDescentHesse.S g/WholeSquareTwistMenuDescentHesse.T g))
    (f q : ℤ[X]) (fac : cubic v u=f*q) (fn : f≠0) (qn : q≠0)
    (H : ℝ) (height_formula : H^f.natDegree=(f.map (Int.castRingHom ℂ)).mahlerMeasure) :
    f.natDegree≤3 ∧ H^f.natDegree<(u:ℝ) := by
  constructor
  · apply (Polynomial.natDegree_le_of_dvd ⟨q,fac⟩ (fac ▸ mul_ne_zero fn qn)).trans
    unfold cubic; compute_degree
  · rw [height_formula]
    exact factor_measure_lt v u (by exact_mod_cast hv)
      ((WholeSquareTwistMenuDescentHesse.S g/WholeSquareTwistMenuDescentHesse.T g:ℚ):ℝ)
      (by exact_mod_cast WholeSquareTwistMenuDescentHesse.smooth_parameter hg)
      (by exact_mod_cast hu) f q fac qn

#print axioms grid_parameter_height
#print axioms rational_root_classes
#print axioms real_roots
#print axioms measure_formula
#print axioms factor_measure_lt

end
end OMA.SemiMagicCubes.WholeSquareTwistMenuDescentHeight
