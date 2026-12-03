import WholeSquareScalarGeometry
import WholeSquareScalarSecant
import EdgeProductGluing

/-! Reconstruction of the rational centered-gap surface, the cubic
orbit cycle, and consequences of the horizontal discriminant pencil. -/
namespace OMA.SemiMagicCubes.WholeSquareScalarOrbit
open WholeSquareScalarGeometry (gapCubic)
open WholeSquareDiscriminantPair (discriminant)

theorem chord_parameter {R s t k : ℚ} (kn : k≠0) :
    gapCubic (k*s) t=R*gapCubic k 1 ↔ k*(s^2*t-R)=R-s*t^2 := by
  dsimp [gapCubic]
  constructor
  · intro h
    apply mul_left_cancel₀ kn
    linear_combination h
  · intro h
    linear_combination k*h

theorem cube_split {K : Type*} [Field K] {R a b c d z : K} (zn : z≠0)
    (cube : z^3=gapCubic a b) (level : gapCubic c d=R*gapCubic a b) :
    gapCubic (a/z) (b/z)=1 ∧ gapCubic (c/z) (d/z)=R := by
  unfold gapCubic at *
  constructor
  · field_simp [zn]; linear_combination -cube
  · field_simp [zn]; linear_combination level-R*cube

theorem orbit_polynomial {K : Type*} [Field K] {ω : K} (primitive : ω^2+ω+1=0) (x T : K) :
    (T-x)*(T-ω*x)*(T-ω^2*x)=T^3-x^3 := by
  linear_combination (-T^2*x+T*x^2*ω-x^3*(ω-1))*primitive

theorem orbit_trace {K : Type*} [Field K] {ω : K} (primitive : ω^2+ω+1=0) (x : K) :
    x+ω*x+ω^2*x=0 := by linear_combination x*primitive

/-- After normalization by the common product the ratio fixes a
single relation on two copies of the same discriminant curve. -/
theorem critical_signs {s : ℝ} (p : 3<s) :
    0<(s-3)^3*(s+1) ∧ -4*s^3-27<0 := by
  have sp : 0<s := by linarith
  constructor
  · positivity
  · have := pow_pos sp 3; linarith

theorem oval_test (s : ℚ) : discriminant s 1 (-s)=(s-3)^3*(s+1) := by
  unfold discriminant; ring

theorem equal_conic {s u v y : ℚ} (ne : u≠v)
    (p : discriminant s 1 u=y^2) (q : discriminant s 1 v=y^2) :
    (6*(u+v)+s^2)^2+12*(u-v)^2=s*(s+6)*(s^2-6*s+36) := by
  unfold discriminant at p q
  have f : (u-v)*(4*(u^2+u*v+v^2)+s^2*(u+v)-18*s)=0 := by
    linear_combination p-q
  have g := (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr ne)
  linear_combination 12*g

/-- Norm composition over the Eisenstein field removes the final
quadratic factor from the equal-level conic. -/
theorem norm_reduction {s X Y : ℚ} (conic : X^2+3*Y^2=s*(s+6)*(s^2-6*s+36)) :
    ∃ a b : ℚ,s*(s+6)=a^2+3*b^2 := by
  let d := s^2-6*s+36
  have dp : 0<d := by dsimp [d]; nlinarith only [sq_nonneg (s-3)]
  refine ⟨(X*(s-3)+9*Y)/d,(Y*(s-3)-3*X)/d,?_⟩
  field_simp [dp.ne']
  dsimp [d]
  linear_combination -(s^2-6*s+36)*conic

theorem inert_norm_sector {p : ℕ} [Fact p.Prime] (inert : p%3=2)
    {s X Y : ℚ} (conic : X^2+3*Y^2=s*(s+6)*(s^2-6*s+36)) :
    Even (padicValRat p (s*(s+6))) := by
  obtain ⟨a,b,h⟩ := norm_reduction conic
  rw [h]
  rcases lt_trichotomy b 0 with l|z|r
  · have t := EdgeGluing.inert_pair inert (a+b) (-2*b) (by linarith)
    convert t using 2; ring
  · rw [z]
    simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero,padicValRat.pow]
    exact ⟨padicValRat p a,by ring⟩
  · have t := EdgeGluing.inert_pair inert (a-b) (2*b) (by linarith)
    convert t using 2; ring

theorem excluded_six {u v y : ℚ} (ne : u≠v)
    (p : discriminant 6 1 u=y^2) (q : discriminant 6 1 v=y^2) : False := by
  have h := equal_conic ne p q
  have b : (6*(u+v)+6^2)^2+3*(2*(u-v))^2=
      (6:ℚ)*(6+6)*(6^2-6*6+36) := by linear_combination h
  obtain ⟨k,eq⟩ := inert_norm_sector (p:=2) (by decide) b
  rw [show (6:ℚ)*(6+6)=2*6^2 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num),padicValRat.pow,
    show padicValRat 2 (2:ℚ)=1 from padicValRat.self (by decide)] at eq
  omega

theorem norm_examples :
    ((1:ℚ)^3+2^3+3^3)/(1*2*3)=6 ∧
    ((1:ℚ)^3+2^3+4^3)/(1*2*4)=73/8 ∧
    (73/8:ℚ)*(73/8+6)=(5*11/8)^2+3*(4*11/8)^2 := by norm_num

#print axioms inert_norm_sector
#print axioms excluded_six
#print axioms norm_examples
#print axioms chord_parameter
#print axioms cube_split
#print axioms orbit_polynomial
#print axioms orbit_trace
#print axioms critical_signs
#print axioms oval_test
#print axioms equal_conic
#print axioms norm_reduction
end OMA.SemiMagicCubes.WholeSquareScalarOrbit
