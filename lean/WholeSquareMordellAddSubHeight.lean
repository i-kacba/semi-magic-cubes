import ExclusiveDiagonalReduction
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField

/-! The symmetric add/subtract map on actual rational Mordell points,
including the diagonal and the point at infinity. -/
namespace OMA.SemiMagicCubes.WholeSquareMordellAddSubHeight

open WeierstrassCurve MvPolynomial Height
open ExclusiveDiagonalMW (curve curve_a₁ curve_a₂ curve_a₃ curve_a₄ curve_a₆)
open ExclusiveDiagonalReduction (addX_c eqn_c negY_c)
open Affine.Point (sym2x)

abbrev C (b : ℚ) := (curve b).toAffine
abbrev Point (b : ℚ) := (C b).Point

noncomputable def image (b : ℚ) (s : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun i => (addSubMap (curve b) i).eval s

theorem image_eq (b s t u : ℚ) :
    image b ![s,t,u] = ![s^2-4*b*t*u,2*s*t+4*b*u^2,t^2-4*s*u] := by
  ext i
  fin_cases i <;> simp [image,addSubMap,b₂,b₄,b₆,b₈] <;> ring

private theorem affine_add_xRep {b x y u v : ℚ} {p : (C b).Nonsingular x y}
    {q : (C b).Nonsingular u v} (h : x ≠ u) :
    ((Affine.Point.some x y p)+(Affine.Point.some u v q)).xRep = ![((y-v)/(x-u))^2-x-u,1] := by
  rw [Affine.Point.add_of_X_ne h,Affine.Point.xRep_some,Affine.slope_of_X_ne h,addX_c]

/-- The nonvertical chord identity matches the two signs in the actual group. -/
theorem affine_image {b x y u v : ℚ} (p : (C b).Nonsingular x y)
    (q : (C b).Nonsingular u v) (h : x ≠ u) :
    image b ((Affine.Point.some x y p).sym2x (Affine.Point.some u v q)) =
      (x-u)^2 • ((Affine.Point.some x y p)+(Affine.Point.some u v q)).sym2x
        ((Affine.Point.some x y p)-(Affine.Point.some u v q)) := by
  have pr : y^2=x^3+b := eqn_c p.1
  have qr : v^2=u^3+b := eqn_c q.1
  have hn := sub_ne_zero.mpr h
  let j := ((y-v)/(x-u))^2-x-u
  let k := ((y+v)/(x-u))^2-x-u
  have J : ((Affine.Point.some x y p)+(Affine.Point.some u v q)).xRep = ![j,1] :=
    affine_add_xRep h
  have K : ((Affine.Point.some x y p)-(Affine.Point.some u v q)).xRep = ![k,1] := by
    rw [sub_eq_add_neg,Affine.Point.neg_some,affine_add_xRep h,negY_c,sub_neg_eq_add]
  let A := x*u*(x+u)+2*b
  have e₁ : (x-u)^2*j=A-2*y*v := by
    dsimp [j,A]; rw [div_pow]; field_simp [hn]; linear_combination pr+qr
  have e₂ : (x-u)^2*k=A+2*y*v := by
    dsimp [k,A]; rw [div_pow]; field_simp [hn]; linear_combination pr+qr
  have product : (x-u)^2*(j*k)=(x*u)^2-4*b*(x+u) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    calc
      _ = ((x-u)^2*j)*((x-u)^2*k) := by ring
      _ = A^2-4*y^2*v^2 := by rw [e₁,e₂]; ring
      _ = _ := by rw [pr,qr]; dsimp [A]; ring
  have sum : (x-u)^2*(j+k)=2*(x*u)*(x+u)+4*b := by
    rw [mul_add,e₁,e₂]; dsimp [A]; ring
  rw [Affine.Point.sym2x_some_some,image_eq]
  simp only [Affine.Point.sym2x,J,K]
  ext i
  fin_cases i <;> simp [Pi.smul_apply,product,sum] <;> ring

private theorem image_zero_right {b : ℚ} (P : Point b) :
    image b (P.sym2x 0) = P.sym2x P := by
  cases P with
  | zero =>
    change image b ((0:Point b).sym2x 0) = (0:Point b).sym2x 0
    simp [image_eq]
  | some x y h =>
    simp [image_eq]
    constructor <;> ring

private theorem image_self {b : ℚ} (bn : b≠0) (P : Point b) :
    ∃ c : ℚ, c ≠ 0 ∧ image b (P.sym2x P) = c • (P+P).sym2x 0 := by
  cases P with
  | zero =>
    refine ⟨1,one_ne_zero,?_⟩
    change image b ((0:Point b).sym2x 0) = (1:ℚ) • ((0:Point b)+0).sym2x 0
    simp [image_eq]
  | some x y h =>
    let P : Point b := .some x y h
    change ∃ c : ℚ, c≠0 ∧ image b (P.sym2x P) = c • (P+P).sym2x 0
    have e : y^2=x^3+b := eqn_c h.1
    have f : image b (P.sym2x P) = ![x^4-8*b*x,4*y^2,0] := by
      dsimp only [P]
      rw [Affine.Point.sym2x_some_some,image_eq]
      ext i
      fin_cases i <;> simp
      · ring
      · linear_combination -4*e
      · ring
    by_cases yy : y=0
    · have h2 : P+P=0 := by
        apply Affine.Point.add_self_of_Y_eq
        rw [negY_c,yy,neg_zero]
      have xn : x≠0 := by intro x0; rw [yy,x0] at e; exact bn (by norm_num at e; exact e.symm)
      have mag : x^4-8*b*x = 9*x^4 := by
        rw [yy] at e
        linear_combination 8*x*e
      refine ⟨9*x^4, mul_ne_zero (by norm_num) (pow_ne_zero _ xn),?_⟩
      rw [h2,Affine.Point.sym2x_zero_zero,f,mag,yy]
      ext i
      fin_cases i <;> simp [Pi.smul_apply]
    · have ny : y ≠ (C b).negY x y := by rw [negY_c]; intro h'; exact yy (by linarith)
      let L := 3*x^2/(2*y)
      have X : (P+P).sym2x 0 = ![L^2-x-x,1,0] := by
        dsimp only [P,L]
        rw [Affine.Point.add_self_of_Y_ne ny,Affine.Point.sym2x_some_zero,
          Affine.slope_of_Y_ne rfl ny,addX_c,negY_c]
        simp [show y - -y = 2*y by ring]
      have squared : 4*y^2*L^2 = 9*x^4 := by
        dsimp [L]; field_simp [yy]; ring
      have step : (4*y^2)*(L^2-x-x)=x^4-8*b*x := by
        calc
          _ = 4*y^2*L^2-8*x*y^2 := by ring
          _ = _ := by rw [squared]; linear_combination -8*x*e
      refine ⟨4*y^2,mul_ne_zero (by norm_num) (pow_ne_zero _ yy),?_⟩
      rw [X,f]
      ext i
      fin_cases i <;> simp [Pi.smul_apply,step]

/-- The evaluated projective map is a nonzero scalar times the symmetric
abscissa vector of the two actual group combinations in all cases. -/
theorem actual_image {b : ℚ} (bn : b≠0) (P Q : Point b) :
    ∃ c : ℚ, c≠0 ∧ image b (P.sym2x Q) = c • (P+Q).sym2x (P-Q) := by
  by_cases p0 : P=0
  · subst P
    refine ⟨1,one_ne_zero,?_⟩
    rw [zero_add,zero_sub,Affine.Point.sym2x_neg_right,Affine.Point.sym2x_comm 0 Q,one_smul]
    exact image_zero_right Q
  by_cases q0 : Q=0
  · subst Q
    exact ⟨1,one_ne_zero,by simpa using image_zero_right P⟩
  by_cases eq : P.xRep=Q.xRep
  · rcases Affine.Point.xRep_eq_xRep_iff.mp eq with same|opposite
    · subst Q
      simpa only [sub_self] using image_self bn P
    · have q : Q = -P := by rw [opposite,neg_neg]
      rw [q,Affine.Point.sym2x_neg_right,add_neg_cancel,sub_neg_eq_add,Affine.Point.sym2x_comm 0 (P+P)]
      exact image_self bn P
  cases P with
  | zero => exact (p0 rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (q0 rfl).elim
    | some u v k =>
      have ne : x≠u := by
        intro e
        apply eq
        simp [e]
      exact ⟨(x-u)^2,pow_ne_zero _ (sub_ne_zero.mpr ne),affine_image h k ne⟩

noncomputable def hX {b : ℚ} (P : Point b) : ℝ := logHeight P.xRep

theorem hX_parallelogram_bound {b : ℚ} (bn : b≠0) :
    ∃ C, ∀ P Q : Point b, |hX (P+Q)+hX (P-Q)-2*(hX P+hX Q)| ≤ C := by
  have delta : (curve b).Δ ≠ 0 := by
    simpa [Δ,b₂,b₄,b₆,b₈] using (mul_ne_zero (by norm_num : (-432:ℚ) ≠ 0) (pow_ne_zero 2 bn))
  letI : (curve b).IsElliptic := ⟨isUnit_iff_ne_zero.mpr delta⟩
  obtain ⟨K,hK⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le (curve b)
  obtain ⟨B,hB⟩ := abs_logHeight_sym2_sub_le ℚ
  have eta (P : Point b) : ![P.xRep 0,P.xRep 1] = P.xRep := by
    ext i; fin_cases i <;> simp
  have sym (P Q : Point b) : |logHeight (P.sym2x Q)-(hX P+hX Q)| ≤ B := by
    have pn : ![P.xRep 0,P.xRep 1] ≠ 0 := by rw [eta]; exact P.xRep_ne_zero
    have qn : ![Q.xRep 0,Q.xRep 1] ≠ 0 := by rw [eta]; exact Q.xRep_ne_zero
    have x := hB pn qn
    simpa only [Affine.Point.sym2x,hX,eta] using x
  refine ⟨K+3*B,fun P Q => ?_⟩
  obtain ⟨c,cn,link⟩ := actual_image bn P Q
  have linkH : logHeight (image b (P.sym2x Q)) = logHeight ((P+Q).sym2x (P-Q)) := by
    rw [link,logHeight_smul_eq_logHeight _ cn]
  have t := hK (P.sym2x Q)
  change |logHeight (image b (P.sym2x Q))-2*logHeight (P.sym2x Q)| ≤ K at t
  rw [linkH] at t
  have a := abs_le.mp (sym (P+Q) (P-Q))
  have p := abs_le.mp (sym P Q)
  obtain ⟨l,u⟩ := abs_le.mp t
  exact abs_le.mpr ⟨by linarith only [a.2,p.1,l],by linarith only [a.1,p.2,u]⟩

#print axioms image_eq
#print axioms affine_image
#print axioms actual_image
#print axioms hX_parallelogram_bound

end OMA.SemiMagicCubes.WholeSquareMordellAddSubHeight
