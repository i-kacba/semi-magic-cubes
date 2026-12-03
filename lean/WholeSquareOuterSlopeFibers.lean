import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import WholeSquareSecantArea

/-! Algebraic certificates for the four outer step ratios. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeFibers

def blend {F : Type*} [Ring F] (s A B : F) : F := (1-s)*A+s*B

theorem on_segment {A M B : ℚ} (h : B≠A) :
    blend ((M-A)/(B-A)) A B=M := by
  unfold blend
  field_simp [sub_ne_zero.mpr h]
  ring

def viaRow {F : Type*} [Ring F] (s t u A B C D : F) : F :=
  blend s (blend t A C) (blend u B D)

def viaColumn {F : Type*} [Ring F] (t s u A B C D : F) : F :=
  blend t (blend s A B) (blend u C D)

theorem center_compatibility {F : Type*} [CommRing F] (s t u v w z A B C D : F) :
    viaRow s t u A B C D - viaColumn v w z A B C D =
    ((1-s)*(1-t)-(1-v)*(1-w))*A +
      (s*(1-u)-(1-v)*w)*B + ((1-s)*t-v*(1-z))*C + (s*u-v*z)*D := by
  unfold viaRow viaColumn blend
  ring

/-- Every strictly positive four-weight table supplies a rank-five set of slopes. -/
theorem weighted_center {F : Type*} [Field F] {a b c d : F}
    (hab : a+b≠0) (hcd : c+d≠0) (hac : a+c≠0) (hbd : b+d≠0) (hm : a+b+c+d≠0)
    (A B C D : F) :
    viaRow ((b+d)/(a+b+c+d)) (c/(a+c)) (d/(b+d)) A B C D =
        (a*A+b*B+c*C+d*D)/(a+b+c+d) ∧
    viaColumn ((c+d)/(a+b+c+d)) (b/(a+b)) (d/(c+d)) A B C D =
        (a*A+b*B+c*C+d*D)/(a+b+c+d) := by
  constructor <;> simp only [viaRow, viaColumn, blend] <;> field_simp <;> ring

theorem recover_rank_loss {s t u v w z : ℚ} (hs : 0<s) (hs' : s<1)
    (left : (1-s)*t=v*(1-z)) (right : s*u=v*z)
    (upper : s*(1-u)=(1-v)*w) :
    s=(1-v)*w+v*z ∧ t=v*(1-z)/(1-s) ∧ u=v*z/s := by
  exact ⟨by linarith only [right, upper],
    (eq_div_iff (sub_ne_zero.mpr hs'.ne')).mpr (by simpa [mul_comm] using left),
    (eq_div_iff hs.ne').mpr (by simpa [mul_comm] using right)⟩

/-- The two extreme ordinary step ratios differ on a positive translated triple. -/
theorem ordered_slopes {x y : Fin 3 → ℤ} (hx : StrictMono x) (hy : StrictMono y)
    (xpos : 0 < x 0) (ypos : 0 < y 0) {V : ℤ} (hV : 0 < V)
    (level : ∀ i, y i ^ 3 = x i ^ 3 + V) :
    ((y 1 : ℚ)-y 0)/((y 2 : ℚ)-y 0) < ((x 1 : ℚ)-x 0)/((x 2 : ℚ)-x 0) := by
  have h := (WholeSquareSecantArea.secant_area hx hy xpos ypos hV level).1
  have px : (0:ℚ) < (x 2 : ℚ)-x 0 := sub_pos.mpr (by exact_mod_cast hx (by decide : (0 : Fin 3)<2))
  have py : (0:ℚ) < (y 2 : ℚ)-y 0 := sub_pos.mpr (by exact_mod_cast hy (by decide : (0 : Fin 3)<2))
  apply (div_lt_div_iff₀ py px).mpr
  norm_cast
  unfold WholeSquareSecantArea.area at h
  nlinarith only [h]

private theorem cube_norm_sq {a b : ℂ} (h : a^3=b^3) :
    Complex.normSq a = Complex.normSq b := by
  have n := congrArg (fun z : ℂ => ‖z‖) h
  simp only [norm_pow] at n
  have eq := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective n
  rw [← Complex.sq_norm, ← Complex.sq_norm, eq]

theorem blend_norm_sq (s : ℝ) (a b : ℂ) :
    Complex.normSq (blend (s:ℂ) a b) =
      (1-s)*Complex.normSq a+s*Complex.normSq b-s*(1-s)*Complex.normSq (a-b) := by
  simp only [blend, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Equal cubes cannot give a different phase along a strict real convex interpolation. -/
theorem phase_collapse {s : ℝ} (hs : 0<s) (hs' : s<1) {a b : ℂ}
    (outer : b^3=a^3) (middle : (blend (s:ℂ) a b)^3=a^3) : b=a := by
  have e := cube_norm_sq outer
  have m := cube_norm_sq middle
  rw [blend_norm_sq, e] at m
  have zero : s*(1-s)*Complex.normSq (a-b)=0 := by linarith only [m]
  have hz : Complex.normSq (a-b)=0 :=
    (mul_eq_zero.mp zero).resolve_left (mul_ne_zero hs.ne' (sub_ne_zero.mpr hs'.ne'))
  exact (sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz)).symm

def outerCubic {F : Type*} [CommRing F] (A B C D : F) : F :=
  B^3-A^3-D^3+C^3

def horizontalCubic {F : Type*} [CommRing F] (s t A B C D : F) : F :=
  (blend s A B)^3-A^3-(blend t C D)^3+C^3

def verticalCubic {F : Type*} [CommRing F] (s t A B C D : F) : F :=
  (blend s A C)^3-A^3-(blend t B D)^3+B^3

theorem boundary_collision {s t u v : ℝ} (ht : 0<t) (ht' : t<1) {A C D : ℂ}
    (h₀ : outerCubic A A C D=0)
    (h₁ : horizontalCubic (s:ℂ) (t:ℂ) A A C D=0)
    (h₂ : verticalCubic (u:ℂ) (v:ℂ) A A C D=0) :
    D=C ∧ (blend (u:ℂ) A C)^3=(blend (v:ℂ) A C)^3 := by
  have eq₀ : D^3=C^3 := by unfold outerCubic at h₀; linear_combination -h₀
  have same : blend (s:ℂ) A A=A := by unfold blend; ring
  have eq₁ : (blend (t:ℂ) C D)^3=C^3 := by
    unfold horizontalCubic at h₁
    rw [same] at h₁
    linear_combination -h₁
  have e := phase_collapse ht ht' eq₀ eq₁
  subst D
  refine ⟨rfl, ?_⟩
  unfold verticalCubic at h₂
  linear_combination h₂

private theorem scalar_cube_ne {s t : ℝ} (h : s≠t) {z : ℂ} (nz : z≠0) :
    ((s:ℂ)*z)^3 ≠ ((t:ℂ)*z)^3 := by
  intro e
  simp only [mul_pow] at e
  have c := mul_right_cancel₀ (pow_ne_zero 3 nz) e
  have e' : s^3=t^3 := by exact_mod_cast c
  exact h ((Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective e')

theorem boundary_nonzero {u v : ℝ} (uv : u≠v) {A C : ℂ} (nz : A≠0 ∨ C≠0)
    (e : (blend (u:ℂ) A C)^3=(blend (v:ℂ) A C)^3) :
    A≠0 ∧ C≠0 ∧ blend (u:ℂ) A C≠0 ∧ blend (v:ℂ) A C≠0 := by
  have ha : A≠0 := by
    intro a
    have hc := nz.resolve_left (by simp [a])
    exact scalar_cube_ne uv hc (by simpa [a, blend] using e)
  have hc : C≠0 := by
    intro c
    have sub : 1-u ≠ 1-v := fun eq => uv (by linarith only [eq])
    apply scalar_cube_ne sub ha
    push_cast
    simpa [c, blend] using e
  have hn : blend (u:ℂ) A C≠0 := by
    intro h
    have h' : blend (v:ℂ) A C=0 := by
      by_contra hn
      exact pow_ne_zero 3 hn (by simpa [h, eq_comm] using e)
    have coeff : (v:ℂ)-(u:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast uv.symm)
    have elim : ((v:ℂ)-(u:ℂ))*A=0 := by
      unfold blend at h h'
      linear_combination (v:ℂ)*h-(u:ℂ)*h'
    exact mul_ne_zero coeff ha elim
  have hn' : blend (v:ℂ) A C≠0 := by
    intro h
    have h' : blend (u:ℂ) A C^3=0 := by simpa [h] using e
    exact pow_ne_zero 3 hn h'
  exact ⟨ha,hc,hn,hn'⟩

/-- The first two linearizations are independent in the normal directions to the collision line. -/
theorem boundary_normal_kernel {F : Type*} [Field F] [CharZero F] {A C s t β δ : F}
    (ha : A≠0) (hc : C≠0) (st : s≠t) (f : 3*A^2*β-3*C^2*δ=0)
    (g : 3*s*A^2*β-3*t*C^2*δ=0) : β=0 ∧ δ=0 := by
  have e : 3*(s-t)*A^2*β=0 := by linear_combination g-t*f
  have β₀ := (mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr st)) (pow_ne_zero 2 ha))
  have e' : 3*C^2*δ=0 := by
    rw [β₀] at f
    linear_combination -f
  exact ⟨β₀, (mul_eq_zero.mp e').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc))⟩

theorem boundary_tangent_kernel {F : Type*} [Field F] [CharZero F]
    {u v A C a c : F} (uv : u≠v) (ha : A≠0) (hu : blend u A C≠0)
    (e : (blend u A C)^3=(blend v A C)^3)
    (tangent : 3*(blend u A C)^2*blend u a c-3*(blend v A C)^2*blend v a c=0) :
    a*C=c*A := by
  let U := blend u A C
  have nz : 3*U^2*(u-v)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)) (sub_ne_zero.mpr uv)
  have eq : 3*U^2*(u-v)*(a*C-c*A)=0 := by
    unfold U
    unfold blend at e tangent ⊢
    linear_combination ((1-v)*a+v*c)*3*e-((1-v)*A+v*C)*tangent
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)

theorem resultant_degrees :
    Nat.choose 10 3=120 ∧ 3*20*9+4*27=648 ∧ (3:ℕ)^3=27 ∧ 3*9+1=28 := by
  decide

theorem height_product {Z M N Q C : ℕ} (a : Z≤N*M) (b : M≤C*Q^27) (c : N≤Q) :
    Z≤C*Q^28 := by
  calc Z ≤ N*M := a
    _ ≤ Q*(C*Q^27) := Nat.mul_le_mul c b
    _ = _ := by ring

#print axioms on_segment
#print axioms center_compatibility
#print axioms weighted_center
#print axioms recover_rank_loss
#print axioms ordered_slopes
#print axioms blend_norm_sq
#print axioms phase_collapse
#print axioms boundary_collision
#print axioms boundary_nonzero
#print axioms boundary_normal_kernel
#print axioms boundary_tangent_kernel
#print axioms resultant_degrees
#print axioms height_product

end OMA.SemiMagicCubes.WholeSquareOuterSlopeFibers
