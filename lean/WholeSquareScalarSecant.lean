import WholeSquareDiscriminantPair
import WholeSquareParityCubeSum

/-! The third rational Hesse shape on an equal-Vandermonde secant
and the obstruction to matching its physical product scale. -/
namespace OMA.SemiMagicCubes.WholeSquareScalarSecant
open WholeSquareDiscriminantPair (discriminant)
open WholeSquareParityCubeSum (no_four_point)

def third (s u v : ℚ) := -s^2/4-u-v

theorem horizontal_factor {s u v y : ℚ} (ne : u≠v)
    (p : discriminant s 1 u=y^2) (q : discriminant s 1 v=y^2) (T : ℚ) :
    discriminant s 1 T-y^2=4*(T-u)*(T-v)*(T-third s u v) := by
  unfold discriminant at *
  have a : (u-v)*(4*(u^2+u*v+v^2)+s^2*(u+v)-18*s)=0 := by
    linear_combination p-q
  have b := (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr ne)
  unfold third
  linear_combination p+(T-u)*b

theorem third_same_level {s u v y : ℚ} (ne : u≠v)
    (p : discriminant s 1 u=y^2) (q : discriminant s 1 v=y^2) :
    discriminant s 1 (third s u v)=y^2 := by
  have e := horizontal_factor ne p q (third s u v)
  exact sub_eq_zero.mp (by simpa using e)

theorem third_positive {s u v y : ℚ} (s0 : 0<s) (up : u<0) (vp : v<0)
    (ne : u≠v) (p : discriminant s 1 u=y^2) (q : discriminant s 1 v=y^2) :
    0<third s u v := by
  have e := horizontal_factor ne p q 0
  unfold discriminant at e
  have pos : 0<4*s^3+27+y^2 := by positivity
  have uv : 0<4*u*v := by nlinarith only [mul_pos_of_neg_of_neg up vp]
  by_contra! h
  have neg := mul_nonpos_of_nonneg_of_nonpos uv.le h
  nlinarith only [e,pos,neg]

/-- Translation by (0,4) handles negative abscissae in the same
rank-zero model that excludes all its positive abscissae. -/
theorem no_four_nonzero {X Y : ℚ} (n : X≠0) (eq : Y^2=X^3+16) : False := by
  by_cases xp : 0<X
  · exact no_four_point xp eq
  have xn : X<0 := lt_of_le_of_ne (le_of_not_gt xp) n
  let k := (Y-4)/X
  have f : k^2*X+8*k-X^2=0 := by
    dsimp [k]; field_simp [n]; linear_combination eq
  let Z := k^2-X
  have zp : 0<Z := by dsimp [Z]; nlinarith only [sq_nonneg k,xn]
  apply no_four_point (Y:= -4-k*Z) zp
  dsimp [Z]
  linear_combination (k^2-X)*f

/-- The nonzero Vandermonde of ANY rational triple is noncubic. -/
theorem no_vand_cube {a b c w : ℚ} (n : w≠0)
    (e : (a-b)*(b-c)*(c-a)=w^3) : False := by
  have d : a-c≠0 := by
    intro h
    have z : a=c := sub_eq_zero.mp h
    subst a
    simp at e
    exact (pow_ne_zero 3 n) e.symm
  let t := (a-b)/(a-c)
  let u := -w/(a-c)
  have f : t*(1-t)=u^3 := by
    dsimp [u,t]; field_simp [d]; linear_combination -e
  have un : u≠0 := div_ne_zero (neg_ne_zero.mpr n) d
  apply no_four_nonzero (X:= -4*u) (Y:=4*(2*t-1)) (mul_ne_zero (by norm_num) un)
  linear_combination -64*f

/-- Restricting the Hesse cubic to the rational line
alpha + beta*t + gamma*u = 0 leaves a cubic in each coordinate. -/
def cut (s α β γ t : ℚ) :=
  γ^3*(1+t^3)-(α+β*t)^3+s*t*(α+β*t)*γ^2

theorem line_restriction {s α β γ t u : ℚ} (h : 1+t^3+u^3=s*t*u)
    (line : α+β*t+γ*u=0) : cut s α β γ t=0 := by
  unfold cut
  linear_combination γ^3*h+
    (s*t*γ^2-((α+β*t)^2-(α+β*t)*(γ*u)+(γ*u)^2))*line

theorem chord_norm {s α β γ t₁ t₂ t₃ u₁ u₂ u₃ : ℚ}
    (b : ∀ T,cut s α β γ T=(γ^3-β^3)*(T-t₁)*(T-t₂)*(T-t₃))
    (c : ∀ T,cut s α γ β T=(β^3-γ^3)*(T-u₁)*(T-u₂)*(T-u₃)) :
    (t₁*u₁)*(t₂*u₂)*(t₃*u₃)*(β^3-γ^3)^3=
      (α^3-β^3)*(β^3-γ^3)*(γ^3-α^3) := by
  have h := b 0
  have j := c 0
  unfold cut at h j
  linear_combination -(β^3-γ^3)*((β^3-γ^3)*u₁*u₂*u₃)*h+
    (β^3-γ^3)*(γ^3-α^3)*j

theorem third_scale_impossible {α β γ A B C m n : ℚ}
    (gap : β^3≠γ^3) (nz : A*m*n≠0) (two : B=A*m^3)
    (norm : A*B*C*(β^3-γ^3)^3=(α^3-β^3)*(β^3-γ^3)*(γ^3-α^3)) :
    C≠A*n^3 := by
  intro three
  apply no_vand_cube (a:=α^3) (b:=β^3) (c:=γ^3) (w:=(A*m*n)*(β^3-γ^3))
    (mul_ne_zero nz (sub_ne_zero.mpr gap))
  rw [←norm,two,three]
  ring

/-- If all three raw projective triples could be scaled to common
product M, the norm identity would turn the chord Vandermonde into a
rational cube. The certificate allows any nonzero rational signs. -/
theorem no_three_products {a b c M h₀ h₁ h₂ α β γ : ℚ}
    (abc : a*b*c≠0) (m : M≠0) (gap : β^3≠γ^3)
    (p : h₀*a^3=M) (q : h₁*b^3=M) (r : h₂*c^3=M)
    (norm : h₀*h₁*h₂*(β^3-γ^3)^3=(α^3-β^3)*(β^3-γ^3)*(γ^3-α^3)) : False := by
  let w := M*(β^3-γ^3)/(a*b*c)
  apply no_vand_cube (a:=α^3) (b:=β^3) (c:=γ^3) (w:=w)
    (div_ne_zero (mul_ne_zero m (sub_ne_zero.mpr gap)) abc)
  have h : (h₀*h₁*h₂)*(a*b*c)^3=M^3 := by
    calc
      _ = (h₀*a^3)*(h₁*b^3)*(h₂*c^3) := by ring
      _ = _ := by rw [p,q,r]; ring
  have v : h₀*h₁*h₂=(M/(a*b*c))^3 := by
    rw [div_pow]
    exact (eq_div_iff (pow_ne_zero 3 abc)).2 h
  dsimp [w]
  rw [←norm,v]
  ring

#print axioms no_three_products
#print axioms horizontal_factor
#print axioms third_same_level
#print axioms third_positive
#print axioms no_four_nonzero
#print axioms no_vand_cube
#print axioms line_restriction
#print axioms chord_norm
#print axioms third_scale_impossible
end OMA.SemiMagicCubes.WholeSquareScalarSecant
