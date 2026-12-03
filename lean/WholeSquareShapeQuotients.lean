import WholeSquareProductShapeGrid

/-! Rational curves required by a lift of a product shape. The two elliptic
equations retain a common abscissa parameter u; their affine coordinates are
defined on the entire admissible interval. -/
namespace OMA.SemiMagicCubes.WholeSquareShapeQuotients

open WholeSquareProductShape CubeProgressions

def parameter (k v w : ℚ) := (w-v)*(1-k)/((1-w)*(1-k*v))

def Sextic (d z y : ℚ) : Prop := y^2 = (z^3-1)^2-4*d*z^3

def Minus (d X Y : ℚ) : Prop := Y^2=X^3+(3*X-4*d)^2

def Plus (d X Y : ℚ) : Prop := Y^2=X^3+(3*X+4*(d+1))^2

private theorem signs {k v w : ℚ} (h : Ordered k v w) :
    0 < 1-w ∧ 0 < 1-k*v ∧ 0 < parameter k v w := by
  obtain ⟨hk,hk1,hv,hvw,hw⟩ := h
  have a : 0<1-w := sub_pos.mpr hw
  have b : 0<1-k*v := sub_pos.mpr (lt_trans (by simpa using mul_lt_mul_of_pos_right hk1 hv) (hvw.trans hw))
  exact ⟨a,b,div_pos (mul_pos (sub_pos.mpr hvw) (sub_pos.mpr hk1)) (mul_pos a b)⟩

/-- The parameter of the quotient has an additional cube condition already on the interior. -/
theorem parameter_cube {k v w : ℚ} (o : Ordered k v w) (i : Interior k v w) :
    0 < parameter k v w ∧ CubeValue (1+parameter k v w) := by
  obtain ⟨a,ha⟩ := i.1
  obtain ⟨b,hb⟩ := i.2.1
  obtain ⟨c,hc⟩ := i.2.2.1
  obtain ⟨e,he⟩ := i.2.2.2
  obtain ⟨uw,uv,hd⟩ := signs o
  refine ⟨hd,a*e/(b*c),?_⟩
  rw [div_pow,mul_pow,mul_pow,ha,hb,hc,he]
  unfold parameter
  have den := mul_ne_zero uw.ne' uv.ne'
  apply (div_eq_iff den).2
  rw [add_mul, div_mul_cancel₀ _ den]
  ring

private def Mark (k v w h z : ℚ) : Prop :=
  (1-k*v)*(h-1)*(1-h*w)*z^3 = (1-w)*(h-k)*(1-h*v)

private theorem mark {k v w h : ℚ} (cond : Conditions k v w h) :
    ∃ z : ℚ, 0<z ∧ Mark k v w h z := by
  obtain ⟨ord,inside,range,bd⟩ := cond
  obtain ⟨a,ha⟩ := bd.1
  obtain ⟨b,hb⟩ := bd.2.1
  obtain ⟨c,hc⟩ := bd.2.2.1
  obtain ⟨e,he⟩ := bd.2.2.2
  obtain ⟨m,hm⟩ := inside.2.1
  obtain ⟨n,hn⟩ := inside.2.2.1
  obtain ⟨sw,skv,_⟩ := signs ord
  obtain ⟨_,hk,hv,hvw,_⟩ := ord
  obtain ⟨h1,hu⟩ := range
  have hp := lt_trans (by decide : (0:ℚ)<1) h1
  have sw' : 0<1-h*w := sub_pos.mpr ((lt_div_iff₀ (hv.trans hvw)).mp (lt_min_iff.mp hu).2)
  have sv' : 0<1-h*v := sub_pos.mpr ((lt_div_iff₀ hv).mp (lt_min_iff.mp hu).1)
  have sh : 0<1-1/h := sub_pos.mpr ((div_lt_one hp).mpr h1)
  have kh : 0<1-k/h := sub_pos.mpr ((div_lt_one hp).mpr (hk.trans h1))
  have pos {x q : ℚ} (e : x^3=q) (pos : 0<q) : 0<x := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hh
    nlinarith
  have am := pos ha sh
  have em := pos he sw'
  have nm := pos hn skv
  refine ⟨m*b*c/(n*a*e),div_pos (mul_pos (mul_pos (pos hm sw) (pos hb kh)) (pos hc sv'))
    (mul_pos (mul_pos nm am) em),?_⟩
  unfold Mark
  simp only [div_pow,mul_pow,ha,hb,hc,he,hm,hn]
  field_simp [hp.ne',skv.ne',sh.ne',sw'.ne',sub_ne_zero.mpr h1.ne'] <;> ring

private theorem discriminant {k v w h z : ℚ} (o : Ordered k v w) (m : Mark k v w h z) :
    ∃ y : ℚ, Sextic (parameter k v w) z y := by
  let P := (1-k*v)*z^3
  let Q := 1-w
  let N := (1-w)*(1-k*v)
  let A := v*Q-w*P
  let B := (1+w)*P-(1+k*v)*Q
  let C := k*Q-P
  obtain ⟨sw,skv,_⟩ := signs o
  have nz : N ≠ 0 := mul_ne_zero sw.ne' skv.ne'
  have quad : A*h^2+B*h+C=0 := by
    dsimp [A,B,C,P,Q]
    unfold Mark at m
    linear_combination m
  have square : (2*A*h+B)^2=B^2-4*A*C := by linear_combination 4*A*quad
  have disc : B^2-4*A*C = N^2*(z^3-1)^2-4*(w-v)*(1-k)*N*z^3 := by
    dsimp [B,A,C,N,P,Q]; ring
  refine ⟨(2*A*h+B)/N,?_⟩
  change ((2*A*h+B)/N)^2 = (z^3-1)^2-4*((w-v)*(1-k)/N)*z^3
  rw [div_pow,square,disc]
  field_simp [nz] <;> ring

theorem boundary_sextic {k v w h : ℚ} (cond : Conditions k v w h) :
    ∃ z y : ℚ, 0<z ∧ Sextic (parameter k v w) z y := by
  obtain ⟨z,hz,m⟩ := mark cond
  obtain ⟨y,e⟩ := discriminant cond.1 m
  exact ⟨z,y,hz,e⟩

private theorem invert {q b c y : ℚ} (hq : q ≠ 0)
    (hy : y^2=q^2*(q+c)^2+b*q) :
    (b*y/q^2)^2=(b/q)^3+(c*(b/q)+b)^2 := by
  field_simp [hq]
  linear_combination b^2 * hy

/-- Both elliptic equations must have rational points over the same u>2. -/
theorem common_parameter {d z y : ℚ} (hd : 0<d) (hz : 0<z) (e : Sextic d z y) :
    ∃ u Y₁ Y₂ : ℚ, 2<u ∧ Minus d (-4*d/(u-2)) Y₁ ∧ Plus d (-4*(d+1)/(u+2)) Y₂ := by
  unfold Sextic at e
  have nz : z≠1 := by
    rintro rfl
    norm_num at e
    nlinarith [sq_nonneg y]
  let u := z+1/z
  have id : (u-2)*z=(z-1)^2 := by dsimp [u]; field_simp; ring
  have hu : 2<u := by
    by_contra! le
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) hz.le
    rw [id] at this
    exact (sq_pos_of_ne_zero (sub_ne_zero.mpr nz)).not_ge this
  have q₁ : u-2≠0 := sub_ne_zero.mpr hu.ne'
  have q₂ : u+2≠0 := by linarith
  have m : (y*(z-1)/z^2)^2=(u-2)^2*((u-2)+3)^2+(-4*d)*(u-2) := by
    dsimp [u]
    field_simp [hz.ne']
    linear_combination (z-1)^2 * e
  have p : (y*(z+1)/z^2)^2=(u+2)^2*((u+2)+(-3))^2+(-4*(d+1))*(u+2) := by
    dsimp [u]
    field_simp [hz.ne']
    linear_combination (z+1)^2 * e
  refine ⟨u,-4*d*(y*(z-1)/z^2)/(u-2)^2,-4*(d+1)*(y*(z+1)/z^2)/(u+2)^2,hu,?_,?_⟩
  · unfold Minus
    linear_combination (invert q₁ m)
  · unfold Plus
    linear_combination (invert (q:=u+2) (c:= -3) (b:= -4*(d+1)) q₂ p)

theorem required_by_shape {k v w h : ℚ} (cond : Conditions k v w h) :
    let d := parameter k v w
    ∃ u Y₁ Y₂ : ℚ, 2<u ∧ Minus d (-4*d/(u-2)) Y₁ ∧ Plus d (-4*(d+1)/(u+2)) Y₂ := by
  obtain ⟨z,y,hz,e⟩ := boundary_sextic cond
  exact common_parameter (signs cond.1).2.2 hz e

#print axioms parameter_cube
#print axioms boundary_sextic
#print axioms common_parameter
#print axioms required_by_shape
end OMA.SemiMagicCubes.WholeSquareShapeQuotients
