import WholeSquareDetRatioConfluent
import WholeSquareMixedMinor

/-! A signed interpolation determinant obtained by centering at the
largest root, with a far-end weighted bound from each axis. -/
namespace OMA.SemiMagicCubes.WholeSquareJointInterpolation

open ResearchClaims RootDeterminantUpper WholeSquareDetRatio Set
open WholeSquareMixedMinor (minor)

def shiftForm {R : Type} [CommRing R] (g : Grid R) (r : R) : R :=
  (Matrix.of g).det - r*minor g

def axisSpan {R : Type} [CommRing R] (g : Grid R) : R :=
  (g 0 1^3-g 0 0^3)*(g 0 2^3-g 0 0^3)*(g 0 2^3-g 0 1^3)

def rootSpan {R : Type} [CommRing R] (g : Grid R) : R :=
  (g 1 0-g 0 0)*(g 2 0-g 0 0)*(g 2 0-g 1 0)

def rowArea {R : Type*} [CommRing R] (x y : Fin 3 → R) : R :=
  (x 1-x 0)*(y 2-y 1)-(x 2-x 1)*(y 1-y 0)

theorem first_column_identity {R : Type} [CommRing R] (g : Grid R) :
    shiftForm g (g 2 0)=
      (g 2 2-g 2 0)*rowArea (fun i => g i 0) (fun i => g i 1)-
      (g 2 1-g 2 0)*rowArea (fun i => g i 0) (fun i => g i 2) := by
  rw [shiftForm,Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  simp only [rowArea,minor,WholeSquareMixedMinor.m,
    show (0 : Fin 2).castSucc=0 from rfl,show (1 : Fin 2).castSucc=1 from rfl,
    show (0 : Fin 2).succ=1 from rfl,show (1 : Fin 2).succ=2 from rfl]
  ring

theorem last_column_identity {R : Type} [CommRing R] (g : Grid R) :
    shiftForm g (g 2 2)=
      (g 2 1-g 2 2)*rowArea (fun i => g i 2) (fun i => g i 0)-
      (g 2 0-g 2 2)*rowArea (fun i => g i 2) (fun i => g i 1) := by
  rw [shiftForm,Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  simp only [rowArea,minor,WholeSquareMixedMinor.m,
    show (0 : Fin 2).castSucc=0 from rfl,show (1 : Fin 2).castSucc=1 from rfl,
    show (0 : Fin 2).succ=1 from rfl,show (1 : Fin 2).succ=2 from rfl]
  ring

noncomputable def rootAt (H x : ℝ) : ℝ := Φ 0 (x^3+H)
noncomputable def rootFirst (H x : ℝ) : ℝ := x^2/(rootAt H x)^2
noncomputable def rootSecond (H x : ℝ) : ℝ := 2*H*x/(rootAt H x)^5

theorem first_deriv {H x : ℝ} (pos : 0 < x^3+H) :
    HasDerivAt (rootAt H) (rootFirst H x) x := by
  have dx := (hasDerivAt_pow 3 x).add_const H
  have comp := (hasDerivAt_Φ 0 pos).comp x dx
  have p := root_pos pos
  have eq : Φ 1 (x^3+H) = (1/3 : ℝ)*((rootAt H x)^2)⁻¹ := by
    change P 1*(x^3+H)^((1:ℝ)/3-(1:ℕ))=_
    conv_lhs => rw [← root_cube pos]
    rw [P_values.1]
    exact congrArg ((1/3 : ℝ)*·) (cube_rpow p 0)
  apply comp.congr_deriv
  rw [eq]
  norm_num [rootFirst]
  field_simp [show rootAt H x≠0 from p.ne']

theorem second_deriv {H x : ℝ} (pos : 0 < x^3+H) :
    HasDerivAt (rootFirst H) (rootSecond H x) x := by
  let y := rootAt H x
  have yp : 0<y := root_pos pos
  have ycb : y^3=x^3+H := root_cube pos
  have rule := (hasDerivAt_pow 2 x).div ((first_deriv pos).pow 2) (pow_ne_zero 2 yp.ne')
  apply rule.congr_deriv
  change ((2:ℕ)*x^(2-1)*y^2 - x^2*((2:ℕ)*y^(2-1)*(x^2/y^2)))/(y^2)^2 =
    2*H*x/y^5
  calc
    _ = 2*x*(y^3-x^3)/y^5 := by norm_num; field_simp [yp.ne']
    _ = _ := by rw [ycb]; ring

private theorem strict_dd2 {f f' f'' : ℝ → ℝ} {a b c : ℝ} (ab : a < b) (bc : b < c)
    (df : ∀ t ∈ Icc a c, HasDerivAt f (f' t) t)
    (df' : ∀ t ∈ Icc a c, HasDerivAt f' (f'' t) t)
    (pos : ∀ t ∈ Icc a c, 0 < f'' t) : 0 < dd2 f a b c := by
  obtain ⟨u,hu,eu⟩ := exists_hasDerivAt_eq_slope f f' ab
    (fun t ht => (df t ⟨ht.1,ht.2.trans bc.le⟩).continuousAt.continuousWithinAt)
    (fun t ht => df t ⟨ht.1.le,ht.2.le.trans bc.le⟩)
  obtain ⟨v,hv,ev⟩ := exists_hasDerivAt_eq_slope f f' bc
    (fun t ht => (df t ⟨ab.le.trans ht.1,ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht => df t ⟨ab.le.trans ht.1.le,ht.2.le⟩)
  have uv := hu.2.trans hv.1
  obtain ⟨w,hw,ew⟩ := exists_hasDerivAt_eq_slope f' f'' uv
    (fun t ht => (df' t ⟨hu.1.le.trans ht.1,ht.2.trans hv.2.le⟩).continuousAt.continuousWithinAt)
    (fun t ht => df' t ⟨hu.1.le.trans ht.1.le,ht.2.le.trans hv.2.le⟩)
  have wp := pos w ⟨(hu.1.trans hw.1).le,(hw.2.trans hv.2).le⟩
  rw [ew] at wp
  have p := (div_pos_iff_of_pos_right (sub_pos.mpr uv)).mp wp
  unfold dd2 dd1
  rw [← eu,← ev]
  exact div_pos p (sub_pos.mpr (ab.trans bc))

theorem curvature_bias {x X y z Y W H K : ℝ}
    (xp : 0<x) (xX : x≤X) (yp : 0<y) (zp : 0<z) (Yp : 0<Y) (YW : Y<W)
    (HK : H<K) (cy : y^3=x^3+H) (cz : z^3=x^3+K)
    (cY : Y^3=X^3+H) (cW : W^3=X^3+K) :
    (X^2+X*Y+Y^2)/y^5 > (X^2+X*W+W^2)/z^5 := by
  let U := X^2+X*Y+Y^2
  let V := X^2+X*W+W^2
  have Xp := xp.trans_le xX
  have Wp := Yp.trans YW
  have Up : 0<U := by dsimp [U]; positivity
  have Vp : 0<V := by dsimp [V]; positivity
  have set : U*W^2 - V*Y^2 = (W-Y)*(X^2*(W+Y)+X*W*Y) := by dsimp [U,V]; ring
  have setpos : 0 < U*W^2 - V*Y^2 := by rw [set]; positivity
  have fifth : V*Y^5 < U*W^5 := calc
    _ = (V*Y^2)*Y^3 := by ring
    _ < (U*W^2)*W^3 := mul_lt_mul'' (sub_pos.mp setpos)
      (pow_lt_pow_left₀ YW Yp.le (by decide : 3 ≠ 0)) (by positivity) (by positivity)
    _ = _ := by ring
  have calcube : (z*Y)^3-(y*W)^3=(K-H)*(X^3-x^3) := by
    rw [mul_pow,mul_pow,cy,cz,cY,cW]
    ring
  have diff : 0 ≤ (z*Y)^3-(y*W)^3 := by
    rw [calcube]
    exact mul_nonneg (sub_nonneg.mpr HK.le) (sub_nonneg.mpr (pow_le_pow_left₀ xp.le xX 3))
  have yz : y*W≤z*Y := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).le_iff_le.mp
    (sub_nonneg.mp diff)
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤y*W) yz 5) Vp.le
  have b := mul_lt_mul_of_pos_left fifth (pow_pos zp 5)
  change V/z^5 < U/y^5
  apply (div_lt_div_iff₀ (pow_pos zp 5) (pow_pos yp 5)).mpr
  apply (mul_lt_mul_iff_right₀ (pow_pos Wp 5)).mp
  simp only [mul_pow] at a
  nlinarith only [a,b]

theorem area_identity {f : ℝ → ℝ} {x : Fin 3 → ℝ} (h₁ : x 0 < x 1) (h₂ : x 1 < x 2) :
    rowArea x (fun i => f (x i)) =
      ((x 1-x 0)*(x 2-x 0)*(x 2-x 1))*dd2 f (x 0) (x 1) (x 2) := by
  unfold rowArea dd2 dd1
  field_simp [(sub_pos.mpr h₁).ne',(sub_pos.mpr h₂).ne',
    (sub_pos.mpr (h₁.trans h₂)).ne']

private theorem blend_area {x y z : Fin 3 → ℝ} {H K : ℝ}
    (hp : ∀ i, 0 < x i) (yp : ∀ i, 0 < y i) (zp : ∀ i, 0 < z i)
    (h₁ : x 0 < x 1) (h₂ : x 1 < x 2) (HK : H<K)
    (hy : ∀ i, y i^3=x i^3+H) (hz : ∀ i, z i^3=x i^3+K)
    (same : 0 < (y 2-x 2)*(z 2-x 2)) :
    0 < (z 2-x 2)*rowArea x y-(y 2-x 2)*rowArea x z := by
  let u := y 2-x 2
  let v := z 2-x 2
  let f (t : ℝ) := v*rootAt H t-u*rootAt K t
  let f' (t : ℝ) := v*rootFirst H t-u*rootFirst K t
  let f'' (t : ℝ) := v*rootSecond H t-u*rootSecond K t
  have pos (t : ℝ) (ht : t∈Icc (x 0) (x 2)) : 0<t^3+H := by
    have a := pow_le_pow_left₀ (hp 0).le ht.1 3
    nlinarith only [a,hy 0,pow_pos (yp 0) 3]
  have pos' (t : ℝ) (ht : t∈Icc (x 0) (x 2)) : 0<t^3+K := by
    linarith only [pos t ht,HK]
  have df (t : ℝ) (ht : t∈Icc (x 0) (x 2)) : HasDerivAt f (f' t) t :=
    ((first_deriv (pos t ht)).const_mul v).sub ((first_deriv (pos' t ht)).const_mul u)
  have df' (t : ℝ) (ht : t∈Icc (x 0) (x 2)) : HasDerivAt f' (f'' t) t :=
    ((second_deriv (pos t ht)).const_mul v).sub ((second_deriv (pos' t ht)).const_mul u)
  have pp (t : ℝ) (ht : t∈Icc (x 0) (x 2)) : 0<f'' t := by
    have tp := (hp 0).trans_le ht.1
    have YW : y 2<z 2 := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).lt_iff_lt.mp
      (by linarith only [hy 2,hz 2,HK])
    have bias := curvature_bias tp ht.2 (root_pos (pos t ht)) (root_pos (pos' t ht))
      (yp 2) YW HK (root_cube (pos t ht)) (root_cube (pos' t ht)) (hy 2) (hz 2)
    have uh : u*(x 2^2+x 2*y 2+y 2^2)=H := by dsimp [u]; linear_combination hy 2
    have vh : v*(x 2^2+x 2*z 2+z 2^2)=K := by dsimp [v]; linear_combination hz 2
    have fact : f'' t = 2*t*(u*v)*(
        (x 2^2+x 2*y 2+y 2^2)/(rootAt H t)^5 -
        (x 2^2+x 2*z 2+z 2^2)/(rootAt K t)^5) := by
      change v*(2*H*t/(rootAt H t)^5)-u*(2*K*t/(rootAt K t)^5)=_
      rw [← uh,← vh]
      ring
    rw [fact]
    exact mul_pos (mul_pos (by positivity) same) (sub_pos.mpr bias)
  have ddp := strict_dd2 h₁ h₂ df df' pp
  have ef (i) : f (x i)=v*y i-u*z i := by
    unfold f rootAt
    rw [← hy i,← hz i,cube_root_eq (yp i),cube_root_eq (zp i)]
  have id : rowArea x (fun i => f (x i))=v*rowArea x y-u*rowArea x z := by
    unfold rowArea
    dsimp only
    rw [ef 0,ef 1,ef 2]
    ring
  rw [← id,area_identity h₁ h₂]
  exact mul_pos (mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (h₁.trans h₂))) (sub_pos.mpr h₂)) ddp

/-- The maximal-root-centered determinant is strictly positive even on a
wide real grid. This uses all three samples on the same variable curve. -/
theorem far_center_positive {g : Grid ℝ} (hg : SortedRootGrid g) :
    0 < shiftForm g (g 2 2) := by
  let x (i : Fin 3) := g i 2
  let y (i : Fin 3) := g i 0
  let z (i : Fin 3) := g i 1
  let H := g 0 0^3-g 0 2^3
  let K := g 0 1^3-g 0 2^3
  have cube : StrictMono (fun u : ℝ => u^3) := Odd.strictMono_pow (by decide : Odd 3)
  have HK : H<K := sub_lt_sub_right (cube (hg.2.2.1 0 (by decide))) _
  have yr (i) : y i^3=x i^3+H := by
    dsimp [x,y,H]
    linarith only [hg.2.2.2.2 i 2]
  have zr (i) : z i^3=x i^3+K := by
    dsimp [x,z,K]
    linarith only [hg.2.2.2.2 i 2,hg.2.2.2.2 i 1]
  rw [last_column_identity]
  exact blend_area (x:=x) (y:=y) (z:=z) (fun i => hg.2.1 i 2)
    (fun i => hg.2.1 i 0) (fun i => hg.2.1 i 1) (hg.2.2.2.1 2 (by decide))
    (hg.2.2.2.1 2 (by decide)) HK yr zr
    (mul_pos_of_neg_of_neg (sub_lt_zero.mpr (hg.2.2.1 2 (by decide)))
      (sub_lt_zero.mpr (hg.2.2.1 2 (by decide))))

#print axioms first_column_identity
#print axioms last_column_identity
#print axioms first_deriv
#print axioms second_deriv
#print axioms curvature_bias
#print axioms area_identity
#print axioms far_center_positive

end OMA.SemiMagicCubes.WholeSquareJointInterpolation
