import WholeSquareJointInterpolation

/-! Weighted estimates for the maximal-root-centered determinant
that avoid the least root in the derivative denominators. -/
namespace OMA.SemiMagicCubes.WholeSquareJointInterpolation

open ResearchClaims RootDeterminantUpper WholeSquareDetRatio Set
open WholeSquareMixedMinor (minor minor_pos_real)

private theorem inverse_difference {y z : ℝ} (yp : 0 < y) (yz : y < z) :
    0 ≤ (y^5)⁻¹-(z^5)⁻¹ ∧
      ((y^5)⁻¹-(z^5)⁻¹)*y^8 ≤ 5*(z^3-y^3) := by
  have zp := yp.trans yz
  let d := (y^5)⁻¹-(z^5)⁻¹
  have dn : 0≤d := by
    change 0 ≤ (y^5)⁻¹-(z^5)⁻¹
    exact sub_nonneg.mpr (inv_anti₀ (pow_pos yp 5) (pow_le_pow_left₀ yp.le yz.le 5))
  have tangent : d*y^6 ≤ 5*(z-y) := by
    apply (mul_le_mul_iff_right₀ (pow_pos zp 5)).mp
    have eq : 5*(z-y)*z^5-z^5*(d*y^6) =
        (z-y)^2*(5*z^4+4*z^3*y+3*z^2*y^2+2*z*y^3+y^4) := by
      unfold d
      field_simp [yp.ne',zp.ne']
      <;> ring
    have q : 0 ≤ (z-y)^2*(5*z^4+4*z^3*y+3*z^2*y^2+2*z*y^3+y^4) := by positivity
    linarith only [eq,q]
  have gap : y^2*(z-y)≤z^3-y^3 := by
    nlinarith only [mul_nonneg (sub_pos.mpr yz).le (show 0≤z^2+z*y by positivity)]
  have c := mul_le_mul_of_nonneg_left tangent (sq_nonneg y)
  exact ⟨dn,by nlinarith only [c,gap]⟩

private theorem blend_upper {x y z : Fin 3 → ℝ} {H K : ℝ}
    (xp : ∀ i, 0 < x i) (yp : ∀ i, 0 < y i) (zp : ∀ i, 0 < z i)
    (a : x 0 < x 1) (b : x 1 < x 2)
    (Hp : 0 < H) (HK : H < K)
    (hy : ∀ i, y i^3=x i^3+H) (hz : ∀ i, z i^3=x i^3+K) :
    x 2^2*y 0^7*((z 2-x 2)*rowArea x y-(y 2-x 2)*rowArea x z) ≤
      5*(H*K*(K-H))*((x 1-x 0)*(x 2-x 0)*(x 2-x 1)) := by
  let u := y 2-x 2
  let v := z 2-x 2
  let f (t : ℝ) := v*rootAt H t-u*rootAt K t
  let f' (t : ℝ) := v*rootFirst H t-u*rootFirst K t
  let f'' (t : ℝ) := v*rootSecond H t-u*rootSecond K t
  let scale := x 2^2*y 0^7
  let C := H*K*(K-H)
  let bound := 10*C/scale
  have sp : 0<scale := mul_pos (pow_pos (xp 2) 2) (pow_pos (yp 0) 7)
  have Kp := Hp.trans HK
  have cube : StrictMono (fun t : ℝ => t^3) := Odd.strictMono_pow (by decide : Odd 3)
  have xy : x 2 < y 2 := cube.lt_iff_lt.mp (by linarith only [hy 2,Hp])
  have yz : y 2 < z 2 := cube.lt_iff_lt.mp (by linarith only [hy 2,hz 2,HK])
  have up : 0<u := sub_pos.mpr xy
  have vp : 0<v := sub_pos.mpr (xy.trans yz)
  have Hy : u*(x 2^2+x 2*y 2+y 2^2)=H := by dsimp [u]; linear_combination hy 2
  have Kz : v*(x 2^2+x 2*z 2+z 2^2)=K := by dsimp [v]; linear_combination hz 2
  have wu : H*v≤K*u := by
    have cmp : (x 2^2+x 2*y 2+y 2^2) ≤ (x 2^2+x 2*z 2+z 2^2) := by
      nlinarith only [mul_nonneg (xp 2).le (sub_nonneg.mpr yz.le),
        pow_le_pow_left₀ (yp 2).le yz.le 2]
    have m := mul_le_mul_of_nonneg_left cmp (mul_pos up vp).le
    nlinarith only [m,congrArg (·*v) Hy,congrArg (·*u) Kz]
  have wH : x 2^2*u≤H := by
    have h := mul_nonneg up.le (add_nonneg (mul_nonneg (xp 2).le (yp 2).le) (sq_nonneg (y 2)))
    nlinarith only [h,Hy]
  have pos (t : ℝ) (ht : t∈Icc (x 0) (x 2)) : 0<t^3+H :=
    add_pos (pow_pos ((xp 0).trans_le ht.1) 3) Hp
  have pos' (t : ℝ) (ht : t∈Icc (x 0) (x 2)) : 0<t^3+K :=
    add_pos (pow_pos ((xp 0).trans_le ht.1) 3) Kp
  have df (t : ℝ) (ht : t∈Icc (x 0) (x 2)) : HasDerivAt f (f' t) t :=
    ((first_deriv (pos t ht)).const_mul v).sub ((first_deriv (pos' t ht)).const_mul u)
  have df' (t : ℝ) (ht : t∈Icc (x 0) (x 2)) : HasDerivAt f' (f'' t) t :=
    ((second_deriv (pos t ht)).const_mul v).sub ((second_deriv (pos' t ht)).const_mul u)
  have bounds (t : ℝ) (ht : t∈Icc (x 0) (x 2)) : 0≤f'' t ∧ f'' t≤bound := by
    let c := rootAt H t
    let d := rootAt K t
    have tp := (xp 0).trans_le ht.1
    have cp : 0<c := root_pos (pos t ht)
    have dp : 0<d := root_pos (pos' t ht)
    have cb : c^3=t^3+H := root_cube (pos t ht)
    have db : d^3=t^3+K := root_cube (pos' t ht)
    have cd : c<d := cube.lt_iff_lt.mp (by linarith only [cb,db,HK])
    have tc : t≤c := cube.le_iff_le.mp (by linarith only [cb,Hp])
    have yc : y 0≤c := cube.le_iff_le.mp (by linarith only [cb,hy 0,cube.monotone ht.1])
    have bias := curvature_bias tp ht.2 cp dp (yp 2) yz HK cb db (hy 2) (hz 2)
    have low : 0≤f'' t := by
      have fact : f'' t = 2*t*(u*v)*(
          (x 2^2+x 2*y 2+y 2^2)/c^5-(x 2^2+x 2*z 2+z 2^2)/d^5) := by
        change v*(2*H*t/c^5)-u*(2*K*t/d^5)=_
        rw [← Hy,← Kz]
        ring
      rw [fact]
      exact (mul_pos (mul_pos (by positivity) (mul_pos up vp)) (sub_pos.mpr bias)).le
    obtain ⟨ip,hi⟩ := inverse_difference cp cd
    have gap : d^3-c^3=K-H := by linarith only [cb,db]
    have tw : t*y 0^7 ≤ c^8 := by
      calc
        _ ≤ c*c^7 := mul_le_mul tc (pow_le_pow_left₀ (yp 0).le yc 7)
          (pow_nonneg (yp 0).le 7) cp.le
        _ = _ := by ring
    have w := mul_le_mul_of_nonneg_left tw ip
    have major := mul_le_mul_of_nonneg_right wu (show 0 ≤ 2*t*(c^5)⁻¹ by positivity)
    have fmax : f'' t≤2*K*u*t*((c^5)⁻¹-(d^5)⁻¹) := by
      change v*(2*H*t/c^5)-u*(2*K*t/d^5)≤_
      simp only [div_eq_mul_inv]
      nlinarith only [major]
    have fd := mul_le_mul_of_nonneg_right fmax sp.le
    have prod := mul_le_mul wH (show ((c^5)⁻¹-(d^5)⁻¹)*(t*y 0^7) ≤ 5*(K-H) by
      linarith only [w,hi,gap]) (mul_nonneg ip (mul_nonneg tp.le (pow_nonneg (yp 0).le 7))) Hp.le
    have prod' := mul_le_mul_of_nonneg_left prod (show 0≤2*K by positivity)
    refine ⟨low,?_⟩
    apply (le_div_iff₀ sp).mpr
    dsimp [scale,C] at fd ⊢
    nlinarith only [fd,prod']
  have dd := (dd2_bounds a b df df' bounds).2
  have reply : scale*dd2 f (x 0) (x 1) (x 2) ≤ 5*C := by
    have d := mul_le_mul_of_nonneg_left dd sp.le
    have z : scale*(bound/2)=5*C := by dsimp [bound]; field_simp [sp.ne'] <;> ring
    exact d.trans_eq z
  have ef (i) : f (x i)=v*y i-u*z i := by
    unfold f rootAt
    rw [← hy i,← hz i,cube_root_eq (yp i),cube_root_eq (zp i)]
  have id : rowArea x (fun i => f (x i))=v*rowArea x y-u*rowArea x z := by
    unfold rowArea
    dsimp only
    rw [ef 0,ef 1,ef 2]
    ring
  change scale*(v*rowArea x y-u*rowArea x z)≤_
  rw [←id,area_identity a b]
  have pr : 0≤(x 1-x 0)*(x 2-x 0)*(x 2-x 1) := by
    exact (mul_pos (mul_pos (sub_pos.mpr a) (sub_pos.mpr (a.trans b))) (sub_pos.mpr b)).le
  have h := mul_le_mul_of_nonneg_right reply pr
  dsimp only [C] at h
  nlinarith only [h]

theorem first_column_weighted {g : Grid ℝ} (hg : SortedRootGrid g) :
    g 2 0^2*g 0 1^7*shiftForm g (g 2 0) ≤ 5*axisSpan g*rootSpan g := by
  let x (i : Fin 3) := g i 0
  let y (i : Fin 3) := g i 1
  let z (i : Fin 3) := g i 2
  let H := g 0 1^3-g 0 0^3
  let K := g 0 2^3-g 0 0^3
  have cube : StrictMono (fun t : ℝ => t^3) := Odd.strictMono_pow (by decide : Odd 3)
  have hp : 0<H := sub_pos.mpr (cube (hg.2.2.1 0 (by decide)))
  have hk : H<K := sub_lt_sub_right (cube (hg.2.2.1 0 (by decide))) _
  have hy (i) : y i^3=x i^3+H := by dsimp [x,y,H]; linarith only [hg.2.2.2.2 i 1]
  have hz (i) : z i^3=x i^3+K := by dsimp [x,z,K]; linarith only [hg.2.2.2.2 i 2]
  have h := blend_upper (x:=x) (y:=y) (z:=z)
    (fun i => hg.2.1 i 0) (fun i => hg.2.1 i 1) (fun i => hg.2.1 i 2)
    (hg.2.2.2.1 0 (by decide)) (hg.2.2.2.1 0 (by decide)) hp hk hy hz
  rw [first_column_identity]
  dsimp [axisSpan,rootSpan,x,y,z,H,K] at h ⊢
  nlinarith only [h]

theorem far_center_weighted {g : Grid ℝ} (hg : SortedRootGrid g) :
    g 2 0^2*g 0 1^7*shiftForm g (g 2 2) < 5*axisSpan g*rootSpan g := by
  have s : shiftForm g (g 2 2) < shiftForm g (g 2 0) := by
    unfold shiftForm
    have l := mul_lt_mul_of_pos_right (hg.2.2.1 2 (show (0:Fin 3)<2 by decide)) (minor_pos_real hg)
    linarith only [l]
  have p := mul_pos (pow_pos (hg.2.1 2 0) 2) (pow_pos (hg.2.1 0 1) 7)
  exact (mul_lt_mul_of_pos_left s p).trans_le (first_column_weighted hg)

#print axioms first_column_weighted
#print axioms far_center_weighted

end OMA.SemiMagicCubes.WholeSquareJointInterpolation
