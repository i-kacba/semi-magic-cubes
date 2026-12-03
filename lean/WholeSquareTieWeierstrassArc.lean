import WholeSquareTieCosetGeometry
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution

/-! A formal arc at infinity on the actual curve with equation
`y² = x³ + 9`, and its images under the elliptic group law. -/
namespace OMA.SemiMagicCubes.WholeSquareTieWeierstrassArc

open HahnSeries WeierstrassCurve
open ExclusiveDiagonalMW (curve)
open ExclusiveDiagonalReduction (equation_c eqn_c negY_c addX_c addY_c)

abbrev L := LaurentSeries ℂ

local instance : CharZero L where
  cast_injective := by
    intro m n e
    exact Nat.cast_inj.mp ((algebraMap ℂ L).injective (by simpa only [map_natCast] using e))

noncomputable section

local instance : DecidableEq L := Classical.decEq L
local instance : DecidableEq ℂ := Classical.decEq ℂ

abbrev Curve (K : Type*) [Field K] := (curve (9:K)).toAffine

theorem nonsingular {K : Type*} [Field K] [CharZero K] {x y : K}
    (h : y^2=x^3+9) : (Curve K).Nonsingular x y := by
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero _).mp (equation_c h)
  norm_num [Curve, curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- No terms below degree `j`, and the stated coefficient at `j`. -/
def Jet (f : L) (j : ℤ) (c : ℂ) : Prop :=
  (j:WithTop ℤ) ≤ f.orderTop ∧ f.coeff j = c

private theorem Jet.order {f : L} {j : ℤ} {c : ℂ} (h : Jet f j c) (hn : c≠0) :
    f.orderTop = (j:WithTop ℤ) :=
  le_antisymm (orderTop_le_of_coeff_ne_zero (h.2.symm ▸ hn)) h.1

private theorem Jet.ne_zero {f : L} {j : ℤ} {c : ℂ} (h : Jet f j c) (hn : c≠0) : f≠0 := by
  intro z
  simpa [z] using h.2.trans_ne hn

private theorem Jet.lower {f : L} {j k : ℤ} {c : ℂ} (h : Jet f j c) (lt : k<j) :
    Jet f k 0 :=
  ⟨(WithTop.coe_le_coe.mpr lt.le).trans h.1,
    coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr lt).trans_le h.1)⟩

private theorem Jet.add {f g : L} {j : ℤ} {a b : ℂ} (hf : Jet f j a) (hg : Jet g j b) :
    Jet (f+g) j (a+b) :=
  ⟨(le_min hf.1 hg.1).trans min_orderTop_le_orderTop_add, by rw [coeff_add,hf.2,hg.2]⟩

private theorem Jet.neg {f : L} {j : ℤ} {a : ℂ} (hf : Jet f j a) : Jet (-f) j (-a) :=
  ⟨by simpa [orderTop_neg] using hf.1, by rw [coeff_neg,hf.2]⟩

private theorem Jet.sub {f g : L} {j : ℤ} {a b : ℂ} (hf : Jet f j a) (hg : Jet g j b) :
    Jet (f-g) j (a-b) := by simpa [sub_eq_add_neg] using hf.add hg.neg

private theorem Jet.mul {f g : L} {j k : ℤ} {a b : ℂ} (hf : Jet f j a) (hg : Jet g k b) :
    Jet (f*g) (j+k) (a*b) := by
  refine ⟨by rw [WithTop.coe_add,orderTop_mul]; exact add_le_add hf.1 hg.1,?_⟩
  classical
  rw [coeff_mul,← hf.2,← hg.2]
  apply Finset.sum_eq_single (j,k)
  · intro ij hij neq
    rcases ij with ⟨i,l⟩
    simp only [Finset.mem_antidiagonal, mem_support] at hij
    obtain ⟨hi,hl,e⟩ := hij
    have a' : j ≤ i := WithTop.coe_le_coe.mp (hf.1.trans (orderTop_le_of_coeff_ne_zero hi))
    have b' : k ≤ l := WithTop.coe_le_coe.mp (hg.1.trans (orderTop_le_of_coeff_ne_zero hl))
    exact (neq (Prod.ext (by omega) (by omega))).elim
  · intro missing
    by_contra nz
    apply missing
    simpa [Finset.mem_antidiagonal,mem_support,mul_ne_zero_iff] using nz

private theorem Jet.div {f g : L} {j k : ℤ} {a b : ℂ} (hf : Jet f j a) (hg : Jet g k b)
    (hb : b≠0) : Jet (f/g) (j-k) (a/b) := by
  have hg0 := hg.ne_zero hb
  have prod : g*(f/g)=f := by field_simp [hg0]
  have ord : ((j-k:ℤ):WithTop ℤ) ≤ (f/g).orderTop := by
    have addOrd := congrArg orderTop prod
    rw [orderTop_mul,hg.order hb] at addOrd
    have le : (k:WithTop ℤ)+((j-k:ℤ):WithTop ℤ) ≤ (k:WithTop ℤ)+(f/g).orderTop := by
      rw [← WithTop.coe_add,show k+(j-k)=j by omega,addOrd]
      exact hf.1
    exact WithTop.add_le_add_iff_left WithTop.coe_ne_top |>.mp le
  refine ⟨ord, (eq_div_iff hb).mpr ?_⟩
  have h := (hg.mul (show Jet (f/g) (j-k) ((f/g).coeff (j-k)) from ⟨ord,rfl⟩)).2
  rw [prod,show k+(j-k)=j by omega,hf.2,mul_comm] at h
  exact h.symm

private theorem jet_single (j : ℤ) (a : ℂ) : Jet (single j a) j a :=
  ⟨orderTop_single_le,coeff_single_same _ _⟩

private theorem jet_const (a : ℂ) : Jet (C a : L) 0 a := by
  simpa only [C_apply] using jet_single 0 a

private theorem jet_one : Jet (1:L) 0 1 := by simpa only [map_one] using jet_const 1

private theorem jet_two : Jet (2:L) 0 2 := by simpa only [map_ofNat] using jet_const 2

private theorem jet_three : Jet (3:L) 0 3 := by simpa only [map_ofNat] using jet_const 3

private noncomputable def sqrtSeries : PowerSeries ℂ :=
  (PowerSeries.binomialSeries ℂ (1/2:ℚ)).subst
    (PowerSeries.C (9:ℂ) * PowerSeries.X^6)

private theorem sqrtSeries_sq : sqrtSeries^2=1+PowerSeries.C (9:ℂ)*PowerSeries.X^6 := by
  let d : PowerSeries ℂ := PowerSeries.C (9:ℂ)*PowerSeries.X^6
  have hd : PowerSeries.HasSubst d := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [d])
  have raw : (PowerSeries.binomialSeries ℂ (1/2:ℚ))^2=1+PowerSeries.X := by
    rw [pow_two,← PowerSeries.binomialSeries_add,show (1/2:ℚ)+1/2=(1:ℕ) by norm_num,
      PowerSeries.binomialSeries_nat,pow_one]
  change ((PowerSeries.binomialSeries ℂ (1/2:ℚ)).subst d)^2=1+d
  rw [← PowerSeries.subst_pow hd,raw,PowerSeries.subst_add hd,PowerSeries.subst_X hd]
  rw [← PowerSeries.coe_substAlgHom hd,map_one]

private theorem sqrtSeries_at_zero : PowerSeries.constantCoeff sqrtSeries=1 := by
  let d : PowerSeries ℂ := PowerSeries.C (9:ℂ)*PowerSeries.X^6
  have hd0 : PowerSeries.constantCoeff d=0 := by simp [d]
  have hd := PowerSeries.HasSubst.of_constantCoeff_zero' hd0
  change MvPowerSeries.constantCoeff ((PowerSeries.binomialSeries ℂ (1/2:ℚ)).subst d)=1
  rw [PowerSeries.constantCoeff_subst hd,finsum_eq_single _ 0]
  · simp
  · intro j jn
    change _ • PowerSeries.constantCoeff (d^j)=0
    rw [map_pow,hd0,zero_pow jn,smul_zero]

private noncomputable def sqrtL : L := HahnSeries.ofPowerSeries ℤ ℂ sqrtSeries

private theorem sqrtL_jet : Jet sqrtL 0 1 := by
  refine ⟨le_orderTop_iff_forall.mpr ?_,?_⟩
  · intro j hj
    rw [sqrtL,HahnSeries.ofPowerSeries_apply,embDomain_of_notMem_range]
    rintro ⟨k,hk⟩
    change (k:ℤ)=j at hk
    have lt := WithTop.coe_lt_coe.mp hj
    omega
  · change sqrtL.coeff ((0:ℕ):ℤ)=1
    rw [sqrtL,ofPowerSeries_apply_coeff,PowerSeries.coeff_zero_eq_constantCoeff,sqrtSeries_at_zero]

private theorem sqrtL_sq : sqrtL^2=1+C 9*(single (6:ℤ) (1:ℂ)) := by
  rw [sqrtL,←map_pow,sqrtSeries_sq,map_add,map_one,map_mul,HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X_pow]
  norm_num

noncomputable def arcX : L := single (-2:ℤ) 1
noncomputable def arcY : L := -(single (-3:ℤ) (1:ℂ)*sqrtL)

theorem arcEquation : arcY^2=arcX^3+9 := by
  rw [arcY,show (-(single (-3:ℤ) (1:ℂ)*sqrtL))^2=(single (-3:ℤ) (1:ℂ)*sqrtL)^2 by ring,
    mul_pow,sqrtL_sq,mul_add,mul_one,arcX,
    single_pow,single_pow,show ((2:ℕ) • (-3:ℤ))=(-6:ℤ) by decide,
    show ((3:ℕ) • (-2:ℤ))=(-6:ℤ) by decide]
  simp only [one_pow]
  rw [← mul_assoc,HahnSeries.C_apply,single_mul_single,single_mul_single]
  norm_num [← HahnSeries.C_apply]
  exact map_ofNat _ _

noncomputable def identityArc : (Curve L).Point :=
  .some arcX arcY (nonsingular arcEquation)

private theorem arcX_jet : Jet arcX (-2) 1 := jet_single _ _

private theorem arcY_jet : Jet arcY (-3) (-1) := by
  simpa [arcY] using ((jet_single (-3) 1).mul sqrtL_jet).neg

/-- Leading affine coordinates of an actual point over the Laurent field.
The sign in the ordinate normalizes `dX/(2Y)` to `dt` at the origin. -/
def NearOrigin (P : (Curve L).Point) (a : ℂ) : Prop :=
  ∃ (x y : L) (h : (Curve L).Nonsingular x y),
    P = .some x y h ∧ Jet x (-2) (1/a^2) ∧ Jet y (-3) (-1/a^3)

theorem identityArc_near : NearOrigin identityArc 1 := by
  exact ⟨arcX,arcY,nonsingular arcEquation,rfl,by simpa using arcX_jet,by simpa using arcY_jet⟩

private theorem affine_secant {x y u v : L} {h : (Curve L).Nonsingular x y}
    {k : (Curve L).Nonsingular u v} (apart : x≠u) :
    let s := (y-v)/(x-u)
    let z := s^2-x-u
    ∃ e : (Curve L).Nonsingular z (s*(x-z)-y),
      Affine.Point.some x y h + Affine.Point.some u v k = .some z (s*(x-z)-y) e := by
  have add := Affine.Point.add_of_X_ne (h₁:=h) (h₂:=k) apart
  let s := (y-v)/(x-u)
  let z := s^2-x-u
  have nz := Affine.nonsingular_add h k (fun hxy => apart hxy.1)
  have hx : (Curve L).addX x u ((Curve L).slope x u y v)=z := by
    rw [Affine.slope_of_X_ne apart,addX_c]
  have hy : (Curve L).addY x u y ((Curve L).slope x u y v)=s*(x-z)-y := by
    rw [Affine.slope_of_X_ne apart,addY_c]
    dsimp [s,z]
    ring
  refine ⟨by simpa only [hx,hy] using nz,add.trans ?_⟩
  rw [Affine.Point.some.injEq]
  exact ⟨hx,hy⟩

private theorem affine_tangent {x y : L} {h : (Curve L).Nonsingular x y} (yn : y≠0) :
    let s := 3*x^2/(2*y)
    let z := s^2-x-x
    ∃ e : (Curve L).Nonsingular z (s*(x-z)-y),
      Affine.Point.some x y h + Affine.Point.some x y h = .some z (s*(x-z)-y) e := by
  have apart : y≠(Curve L).negY x y := by
    rw [negY_c]
    intro eq
    exact yn (by linear_combination eq / 2)
  have add := Affine.Point.add_self_of_Y_ne (h₁:=h) apart
  have slope : (Curve L).slope x x y y=3*x^2/(2*y) := by
    rw [Affine.slope_of_Y_ne rfl apart,negY_c]
    simp only [ExclusiveDiagonalMW.curve_a₁,ExclusiveDiagonalMW.curve_a₂,
      ExclusiveDiagonalMW.curve_a₄,mul_zero,zero_mul,add_zero,sub_zero]
    rw [show y- -y=2*y by ring]
  let s := 3*x^2/(2*y)
  let z := s^2-x-x
  have nz := Affine.nonsingular_add h h (fun hxy => apart hxy.2)
  have hx : (Curve L).addX x x ((Curve L).slope x x y y)=z := by
    rw [slope,addX_c]
  have hy : (Curve L).addY x x y ((Curve L).slope x x y y)=s*(x-z)-y := by
    rw [slope,addY_c]
    dsimp [s,z]
    ring
  refine ⟨by simpa only [hx,hy] using nz,add.trans ?_⟩
  rw [Affine.Point.some.injEq]
  exact ⟨hx,hy⟩

private theorem twiceArc_near : NearOrigin (identityArc+identityArc) 2 := by
  obtain ⟨e,eq⟩ := affine_tangent (h:=nonsingular arcEquation) (arcY_jet.ne_zero (by norm_num))
  let s := 3*arcX^2/(2*arcY)
  have sJet : Jet s (-1) (-3/2) := by
    have sq : Jet (arcX^2) (-4) 1 := by simpa [pow_two] using arcX_jet.mul arcX_jet
    have dn : Jet (2*arcY) (-3) (-2) := by simpa using jet_two.mul arcY_jet
    have nm : Jet (3*arcX^2) (-4) 3 := by simpa using jet_three.mul sq
    convert nm.div dn (by norm_num) using 1 <;> norm_num [s]
  let z := s^2-arcX-arcX
  have zs : Jet z (-2) (1/(2:ℂ)^2) := by
    have sq : Jet (s^2) (-2) ((-3/2:ℂ)*(-3/2)) := by simpa [pow_two] using sJet.mul sJet
    convert (sq.sub arcX_jet).sub arcX_jet using 1; norm_num [z]
  have ys : Jet (s*(arcX-z)-arcY) (-3) (-1/(2:ℂ)^3) := by
    convert (sJet.mul (arcX_jet.sub zs)).sub arcY_jet using 1 <;> norm_num
  exact ⟨z,s*(arcX-z)-arcY,e,eq,zs,ys⟩

private theorem near_step {P : (Curve L).Point} {k : ℕ} (hk : 2≤k)
    (hP : NearOrigin P (k:ℂ)) : NearOrigin (P+identityArc) ((k+1:ℕ):ℂ) := by
  obtain ⟨x,y,h,rfl,jx,jy⟩ := hP
  let a : ℂ := k
  have a0 : a≠0 := by
    dsimp [a]
    exact_mod_cast (show k≠0 by omega)
  have a1 : a-1≠0 := by
    apply sub_ne_zero.mpr
    dsimp [a]
    exact_mod_cast (show k≠1 by omega)
  have ap : a+1≠0 := by
    change (k:ℂ)+1≠0
    rw [← Nat.cast_one,← Nat.cast_add]
    exact_mod_cast Nat.succ_ne_zero k
  have dn : 1/a^2-1≠0 := by
    intro zero
    have q : a^2=1 := by
      field_simp [a0] at zero
      linear_combination -zero
    have v : (a-1)*(a+1)=0 := by linear_combination q
    exact mul_ne_zero a1 ap v
  have apart : x≠arcX := (jx.sub arcX_jet).ne_zero dn |> sub_ne_zero.mp
  obtain ⟨e,eq⟩ := affine_secant (h:=h) (k:=nonsingular arcEquation) apart
  let s := (y-arcY)/(x-arcX)
  let c : ℂ := -(a^2+a+1)/(a*(a+1))
  have ce : (-1/a^3-(-1))/(1/a^2-1)=c := by
    have d : 1-a^2≠0 := by
      intro z
      apply dn
      field_simp [a0]
      simpa only [mul_zero] using z
    dsimp [c]
    field_simp [a0,a1,ap,dn,d]
    ring
  have sj : Jet s (-1) c := by
    rw [←ce]
    exact (jy.sub arcY_jet).div (jx.sub arcX_jet) dn
  let z := s^2-x-arcX
  have zj : Jet z (-2) (1/(a+1)^2) := by
    have ss : Jet (s^2) (-2) (c*c) := by simpa [pow_two] using sj.mul sj
    have cz : c*c-1/a^2-1=1/(a+1)^2 := by
      dsimp [c]
      field_simp [a0,ap]
      ring
    rw [←cz]
    exact (ss.sub jx).sub arcX_jet
  have yj : Jet (s*(x-z)-y) (-3) (-1/(a+1)^3) := by
    have cy : c*(1/a^2-1/(a+1)^2)-(-1/a^3) = -1/(a+1)^3 := by
      dsimp [c]
      field_simp [a0,ap]
      ring
    rw [←cy]
    exact (sj.mul (jx.sub zj)).sub jy
  refine ⟨z,s*(x-z)-y,e,eq,?_,?_⟩
  · simpa [a] using zj
  · simpa [a] using yj

theorem identityArc_nsmul {k : ℕ} (hk : 0<k) : NearOrigin (k • identityArc) (k:ℂ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases zero : k=0
    · subst k
      simpa only [zero_add,one_nsmul,Nat.cast_one] using identityArc_near
    by_cases one : k=1
    · subst k
      simpa [two_nsmul] using twiceArc_near
    rw [succ_nsmul]
    exact near_step (by omega) (ih (by omega))

private theorem NearOrigin.neg {P : (Curve L).Point} {a : ℂ} (h : NearOrigin P a) :
    NearOrigin (-P) (-a) := by
  obtain ⟨x,y,e,rfl,hx,hy⟩ := h
  rw [Affine.Point.neg_some]
  refine ⟨x,-y,?_,?_,?_,?_⟩
  · exact nonsingular (by rw [show (-y)^2=y^2 by ring]; exact eqn_c e.1)
  · simp
  · simpa [neg_sq] using hx
  · rw [show (-a)^3=-(a^3) by ring,div_neg]
    exact hy.neg

theorem identityArc_zsmul {n : ℤ} (hn : n≠0) : NearOrigin (n • identityArc) (n:ℂ) := by
  have h : NearOrigin ((n.natAbs:ℤ) • identityArc) ((n.natAbs:ℤ):ℂ) := by
    simpa only [natCast_zsmul,Int.cast_natCast] using
      identityArc_nsmul (k:=n.natAbs) (Int.natAbs_pos.mpr hn)
  rw [Int.natCast_natAbs] at h
  by_cases neg : n<0
  · have eq : (-n) • identityArc=-(n • identityArc) := neg_zsmul identityArc n
    rw [abs_of_neg neg,eq,Int.cast_neg] at h
    simpa using h.neg
  · simpa [abs_of_nonneg (by omega : 0≤n)] using h

def ordinate : (Curve L).Point → L
  | .zero => 0
  | .some _ y _ => y

/-- An actual Laurent point in the origin chart gives the four local
conditions used by the `atInfinity` field. -/
theorem origin_chart {P : (Curve L).Point} {a : ℂ} (an : a≠0) (h : NearOrigin P a) :
    ∃ u v : L, u.orderTop=((1:ℤ):WithTop ℤ) ∧ u.coeff 1 = -a ∧ 0 < v.orderTop ∧
      v*(1-C 9*v^2)=u^3 ∧ ordinate P=1/v := by
  obtain ⟨x,y,e,rfl,jx,jy⟩ := h
  have cy : -1/a^3≠0 := div_ne_zero (by norm_num) (pow_ne_zero _ an)
  have yn := jy.ne_zero cy
  have ju : Jet (x/y) 1 (-a) := by
    have c : (1/a^2)/(-1/a^3) = -a := by field_simp [an]
    rw [← c]
    exact jx.div jy cy
  have jv : Jet (1/y) 3 (-a^3) := by
    have c : 1/(-1/a^3) = -a^3 := by field_simp [an]
    rw [← c]
    exact jet_one.div jy cy
  refine ⟨x/y,1/y,ju.order (neg_ne_zero.mpr an),ju.2,?_,?_,?_⟩
  · rw [jv.order (neg_ne_zero.mpr (pow_ne_zero _ an))]
    decide
  · rw [show (C 9:L)=9 by rw [map_ofNat]]
    field_simp [yn]
    linear_combination eqn_c e.1
  · simp [ordinate]

theorem identityArc_infinity_chart {n : ℤ} (hn : n≠0) :
    ∃ u v : L, u.orderTop=((1:ℤ):WithTop ℤ) ∧ u.coeff 1 = -(n:ℂ) ∧ 0 < v.orderTop ∧
      v*(1-C 9*v^2)=u^3 ∧ ordinate (n • identityArc)=1/v :=
  origin_chart (by exact_mod_cast hn) (identityArc_zsmul hn)

theorem baseChange_curve (K F : Type*) [Field K] [Field F] [Algebra K F] :
    (Curve K).baseChange F = Curve F := by
  change (curve (9:K)).map (algebraMap K F) = curve (9:F)
  simp [curve,WeierstrassCurve.map]
  exact map_ofNat _ _

def transportPoint {F : Type*} [Field F] [DecidableEq F]
    {V W : Affine F} (h : V=W) : V.Point ≃+ W.Point := by
  subst W
  exact AddEquiv.refl _

theorem transportPoint_some {F : Type*} [Field F] [DecidableEq F]
    {V W : Affine F} (h : V=W) {x y : F} (e : V.Nonsingular x y) :
    transportPoint h (.some x y e) = .some x y (h ▸ e) := by
  subst W
  rfl

/-- Inclusion of the actual complex points into the Laurent field, using
Mathlib's base-change homomorphism of elliptic groups. -/
noncomputable def constantPoint : (Curve ℂ).Point →+ (Curve L).Point := by
  letI tower := IsScalarTower.of_algebraMap_eq (R:=ℂ) (S:=ℂ) (A:=L)
    (fun r => by rw [Algebra.algebraMap_self]; rfl)
  let f := Affine.Point.map (W':=Curve ℂ) (Algebra.ofId ℂ L)
  exact (transportPoint (baseChange_curve ℂ L)).toAddMonoidHom.comp
    (f.comp (transportPoint (baseChange_curve ℂ ℂ).symm).toAddMonoidHom)

theorem constantPoint_affine {a b : ℂ} (e : (Curve ℂ).Nonsingular a b) :
    ∃ h : (Curve L).Nonsingular (C a) (C b),
      constantPoint (.some a b e)=.some (C a) (C b) h := by
  unfold constantPoint
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,transportPoint_some,
    Affine.Point.map_some,Algebra.ofId_apply,LaurentSeries.algebraMap_apply]
  have eq := congrArg (C : ℂ →+* L) (eqn_c e.1)
  exact ⟨nonsingular (by simpa only [map_pow,map_add,map_ofNat] using eq),True.intro⟩

noncomputable def arcAt (X : (Curve ℂ).Point) : (Curve L).Point :=
  constantPoint X + identityArc

theorem arc_line (n : ℤ) (R X : (Curve ℂ).Point) :
    n • arcAt X + constantPoint R = constantPoint (n • X+R)+n • identityArc := by
  have eq : n • (constantPoint X+identityArc)=n • constantPoint X+n • identityArc :=
    zsmul_add (constantPoint X) identityArc n
  rw [arcAt,eq,map_add,map_zsmul]
  abel

/-- The sign and coefficient of `X/Y` are computed after the actual group
pullback by `[n]` and translation, even for negative multipliers. -/
theorem line_infinity_chart {n : ℤ} {R X : (Curve ℂ).Point} (hn : n≠0)
    (hit : n • X+R=0) :
    ∃ u v : L, u.orderTop=((1:ℤ):WithTop ℤ) ∧ u.coeff 1 = -(n:ℂ) ∧ 0 < v.orderTop ∧
      v*(1-C 9*v^2)=u^3 ∧ ordinate (n • arcAt X+constantPoint R)=1/v := by
  have eq (P : (Curve L).Point) : 0+P=P := by cases P <;> rfl
  rw [arc_line,hit,map_zero,eq]
  exact identityArc_infinity_chart hn

private theorem jet_const_pow (a : ℂ) (n : ℕ) :
    Jet ((C a:L)^n) 0 (a^n) := by rw [← map_pow]; exact jet_const _

/-- The first affine coefficients after translation by any finite complex
point. The ordinate stays in the regular ring even when its constant term
vanishes. -/
theorem translate_near_affine {Q : (Curve L).Point} {η a b : ℂ}
    (η0 : η≠0) (hQ : NearOrigin Q η)
    (e : (Curve L).Nonsingular (C a) (C b)) :
    ∃ (x' y' : L) (e' : (Curve L).Nonsingular x' y'),
      Affine.Point.some (C a) (C b) e+Q=.some x' y' e' ∧
      Jet x' 0 a ∧ Jet (x'-C a) 1 (2*b*η) ∧ Jet y' 0 b := by
  obtain ⟨x,y,h,rfl,jx,jy⟩ := hQ
  let d : L := C a-x
  let r : L := C b-y
  have dj : Jet d (-2) (-1/η^2) := by
    convert ((jet_const a).lower (by decide : (-2:ℤ)<0)).sub jx using 1; ring
  have rj : Jet r (-3) (1/η^3) := by
    convert ((jet_const b).lower (by decide : (-3:ℤ)<0)).sub jy using 1; ring
  have dc : -1/η^2≠0 := div_ne_zero (by norm_num) (pow_ne_zero _ η0)
  have d0 : d≠0 := dj.ne_zero dc
  have apart : (C a:L)≠x := sub_ne_zero.mp d0
  obtain ⟨er,add⟩ := affine_secant (h:=e) (k:=h) apart
  let s := r/d
  let z := s^2-C a-x
  have sj : Jet s (-1) (-1/η) := by
    have c : (1/η^3)/(-1/η^2)=-1/η := by field_simp [η0]
    rw [←c]
    exact rj.div dj dc
  have id : (z-C a)*d^2=3*(C a)^2*x-2*C b*y+(18-(C a)^3) := by
    calc
      _ = r^2-(2*C a+x)*d^2 := by
        dsimp [z,s]
        field_simp [d0]
        ring
      _ = _ := by
        dsimp [r,d]
        linear_combination eqn_c h.1 + eqn_c e.1
  have jz : Jet (z-C a) 1 (2*b*η) := by
    have first : Jet (3*(C a)^2*x) (-2) (3*a^2*(1/η^2)) := by
      simpa using (jet_three.mul (jet_const_pow a 2)).mul jx
    have middle : Jet (2*C b*y) (-3) (2*b*(-1/η^3)) := by
      simpa using (jet_two.mul (jet_const b)).mul jy
    have last : Jet (18-(C a)^3) 0 (18-a^3) := by
      have c : Jet (18:L) 0 18 := by simpa only [map_ofNat] using jet_const 18
      exact c.sub (jet_const_pow a 3)
    have k := ((first.lower (by decide : (-3:ℤ)< -2)).sub middle).add
      (last.lower (by decide : (-3:ℤ)<0))
    have denom : Jet (d^2) (-4) ((-1/η^2)*(-1/η^2)) := by
      simpa [pow_two] using dj.mul dj
    have c : (0-2*b*(-1/η^3)+0)/((-1/η^2)*(-1/η^2))=2*b*η := by
      field_simp [η0]; ring
    rw [(eq_div_iff (pow_ne_zero _ d0)).mpr id,←c]
    exact k.div denom (mul_ne_zero dc dc)
  have jz0 : Jet z 0 a := by
    have h' := (jz.lower (by decide : (0:ℤ)<1)).add (jet_const a)
    simpa only [sub_add_cancel,zero_add] using h'
  have jy0 : Jet (s*(C a-z)-C b) 0 b := by
    have opp : Jet ((C a:L)-z) 1 (-(2*b*η)) := by
      simpa only [neg_sub] using jz.neg
    have c : (-1/η)*(-(2*b*η))-b=b := by field_simp [η0]; ring
    have j := (sj.mul opp).sub (jet_const b)
    simpa only [c,show (-1:ℤ)+1=0 by decide] using j
  exact ⟨z,s*(C a-z)-C b,er,add,jz0,jz,jy0⟩

theorem line_affine_jets {n : ℤ} {R X : (Curve ℂ).Point} {a b : ℂ}
    (hn : n≠0) (e : (Curve L).Nonsingular (C a) (C b))
    (hit : constantPoint (n • X+R) = .some (C a) (C b) e) :
    ∃ (x y : L) (p : (Curve L).Nonsingular x y),
      n • arcAt X+constantPoint R=.some x y p ∧
      Jet x 0 a ∧ Jet (x-C a) 1 (2*b*(n:ℂ)) ∧ Jet y 0 b := by
  rw [arc_line,hit]
  exact translate_near_affine (by exact_mod_cast hn) (identityArc_zsmul hn) e

private noncomputable def regularSeries (f : L) : PowerSeries ℂ :=
  PowerSeries.mk fun j => f.coeff j

private theorem regularSeries_image {f : L} (h : 0≤f.orderTop) :
    HahnSeries.ofPowerSeries ℤ ℂ (regularSeries f)=f := by
  ext j
  cases j with
  | ofNat k =>
    change (HahnSeries.ofPowerSeries ℤ ℂ (regularSeries f)).coeff ((k:ℕ):ℤ)=_
    rw [ofPowerSeries_apply_coeff,regularSeries,PowerSeries.coeff_mk]
    rfl
  | negSucc k =>
    rw [HahnSeries.ofPowerSeries_apply,embDomain_of_notMem_range]
    · symm
      apply coeff_eq_zero_of_lt_orderTop
      exact (WithTop.coe_lt_coe.mpr (show Int.negSucc k < 0 by omega)).trans_le h
    · rintro ⟨n,hn⟩
      change (n:ℤ)=Int.negSucc k at hn
      omega

theorem line_affine_series {n : ℤ} {R X : (Curve ℂ).Point} {a b : ℂ}
    (hn : n≠0) (e : (Curve L).Nonsingular (C a) (C b))
    (hit : constantPoint (n • X+R) = .some (C a) (C b) e) :
    ∃ x v : PowerSeries ℂ,
      ordinate (n • arcAt X+constantPoint R)=HahnSeries.ofPowerSeries ℤ ℂ v ∧
      PowerSeries.constantCoeff x=a ∧ PowerSeries.coeff 1 x=2*b*(n:ℂ) ∧
      PowerSeries.constantCoeff v=b ∧ v^2=x^3+9 := by
  obtain ⟨x,y,h,r,hx,hx',hy⟩ := line_affine_jets hn e hit
  have xc : x.coeff 1=2*b*(n:ℂ) := by
    have c := hx'.2
    rw [coeff_sub,C_apply,coeff_single_of_ne (by decide : (1:ℤ)≠0),sub_zero] at c
    exact c
  refine ⟨regularSeries x,regularSeries y,?_,?_,?_,?_,?_⟩
  · rw [r,regularSeries_image hy.1]
    rfl
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff,regularSeries,PowerSeries.coeff_mk]
    exact hx.2
  · rw [regularSeries,PowerSeries.coeff_mk]
    exact xc
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff,regularSeries,PowerSeries.coeff_mk]
    exact hy.2
  · apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
    rw [map_pow,map_add,map_pow,regularSeries_image hx.1,regularSeries_image hy.1,map_ofNat]
    exact eqn_c h.1

theorem line_affine_at_source {n : ℤ} {R X : (Curve ℂ).Point} {a b : ℂ}
    (hn : n≠0) (e : (Curve ℂ).Nonsingular a b) (hit : n • X+R = .some a b e) :
    ∃ x v : PowerSeries ℂ,
      ordinate (n • arcAt X+constantPoint R)=HahnSeries.ofPowerSeries ℤ ℂ v ∧
      PowerSeries.constantCoeff x=a ∧ PowerSeries.coeff 1 x=2*b*(n:ℂ) ∧
      PowerSeries.constantCoeff v=b ∧ v^2=x^3+9 := by
  obtain ⟨f,h⟩ := constantPoint_affine e
  exact line_affine_series hn f (by rwa [hit])

theorem line_away_at_source {n : ℤ} {R X : (Curve ℂ).Point} {a b : ℂ}
    (hn : n≠0) (e : (Curve ℂ).Nonsingular a b) (hit : n • X+R = .some a b e)
    (bn : b≠6) :
    let y := ordinate (n • arcAt X+constantPoint R)
    0≤y.orderTop ∧ y.coeff 0≠6 := by
  obtain ⟨f,h⟩ := constantPoint_affine e
  obtain ⟨_,_,_,hc,_,_,hy⟩ := line_affine_jets hn f (by rwa [hit])
  simpa only [hc,ordinate,hy.2,WithTop.coe_zero] using And.intro hy.1 bn

theorem pole_abscissae {a ζ : ℂ} (root : ζ^2+ζ+1=0) (eq : (6:ℂ)^2=a^3+9) :
    ∃ i : Fin 3, a=3*ζ^(i:ℕ) := by
  have cube : ζ^3=1 := by linear_combination (ζ-1)*root
  have quad : (a-3*ζ)*(a-3*ζ^2)=a^2+3*a+9 := by
    linear_combination -3*a*root+9*cube
  have prod : (a-3)*((a-3*ζ)*(a-3*ζ^2))=0 := by
    rw [quad]
    linear_combination -eq
  rcases mul_eq_zero.mp prod with one|rest
  · exact ⟨0,by simpa using sub_eq_zero.mp one⟩
  · rcases mul_eq_zero.mp rest with two|three
    · exact ⟨1,by simpa using sub_eq_zero.mp two⟩
    · exact ⟨2,by simpa using sub_eq_zero.mp three⟩

/-- At an affine target of ordinate six, the full regular series satisfy
the coefficient and curve equations underlying the `atPole` field. -/
theorem line_pole_series {n : ℤ} {R X : (Curve ℂ).Point} {a ζ : ℂ}
    (hn : n≠0) (root : ζ^2+ζ+1=0) (e : (Curve L).Nonsingular (C a) (C 6))
    (hit : constantPoint (n • X+R) = .some (C a) (C 6) e) :
    ∃ (i : Fin 3) (x v : PowerSeries ℂ),
      ordinate (n • arcAt X+constantPoint R)=HahnSeries.ofPowerSeries ℤ ℂ v ∧
      PowerSeries.constantCoeff x=3*ζ^(i:ℕ) ∧ PowerSeries.coeff 1 x=12*(n:ℂ) ∧
      PowerSeries.constantCoeff v=6 ∧ v^2=x^3+9 := by
  have p := eqn_c e.1
  have eq : (6:ℂ)^2=a^3+9 := by
    apply (algebraMap ℂ L).injective
    simpa only [map_pow,map_add,map_ofNat,LaurentSeries.algebraMap_apply] using p
  obtain ⟨i,ai⟩ := pole_abscissae root eq
  obtain ⟨x,v,eqv,x0,x1,v0,h⟩ := line_affine_series hn e hit
  exact ⟨i,x,v,eqv,x0.trans ai,by rw [x1]; norm_num,v0,h⟩

end
end OMA.SemiMagicCubes.WholeSquareTieWeierstrassArc

open OMA.SemiMagicCubes.WholeSquareTieWeierstrassArc
#print axioms arcEquation
#print axioms identityArc_near
#print axioms identityArc_nsmul
#print axioms identityArc_zsmul
#print axioms origin_chart
#print axioms identityArc_infinity_chart
#print axioms constantPoint_affine
#print axioms arc_line
#print axioms line_infinity_chart
#print axioms translate_near_affine
#print axioms line_affine_jets
#print axioms line_affine_series
#print axioms line_affine_at_source
#print axioms line_away_at_source
#print axioms pole_abscissae
#print axioms line_pole_series
