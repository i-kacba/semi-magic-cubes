import WholeSquareTieWeierstrassArc

/-! Evaluate the common function field of `Y² = X³ + 9` on its group arcs. -/
namespace OMA.SemiMagicCubes.WholeSquareTieWeierstrassEvaluation

open WholeSquareTieWeierstrassArc
open WeierstrassCurve
open ExclusiveDiagonalReduction (eqn_c)
open Polynomial

noncomputable section

private theorem complex_extension_charZero (F : Type*) [Field F] [Algebra ℂ F] : CharZero F where
  cast_injective := by
    intro m n e
    exact Nat.cast_inj.mp ((algebraMap ℂ F).injective (by simpa only [map_natCast] using e))

local instance : CharZero L := complex_extension_charZero L

local instance : DecidableEq L := Classical.decEq L
local instance : DecidableEq ℂ := Classical.decEq ℂ

abbrev A := (Curve ℂ).Point
abbrev Coord := (Curve ℂ).CoordinateRing
abbrev K := (Curve ℂ).FunctionField

local instance : DecidableEq K := Classical.decEq K
local instance : CharZero K := complex_extension_charZero K

/-- Naturality of the short model via the existing base-change map. -/
noncomputable def mapPoint {F G : Type*} [Field F] [Field G] [Algebra ℂ F] [Algebra ℂ G]
    [DecidableEq F] [DecidableEq G] (f : F →ₐ[ℂ] G) :
    (Curve F).Point →+ (Curve G).Point := by
  letI source := IsScalarTower.of_algebraMap_eq (R:=ℂ) (S:=ℂ) (A:=F)
    (fun r => by rw [Algebra.algebraMap_self]; rfl)
  letI target := IsScalarTower.of_algebraMap_eq (R:=ℂ) (S:=ℂ) (A:=G)
    (fun r => by rw [Algebra.algebraMap_self]; rfl)
  let g := Affine.Point.map (W':=Curve ℂ) f
  exact (transportPoint (baseChange_curve ℂ G)).toAddMonoidHom.comp
    (g.comp (transportPoint (baseChange_curve ℂ F).symm).toAddMonoidHom)

theorem mapPoint_affine {F G : Type*} [Field F] [Field G] [Algebra ℂ F] [Algebra ℂ G]
    [DecidableEq F] [DecidableEq G] (f : F →ₐ[ℂ] G)
    {x y : F} (e : (Curve F).Nonsingular x y) :
    ∃ h : (Curve G).Nonsingular (f x) (f y), mapPoint f (.some x y e)=.some (f x) (f y) h := by
  unfold mapPoint
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,transportPoint_some,
    Affine.Point.map_some]
  let _ : CharZero G := complex_extension_charZero G
  have eq := congrArg f (eqn_c e.1)
  exact ⟨nonsingular (by simpa only [map_pow,map_add,map_ofNat] using eq),True.intro⟩

def pointX {F : Type*} [Field F] : (Curve F).Point → F
  | .zero => 0
  | .some x _ _ => x

def pointY {F : Type*} [Field F] : (Curve F).Point → F
  | .zero => 0
  | .some _ y _ => y

theorem mapPoint_y {F G : Type*} [Field F] [Field G] [Algebra ℂ F] [Algebra ℂ G]
    [DecidableEq F] [DecidableEq G] (f : F →ₐ[ℂ] G) (P : (Curve F).Point) :
    pointY (mapPoint f P)=f (pointY P) := by
  cases P with
  | zero =>
    change pointY (mapPoint f 0)=f 0
    rw [map_zero,map_zero]
    rfl
  | some x y h =>
    obtain ⟨_,eq⟩ := mapPoint_affine f h
    rw [eq]
    rfl

private theorem short_polynomial :
    (Curve ℂ).polynomial=(X:Polynomial ℂ[X])^2-C (X^3+C (9:ℂ)) := by
  simp [Curve,ExclusiveDiagonalMW.curve,Affine.polynomial]

noncomputable def xRing : Coord := Affine.CoordinateRing.mk (Curve ℂ) (C (X : ℂ[X]))
noncomputable def yRing : Coord := Affine.CoordinateRing.mk (Curve ℂ) (X : Polynomial ℂ[X])

theorem coordinate_equation : yRing^2=xRing^3+9 := by
  have h := AdjoinRoot.mk_self (f:=(Curve ℂ).polynomial)
  simp only [short_polynomial,map_sub,map_pow,map_add,map_ofNat] at h
  exact sub_eq_zero.mp h

noncomputable def ringEval (x y : L) (e : y^2=x^3+9) : Coord →ₐ[ℂ] L :=
  AdjoinRoot.liftAlgHom (Curve ℂ).polynomial (aeval x) y (by
    rw [short_polynomial]
    simp [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,e,map_ofNat])

private theorem ringEval_polynomial (x y : L) (e : y^2=x^3+9) (p : ℂ[X]) :
    ringEval x y e (Affine.CoordinateRing.mk (Curve ℂ) (C p)) = aeval x p := by
  rw [ringEval,Affine.CoordinateRing.mk,AdjoinRoot.liftAlgHom_mk,eval₂_C]
  rfl

theorem ringEval_x (x y : L) (e : y^2=x^3+9) : ringEval x y e xRing=x := by
  rw [xRing,ringEval_polynomial,aeval_X]

theorem ringEval_y (x y : L) (e : y^2=x^3+9) : ringEval x y e yRing=y := by
  rw [ringEval,yRing,Affine.CoordinateRing.mk,AdjoinRoot.liftAlgHom_mk,eval₂_X]

private theorem polynomialEval_injective {x : L} (h : ∀ a : ℂ, x≠HahnSeries.C a) :
    Function.Injective (aeval x : ℂ[X] →ₐ[ℂ] L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p eval
  by_contra nz
  have zero : x ∈ p.rootSet L := mem_rootSet'.mpr
    ⟨(Polynomial.map_ne_zero_iff (algebraMap ℂ L).injective).mpr nz,eval⟩
  have s : (p.map (algebraMap ℂ ℂ)).Splits := IsAlgClosed.splits _
  rw [← s.image_rootSet (Algebra.ofId ℂ L)] at zero
  obtain ⟨a,_,eq⟩ := zero
  exact h a (by simpa only [Algebra.ofId_apply,LaurentSeries.algebraMap_apply] using eq.symm)

/-- Injectivity follows from the quadratic norm. Equality of the two norms'
degrees would equate an even integer with an odd one. -/
theorem ringEval_injective {x y : L} (e : y^2=x^3+9) (h : ∀ a : ℂ, x≠HahnSeries.C a) :
    Function.Injective (ringEval x y e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f z
  obtain ⟨p,q,rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq f
  have eval : aeval x p+aeval x q*y=0 := by
    simp only [Affine.CoordinateRing.smul,map_add,map_mul,mul_one] at z
    change ringEval x y e (Affine.CoordinateRing.mk (Curve ℂ) (C p)) +
      ringEval x y e (Affine.CoordinateRing.mk (Curve ℂ) (C q))*ringEval x y e yRing=0 at z
    simpa only [ringEval_polynomial,ringEval_y] using z
  have eq : p^2=q^2*(X^3+C (9:ℂ)) := by
    apply polynomialEval_injective h
    simp only [map_pow,map_mul,map_add,aeval_X,map_ofNat]
    linear_combination (aeval x p-aeval x q*y)*eval+(aeval x q)^2*e
  have qz : q=0 := by
    by_contra qn
    have t : (X^3+C (9:ℂ) : ℂ[X]) ≠ 0 := by
      intro zt
      have deg := congrArg natDegree zt
      rw [natDegree_X_pow_add_C,natDegree_zero] at deg
      omega
    have d := congrArg natDegree eq
    rw [natDegree_mul (pow_ne_zero _ qn) t,natDegree_pow,natDegree_pow,
      natDegree_X_pow_add_C] at d
    omega
  have pz : p=0 := by
    rw [qz,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at eq
    exact (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp eq
  simp [pz,qz]

noncomputable def evalField (x y : L) (e : y^2=x^3+9) (h : ∀ a : ℂ, x≠HahnSeries.C a) : K →ₐ[ℂ] L :=
  IsFractionRing.liftAlgHom (ringEval_injective e h)

noncomputable def xGeneric : K := algebraMap Coord K xRing
noncomputable def yGeneric : K := algebraMap Coord K yRing

theorem evalField_x (x y : L) (e : y^2=x^3+9) (h : ∀ a : ℂ, x≠HahnSeries.C a) :
    evalField x y e h xGeneric=x := by
  rw [evalField,xGeneric,IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  exact ringEval_x x y e

theorem evalField_y (x y : L) (e : y^2=x^3+9) (h : ∀ a : ℂ, x≠HahnSeries.C a) :
    evalField x y e h yGeneric=y := by
  rw [evalField,yGeneric,IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  exact ringEval_y x y e

theorem generic_equation : yGeneric^2=xGeneric^3+9 := by
  simpa only [map_pow,map_add,map_ofNat,xGeneric,yGeneric] using
    congrArg (algebraMap Coord K) coordinate_equation

noncomputable def genericPoint : (Curve K).Point := .some xGeneric yGeneric (nonsingular generic_equation)

private theorem identityArc_not_constant (X : A) : identityArc≠constantPoint X := by
  cases X with
  | zero =>
    change Affine.Point.some arcX arcY _ ≠ constantPoint 0
    rw [map_zero]
    exact Affine.Point.some_ne_zero _
  | some a b e =>
    obtain ⟨_,eq⟩ := constantPoint_affine e
    rw [eq]
    intro hit
    have x := congrArg pointX hit
    change arcX=HahnSeries.C a at x
    have coeff := congrArg (fun f : L => f.coeff (-2)) x
    rw [arcX,HahnSeries.coeff_single_same,HahnSeries.C_apply,
      HahnSeries.coeff_single_of_ne (by decide : (-2:ℤ)≠0)] at coeff
    exact one_ne_zero coeff

theorem arcAt_not_constant (X T : A) : arcAt X≠constantPoint T := by
  intro eq
  have hit : constantPoint X+identityArc=constantPoint T := eq
  have swap := add_comm identityArc (constantPoint X)
  have h : identityArc=constantPoint T-constantPoint X := by
    exact eq_sub_of_add_eq (swap.trans hit)
  have e : constantPoint (T-X)=constantPoint T-constantPoint X := map_sub constantPoint T X
  exact identityArc_not_constant (T-X) (h.trans e.symm)

structure ArcChart (X : A) where
  x : L
  y : L
  onCurve : (Curve L).Nonsingular x y
  point : arcAt X=.some x y onCurve
  nonconstant : ∀ a : ℂ, x≠HahnSeries.C a

theorem arc_chart (X : A) : Nonempty (ArcChart X) := by
  cases eq : arcAt X with
  | zero =>
    exact (arcAt_not_constant X 0 (eq.trans (map_zero constantPoint).symm)).elim
  | some x y h =>
    refine ⟨⟨x,y,h,eq,?_⟩⟩
    intro a hx
    obtain ⟨b,bEq⟩ := IsAlgClosed.exists_eq_mul_self (a^3+9)
    have bsq : b^2=a^3+9 := by simpa only [pow_two] using bEq.symm
    have ys : y^2=(HahnSeries.C b:L)^2 := by
      rw [← map_pow,bsq,map_add,map_pow,map_ofNat,← hx]
      exact eqn_c h.1
    have f : (y-HahnSeries.C b)*(y+HahnSeries.C b)=0 := by linear_combination ys
    obtain eqy|eqy := mul_eq_zero.mp f
    · have hB := nonsingular bsq
      obtain ⟨_,const⟩ := constantPoint_affine hB
      apply arcAt_not_constant X (.some a b hB)
      rw [eq,const,Affine.Point.some.injEq]
      exact ⟨hx,sub_eq_zero.mp eqy⟩
    · have hB := nonsingular (show (-b)^2=a^3+9 by rw [neg_sq,bsq])
      obtain ⟨_,const⟩ := constantPoint_affine hB
      apply arcAt_not_constant X (.some a (-b) hB)
      rw [eq,const,Affine.Point.some.injEq,map_neg]
      exact ⟨hx,by linear_combination eqy⟩

noncomputable def chart (X : A) : ArcChart X := Classical.choice (arc_chart X)

/-- A single field map at each centre evaluates all functions on that arc. -/
noncomputable def expand (X : A) : K →ₐ[ℂ] L :=
  evalField (chart X).x (chart X).y (eqn_c (chart X).onCurve.1) (chart X).nonconstant

theorem expand_x (X : A) : expand X xGeneric=(chart X).x :=
  evalField_x _ _ _ _

theorem expand_y (X : A) : expand X yGeneric=(chart X).y :=
  evalField_y _ _ _ _

theorem expand_genericPoint (X : A) : mapPoint (expand X) genericPoint=arcAt X := by
  obtain ⟨_,eq⟩ := mapPoint_affine (expand X) (nonsingular generic_equation)
  rw [genericPoint,eq,(chart X).point,Affine.Point.some.injEq]
  exact ⟨expand_x X,expand_y X⟩

noncomputable def constantK : A →+ (Curve K).Point := mapPoint (Algebra.ofId ℂ K)

theorem expand_constant (X R : A) :
    mapPoint (expand X) (constantK R)=constantPoint R := by
  cases R with
  | zero =>
    change mapPoint (expand X) (constantK 0)=constantPoint 0
    simp only [map_zero]
  | some a b e =>
    obtain ⟨h,source⟩ := mapPoint_affine (Algebra.ofId ℂ K) e
    obtain ⟨_,target⟩ := mapPoint_affine (expand X) h
    obtain ⟨_,value⟩ := constantPoint_affine e
    rw [constantK,source,target,value,Affine.Point.some.injEq]
    simp only [Algebra.ofId_apply,AlgHom.commutes,LaurentSeries.algebraMap_apply,and_self]

/-- The common pullback of the ordinate. At the constant map to the
origin, the totalized ordinate is zero. -/
noncomputable def yPullback (n : ℤ) (R : A) : K := pointY (n • genericPoint+constantK R)

theorem expand_yPullback (X R : A) (n : ℤ) :
    expand X (yPullback n R)=ordinate (n • arcAt X+constantPoint R) := by
  rw [yPullback,← mapPoint_y (expand X),map_add,map_zsmul,expand_genericPoint,expand_constant]
  cases n • arcAt X+constantPoint R <;> rfl

theorem yPullback_zero (R : A) : yPullback 0 R=algebraMap ℂ K (pointY R) := by
  have eq (P : (Curve K).Point) : 0+P=P := by cases P <;> rfl
  rw [yPullback,zero_zsmul,eq,constantK,mapPoint_y]
  rfl

theorem yPullback_constant (R : A) : ∃ c : ℂ, yPullback 0 R=algebraMap ℂ K c :=
  ⟨pointY R,yPullback_zero R⟩

/-- The constant term is the actual ordinate at every affine target,
including a constant line coordinate. -/
theorem expand_yPullback_at_affine {X R : A} {n : ℤ} {a b : ℂ}
    (e : (Curve ℂ).Nonsingular a b) (hit : n • X+R=.some a b e) :
    0≤(expand X (yPullback n R)).orderTop ∧
      (expand X (yPullback n R)).coeff 0=b := by
  by_cases hn : n=0
  · subst n
    have r : R=.some a b e := by simpa only [zero_zsmul,zero_add] using hit
    rw [yPullback_zero,r]
    change 0≤(expand X (algebraMap ℂ K b)).orderTop ∧
      (expand X (algebraMap ℂ K b)).coeff 0=b
    rw [AlgHom.commutes,LaurentSeries.algebraMap_apply]
    constructor
    · apply HahnSeries.le_orderTop_iff_forall.mpr
      intro i hi
      rw [HahnSeries.C_apply,HahnSeries.coeff_single_of_ne (WithTop.coe_lt_coe.mp hi).ne]
    · rw [HahnSeries.C_apply,HahnSeries.coeff_single_same]
  · obtain ⟨f,h⟩ := constantPoint_affine e
    obtain ⟨_,_,_,hc,_,_,hy⟩ := line_affine_jets hn f (by rwa [hit])
    rw [expand_yPullback,hc]
    exact ⟨hy.1,hy.2⟩

private theorem pole_equation {ζ : ℂ} (root : ζ^2+ζ+1=0) (i : Fin 3) :
    (6:ℂ)^2=(3* ζ^(i:ℕ))^3+9 := by
  have cube : ζ^3=1 := by linear_combination (ζ-1)*root
  rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul,cube,one_pow,mul_one]
  norm_num

noncomputable def polePoint (ζ : ℂ) (root : ζ^2+ζ+1=0) (i : Fin 3) : A :=
  .some (3*ζ^(i:ℕ)) 6 (nonsingular (pole_equation root i))

theorem reflected_pole (ζ : ℂ) (root : ζ^2+ζ+1=0) :
    -polePoint ζ root 0-polePoint ζ root 1=polePoint ζ root 2 := by
  have nz : ζ≠1 := by intro h; norm_num [h] at root
  have apart : 3*ζ^((0:Fin 3):ℕ)≠3*ζ^((1:Fin 3):ℕ) := by
    change 3*ζ^0≠3*ζ^1
    intro e
    have h : (1:ℂ)=ζ := by
      apply mul_left_cancel₀ (by norm_num : (3:ℂ)≠0)
      simpa only [pow_zero,pow_one] using e
    exact nz h.symm
  have slope := Affine.slope_of_X_ne (W:=Curve ℂ) (y₁:=(6:ℂ)) (y₂:=6) apart
  have h : polePoint ζ root 0+polePoint ζ root 1= -(polePoint ζ root 2) := by
    unfold polePoint
    rw [Affine.Point.add_of_X_ne apart,Affine.Point.neg_some,Affine.Point.some.injEq]
    simp only [slope,sub_self,zero_div,ExclusiveDiagonalReduction.addX_c,
      ExclusiveDiagonalReduction.addY_c,ExclusiveDiagonalReduction.negY_c,
      zero_mul,zero_add]
    refine ⟨?_,True.intro⟩
    change (0:ℂ)^2-3*ζ^0-3*ζ^1=3*ζ^2
    simp only [zero_pow (by decide : (2:ℕ)≠0),pow_zero,mul_one,pow_one]
    linear_combination -3*root
  rw [sub_eq_add_neg,← neg_add,h,neg_neg]

theorem pole_table (ζ : ℂ) (root : ζ^2+ζ+1=0) (i : Fin 3) :
    ![polePoint ζ root 0,polePoint ζ root 1,-polePoint ζ root 0-polePoint ζ root 1] i =
      polePoint ζ root i := by
  fin_cases i
  · rfl
  · rfl
  · exact reflected_pole ζ root

/-- Every field of the original local expansion interface is realized by
the same rational function and by the field maps at the group arcs. -/
noncomputable def lineExpansions (ζ : ℂ) (root : ζ^2+ζ+1=0) :
    WholeSquareTieCosetGeometry.WeierstrassLineExpansions A K
      (polePoint ζ root 0) (polePoint ζ root 1) ζ where
  y := yPullback
  expand := expand
  constant := yPullback_constant
  atPole := by
    intro n R X hn i hit
    rw [pole_table] at hit
    obtain ⟨x,v,ev,x0,x1,v0,e⟩ := line_affine_at_source hn
      (nonsingular (pole_equation root i)) hit
    exact ⟨x,v,(expand_yPullback X R n).trans ev,x0,by norm_num at x1 ⊢; exact x1,v0,e⟩
  atInfinity := by
    intro n R X hn hit
    obtain ⟨u,v,uo,_,vp,e,h⟩ := line_infinity_chart hn hit
    exact ⟨u,v,uo,vp,e,(expand_yPullback X R n).trans h⟩
  away := by
    intro n R X _ nonzero apart
    cases hit : n • X+R with
    | zero => exact (nonzero hit).elim
    | some a b e =>
      have bn : b≠6 := by
        intro eq
        subst b
        obtain ⟨i,ai⟩ := pole_abscissae root (eqn_c e.1)
        apply apart i
        rw [hit,pole_table,polePoint,Affine.Point.some.injEq]
        exact ⟨ai,rfl⟩
      obtain ⟨reg,value⟩ := expand_yPullback_at_affine e hit
      exact ⟨reg,value.trans_ne bn⟩

/-- Apply the no-line theorem to the concrete functions. The chamber
condition is stated on the affine coordinates of the three base points. -/
theorem no_three_surfaces (ζ : ℂ) (root : ζ^2+ζ+1=0) (Q : AddSubgroup A)
    (conj : A →+ A) (fixed : ∀ X ∈ Q, conj X=X) (w : AddMonoid.End A)
    (cm : w^2+w+1=0) (base : polePoint ζ root 0 ∈ Q)
    (infiniteB : ∀ m : ℤ, m≠0 → m • polePoint ζ root 0≠0)
    (marked : w (polePoint ζ root 0)=polePoint ζ root 1)
    (conjugate : conj (w (polePoint ζ root 0))=(w^2) (polePoint ζ root 0))
    (surj : ∀ m : ℤ, m≠0 → Function.Surjective (fun X : A => m • X))
    (n : Fin 3 → ℤ) (R : Fin 3 → A) (rational : ∀ i, R i ∈ Q) (move : ∃ i, n i≠0)
    (chamber : ∀ i, ∃ (a : ℂ) (b : ℝ) (e : (Curve ℂ).Nonsingular a (b:ℂ)),
      R i=.some a (b:ℂ) e ∧ 3<b ∧ b<6) :
    let f (i : Fin 3) : K := 3/(6-yPullback (n i) (R i))
    (f 0+f 1-f 2≠0) ∧ (f 0+f 1-f 2≠1) ∧ f 0*(f 2-f 1)≠f 1*(f 1-1) := by
  have atBase (i : Fin 3) : 0≤(expand 0 (yPullback (n i) (R i))).orderTop ∧
      ∃ b : ℝ, 3<b ∧ b<6 ∧ (expand 0 (yPullback (n i) (R i))).coeff 0=(b:ℂ) := by
    obtain ⟨a,b,e,hit,lo,hi⟩ := chamber i
    have z := @zsmul_zero A inferInstance (n i)
    have add_zero_left (T : A) : (0:A)+T=T := by cases T <;> rfl
    have affine : n i • (0:A)+R i=.some a (b:ℂ) e := by rw [z,add_zero_left,hit]
    obtain ⟨reg,value⟩ := expand_yPullback_at_affine e affine
    exact ⟨reg,b,lo,hi,value⟩
  have core (P : A) (hit : w (polePoint ζ root 0)=P)
      (M : WholeSquareTieCosetGeometry.WeierstrassLineExpansions A K (polePoint ζ root 0) P ζ)
      (localBase : ∀ i, 0≤(M.expand 0 (M.y (n i) (R i))).orderTop ∧
        ∃ b : ℝ, 3<b ∧ b<6 ∧ (M.expand 0 (M.y (n i) (R i))).coeff 0=(b:ℂ)) :
      let f (i : Fin 3) := (M.toLineExpansions root).reading (n i) (R i)
      (f 0+f 1-f 2≠0) ∧ (f 0+f 1-f 2≠1) ∧ f 0*(f 2-f 1)≠f 1*(f 1-1) := by
    subst P
    exact WholeSquareTieCosetGeometry.weierstrass_no_three_surfaces Q conj fixed w cm base
      infiniteB conjugate M root surj n R rational move localBase
  exact core (polePoint ζ root 1) marked (lineExpansions ζ root) atBase

end
end OMA.SemiMagicCubes.WholeSquareTieWeierstrassEvaluation

open OMA.SemiMagicCubes.WholeSquareTieWeierstrassEvaluation
#print axioms mapPoint_affine
#print axioms mapPoint_y
#print axioms coordinate_equation
#print axioms ringEval_injective
#print axioms evalField_x
#print axioms evalField_y
#print axioms generic_equation
#print axioms arcAt_not_constant
#print axioms arc_chart
#print axioms expand_genericPoint
#print axioms expand_constant
#print axioms expand_yPullback
#print axioms yPullback_zero
#print axioms yPullback_constant
#print axioms expand_yPullback_at_affine
#print axioms reflected_pole
#print axioms pole_table
#print axioms lineExpansions
#print axioms no_three_surfaces
