import WholeSquareTieWeierstrassEvaluation
import Mathlib.Algebra.Algebra.Hom.Rat

/-! Rational inclusion, conjugation and complex multiplication on the fixed curve. -/
namespace OMA.SemiMagicCubes.WholeSquareTieWeierstrassCM

open WeierstrassCurve
open WholeSquareTieWeierstrassArc (Curve nonsingular baseChange_curve transportPoint transportPoint_some)
open WholeSquareSixShiftArithmetic (E B)
open WholeSquareTieWeierstrassEvaluation (A K pointY polePoint yPullback)
open ExclusiveDiagonalMW (curve_a₁ curve_a₂ curve_a₃ curve_a₄)
open ExclusiveDiagonalReduction (eqn_c negY_c addX_c addY_c)

noncomputable section

local instance : DecidableEq ℂ := Classical.decEq ℂ

private noncomputable def mapOverRat {F G : Type*} [Field F] [Field G]
    [Algebra ℚ F] [Algebra ℚ G] [DecidableEq F] [DecidableEq G] (f : F →ₐ[ℚ] G) :
    (Curve F).Point →+ (Curve G).Point :=
  (transportPoint (baseChange_curve ℚ G)).toAddMonoidHom.comp
    ((Affine.Point.map (W':=Curve ℚ) f).comp
      (transportPoint (baseChange_curve ℚ F).symm).toAddMonoidHom)

private theorem mapOverRat_affine {F G : Type*} [Field F] [Field G]
    [Algebra ℚ F] [Algebra ℚ G] [DecidableEq F] [DecidableEq G] (f : F →ₐ[ℚ] G)
    {x y : F} (e : (Curve F).Nonsingular x y) :
    ∃ h : (Curve G).Nonsingular (f x) (f y), mapOverRat f (.some x y e)=.some (f x) (f y) h := by
  unfold mapOverRat
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,transportPoint_some,
    Affine.Point.map_some]
  have source : ((Curve ℚ).baseChange F).Nonsingular x y := (baseChange_curve ℚ F).symm ▸ e
  have target : ((Curve ℚ).baseChange G).Nonsingular (f x) (f y) :=
    ((Curve ℚ).baseChange_nonsingular f.injective ..).mpr source
  exact ⟨baseChange_curve ℚ G ▸ target,True.intro⟩

private def rationalAlgebraHom : ℚ →ₐ[ℚ] ℂ := (Rat.castHom ℂ).toRatAlgHom

/-- The actual map from the rational Mordell group into the complex curve. -/
noncomputable def rationalInclusion : E.Point →+ A := mapOverRat rationalAlgebraHom

theorem rationalInclusion_injective : Function.Injective rationalInclusion := by
  unfold rationalInclusion mapOverRat
  exact (transportPoint (baseChange_curve ℚ ℂ)).injective.comp
    ((Affine.Point.map_injective (W':=Curve ℚ) rationalAlgebraHom).comp
      (transportPoint (baseChange_curve ℚ ℚ).symm).injective)

theorem rationalInclusion_affine {x y : ℚ} (e : E.Nonsingular x y) :
    ∃ h : (Curve ℂ).Nonsingular (x:ℂ) (y:ℂ),
      rationalInclusion (.some x y e)=.some (x:ℂ) (y:ℂ) h := by
  exact mapOverRat_affine rationalAlgebraHom e

/-- Complex conjugation, obtained by base change over the rational model. -/
noncomputable def conjugation : A →+ A := mapOverRat (starRingEnd ℂ).toRatAlgHom

theorem conjugation_affine {x y : ℂ} (e : (Curve ℂ).Nonsingular x y) :
    ∃ h : (Curve ℂ).Nonsingular (star x) (star y),
      conjugation (.some x y e)=.some (star x) (star y) h := by
  simpa only [conjugation,RingHom.toRatAlgHom_apply,starRingEnd_apply] using
    mapOverRat_affine (starRingEnd ℂ).toRatAlgHom e

theorem conjugation_rational (P : E.Point) : conjugation (rationalInclusion P)=rationalInclusion P := by
  cases P with
  | zero =>
    change conjugation (rationalInclusion 0)=rationalInclusion 0
    simp only [map_zero]
  | some x y e =>
    obtain ⟨h,inc⟩ := rationalInclusion_affine e
    obtain ⟨_,cc⟩ := conjugation_affine h
    rw [inc,cc,Affine.Point.some.injEq]
    simp

noncomputable def rationalSubgroup : AddSubgroup A := rationalInclusion.range

theorem rational_fixed (P : A) (h : P ∈ rationalSubgroup) : conjugation P=P := by
  obtain ⟨R,rfl⟩ := h
  exact conjugation_rational R

private theorem root_cube {ζ : ℂ} (root : ζ^2+ζ+1=0) : ζ^3=1 := by
  linear_combination (ζ-1)*root

private theorem root_ne_zero {ζ : ℂ} (cube : ζ^3=1) : ζ≠0 := by
  intro h
  norm_num [h] at cube

private theorem root_ne_one {ζ : ℂ} (root : ζ^2+ζ+1=0) : ζ≠1 := by
  intro h
  norm_num [h] at root

private theorem root_fourth {ζ : ℂ} (cube : ζ^3=1) : ζ^4=ζ := by
  calc
    ζ^4=ζ^3*ζ := by ring
    _=ζ := by rw [cube,one_mul]

private theorem rotate_eq {ζ x y : ℂ} (cube : ζ^3=1) (h : (Curve ℂ).Nonsingular x y) :
    (Curve ℂ).Nonsingular (ζ*x) y := by
  apply nonsingular
  rw [mul_pow,cube,one_mul]
  exact eqn_c h.1

private noncomputable def rotatePoint (ζ : ℂ) (cube : ζ^3=1) : A → A
  | .zero => .zero
  | .some x y e => .some (ζ*x) y (rotate_eq cube e)

private theorem rotate_slope {ζ x₁ x₂ y₁ y₂ : ℂ} (cube : ζ^3=1)
    (opp : ¬(x₁=x₂ ∧ y₁=(Curve ℂ).negY x₂ y₂)) :
    (Curve ℂ).slope (ζ*x₁) (ζ*x₂) y₁ y₂=ζ^2*(Curve ℂ).slope x₁ x₂ y₁ y₂ := by
  by_cases hx : x₁=x₂
  · subst x₂
    have hy : y₁≠(Curve ℂ).negY x₁ y₂ := fun h => opp ⟨rfl,h⟩
    have hy' : y₁≠(Curve ℂ).negY (ζ*x₁) y₂ := by simpa only [negY_c] using hy
    rw [Affine.slope_of_Y_ne rfl hy',Affine.slope_of_Y_ne rfl hy]
    simp only [curve_a₁,curve_a₂,curve_a₄,negY_c,zero_mul,add_zero,sub_zero]
    ring
  · have hx' : ζ*x₁≠ζ*x₂ := fun h => hx (mul_left_cancel₀ (root_ne_zero cube) h)
    rw [Affine.slope_of_X_ne hx',Affine.slope_of_X_ne hx]
    have x : x₁-x₂≠0 := sub_ne_zero.mpr hx
    rw [← mul_sub]
    field_simp [root_ne_zero cube,x]
    linear_combination -(y₁-y₂)*cube

/-- The CM rotation `(x,y) ↦ (ζ*x,y)` is an additive endomorphism. The
exceptional addition is preserved, and all other slopes scale by `ζ²`. -/
noncomputable def rotation (ζ : ℂ) (root : ζ^2+ζ+1=0) : AddMonoid.End A where
  toFun := rotatePoint ζ (root_cube root)
  map_zero' := rfl
  map_add' := by
    rintro (_|⟨x₁,y₁,e₁⟩) (_|⟨x₂,y₂,e₂⟩)
    any_goals rfl
    let cube := root_cube root
    change rotatePoint ζ cube (.some x₁ y₁ e₁+.some x₂ y₂ e₂) =
      .some (ζ*x₁) y₁ (rotate_eq cube e₁)+.some (ζ*x₂) y₂ (rotate_eq cube e₂)
    by_cases h : x₁=x₂ ∧ y₁=(Curve ℂ).negY x₂ y₂
    · have h' : y₁=(Curve ℂ).negY (ζ*x₂) y₂ := by simpa only [negY_c] using h.2
      rw [Affine.Point.add_of_Y_eq h.1 h.2,
        Affine.Point.add_of_Y_eq (congrArg (fun x : ℂ => ζ*x) h.1) h']
      rfl
    · have h' : ¬(ζ*x₁=ζ*x₂ ∧ y₁=(Curve ℂ).negY (ζ*x₂) y₂) := by
        intro e
        exact h ⟨mul_left_cancel₀ (root_ne_zero cube) e.1,by simpa only [negY_c] using e.2⟩
      rw [Affine.Point.add_some h,Affine.Point.add_some h']
      simp only [rotatePoint,Affine.Point.some.injEq,rotate_slope cube h,addX_c,addY_c,
        mul_pow,← pow_mul,show (2:ℕ)*2=4 by decide,root_fourth cube]
      constructor
      · ring
      · linear_combination ((Curve ℂ).slope x₁ x₂ y₁ y₂ *
          (x₁-((Curve ℂ).slope x₁ x₂ y₁ y₂^2-x₁-x₂)))*(-cube)

theorem rotation_affine {ζ : ℂ} (root : ζ^2+ζ+1=0) {x y : ℂ}
    (e : (Curve ℂ).Nonsingular x y) :
    rotation ζ root (.some x y e)=.some (ζ*x) y (rotate_eq (root_cube root) e) := rfl

/-- The three rotations of an affine point lie on a horizontal secant.
At `x=0` they coincide, and the horizontal tangent gives the relation. -/
theorem rotation_polynomial (ζ : ℂ) (root : ζ^2+ζ+1=0) :
    (rotation ζ root)^2+rotation ζ root+1=0 := by
  have cube := root_cube root
  ext P
  change (rotation ζ root (rotation ζ root P)+rotation ζ root P)+P=0
  have relation : P+rotation ζ root P= -(rotation ζ root (rotation ζ root P)) := by
    cases P with
    | zero => rfl
    | some x y e =>
      simp only [rotation_affine,Affine.Point.neg_some]
      have hn : (Curve ℂ).negY (ζ*(ζ*x)) y= -y := negY_c _ _ _
      by_cases hx : x=0
      · subst x
        simp only [mul_zero] at hn ⊢
        have yn : y≠0 := by
          intro h
          have eq := eqn_c e.1
          norm_num [h] at eq
        have hy : y≠(Curve ℂ).negY 0 y := by
          rw [negY_c]
          intro h
          exact yn (by linear_combination h/2)
        have slope : (Curve ℂ).slope 0 0 y y=0 := by
          rw [Affine.slope_of_Y_ne rfl hy]
          simp [curve_a₁,curve_a₂,curve_a₃,curve_a₄]
        rw [Affine.Point.add_of_Y_ne hy,Affine.Point.some.injEq,slope,addX_c,addY_c,hn]
        simp
      · have xr : x≠ζ*x := by
          intro h
          apply root_ne_one root
          exact mul_right_cancel₀ hx (by simpa only [one_mul] using h.symm : ζ*x=1*x)
        have slope : (Curve ℂ).slope x (ζ*x) y y=0 := by
          rw [Affine.slope_of_X_ne xr,sub_self,zero_div]
        rw [Affine.Point.add_of_X_ne xr,Affine.Point.some.injEq,slope,addX_c,addY_c,hn]
        constructor
        · linear_combination -x*root
        · ring
  have reorder := add_comm P (rotation ζ root P)
  have reverse := add_comm (rotation ζ root (rotation ζ root P)) (rotation ζ root P+P)
  rw [add_assoc,reverse,← reorder,relation,neg_add_cancel]

theorem conjugate_root {ζ : ℂ} (root : ζ^2+ζ+1=0) : star ζ=ζ^2 := by
  have cube := root_cube root
  have c := congrArg Complex.normSq cube
  rw [map_pow,map_one] at c
  have n : Complex.normSq ζ=1 := by
    have e : (Complex.normSq ζ-1)*((Complex.normSq ζ)^2+Complex.normSq ζ+1)=0 := by
      linear_combination c
    rcases mul_eq_zero.mp e with h|h
    · exact sub_eq_zero.mp h
    · nlinarith [Complex.normSq_nonneg ζ,sq_nonneg (Complex.normSq ζ)]
  apply mul_left_cancel₀ (root_ne_zero cube)
  calc
    ζ*star ζ=(Complex.normSq ζ:ℂ) := Complex.mul_conj ζ
    _=ζ*ζ^2 := by rw [n,Complex.ofReal_one,← pow_succ',cube]

theorem inclusion_base (ζ : ℂ) (root : ζ^2+ζ+1=0) :
    rationalInclusion B=polePoint ζ root 0 := by
  obtain ⟨_,h⟩ := rationalInclusion_affine (WholeSquareSixShiftArithmetic.nonsingular
    (show (6:ℚ)^2=3^3+9 by norm_num))
  unfold B WholeSquareSixShiftArithmetic.point
  rw [h,polePoint,Affine.Point.some.injEq]
  norm_num

theorem base_infinite (ζ : ℂ) (root : ζ^2+ζ+1=0) (m : ℤ) (hm : m≠0) :
    m • polePoint ζ root 0≠0 := by
  rw [← inclusion_base ζ root]
  exact WholeSquareTieCosetGeometry.base_nontorsion_after_inclusion rationalInclusion
    rationalInclusion_injective m hm

theorem rotation_base (ζ : ℂ) (root : ζ^2+ζ+1=0) :
    rotation ζ root (polePoint ζ root 0)=polePoint ζ root 1 := by
  unfold polePoint
  rw [rotation_affine,Affine.Point.some.injEq]
  change ζ*(3*ζ^0)=3*ζ^1 ∧ _
  simp [mul_comm]

theorem conjugation_rotated_base (ζ : ℂ) (root : ζ^2+ζ+1=0) :
    conjugation (rotation ζ root (polePoint ζ root 0))=((rotation ζ root)^2) (polePoint ζ root 0) := by
  change conjugation (rotation ζ root (polePoint ζ root 0))=
    rotation ζ root (rotation ζ root (polePoint ζ root 0))
  rw [rotation_base]
  unfold polePoint
  rw [rotation_affine]
  obtain ⟨_,h⟩ := conjugation_affine (x:=3*ζ^((1:Fin 3):ℕ)) (y:=6) (by
    apply nonsingular
    rw [mul_pow,← pow_mul]
    change (6:ℂ)^2=3^3*ζ^3+9
    rw [root_cube root]
    norm_num)
  rw [h,Affine.Point.some.injEq]
  change star (3*ζ^1)=ζ*(3*ζ^1) ∧ star (6:ℂ)=6
  simp only [star_mul,star_ofNat,pow_one,conjugate_root root,and_true]
  ring

theorem marked_independence (ζ : ℂ) (root : ζ^2+ζ+1=0) {m : ℤ}
    (h : m • polePoint ζ root 1 ∈ rationalSubgroup) : m=0 := by
  rw [← rotation_base ζ root] at h
  exact WholeSquareTieCosetGeometry.cm_nonreal_multiples rationalSubgroup conjugation rational_fixed
    (rotation ζ root) (rotation_polynomial ζ root) (base_infinite ζ root)
    (conjugation_rotated_base ζ root) h

theorem marked_independence_mod_torsion (ζ : ℂ) (root : ζ^2+ζ+1=0) {m k : ℤ}
    {T : A} (hk : k≠0) (tor : k • T=0)
    (h : m • polePoint ζ root 1-T ∈ rationalSubgroup) : m=0 := by
  rw [← rotation_base ζ root] at h
  exact WholeSquareTieCosetGeometry.cm_nonreal_multiples_mod_torsion rationalSubgroup
    conjugation rational_fixed (rotation ζ root) (rotation_polynomial ζ root)
    (base_infinite ζ root) (conjugation_rotated_base ζ root) hk tor h

/-- For rational base points, the only group-theoretic input left to the
pole proof is surjectivity of nonzero integer multiplication on `E(ℂ)`. -/
theorem no_three_surfaces_of_complex_surjectivity
    (surj : ∀ m : ℤ, m≠0 → Function.Surjective (fun X : A => m • X))
    (n : Fin 3 → ℤ) (R : Fin 3 → E.Point) (move : ∃ i, n i≠0)
    (chamber : ∀ i, 3 < WholeSquareSixShiftArithmetic.Y (R i) ∧
      WholeSquareSixShiftArithmetic.Y (R i) < 6) :
    let f (i : Fin 3) : K := 3/(6-yPullback (n i) (rationalInclusion (R i)))
    (f 0+f 1-f 2≠0) ∧ (f 0+f 1-f 2≠1) ∧ f 0*(f 2-f 1)≠f 1*(f 1-1) := by
  obtain ⟨ζ,root⟩ : ∃ ζ : ℂ, ζ^2+ζ+1=0 := by
    let p : Polynomial ℂ := Polynomial.X^2+Polynomial.X+1
    have degree : p.degree=2 := by
      dsimp [p]
      compute_degree <;> norm_num [Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_X]
    obtain ⟨ζ,h⟩ := IsAlgClosed.exists_root p (by rw [degree]; decide)
    exact ⟨ζ,by simpa [p,Polynomial.IsRoot] using h⟩
  refine WholeSquareTieWeierstrassEvaluation.no_three_surfaces ζ root rationalSubgroup
    conjugation rational_fixed (rotation ζ root) (rotation_polynomial ζ root) ?_
    (base_infinite ζ root) (rotation_base ζ root) (conjugation_rotated_base ζ root) surj
    n (fun i => rationalInclusion (R i)) (fun i => ⟨R i,rfl⟩) move ?_
  · exact ⟨B,inclusion_base ζ root⟩
  · intro i
    have bounds := chamber i
    cases eq : R i with
    | zero =>
      rw [eq] at bounds
      exact (by norm_num [WholeSquareSixShiftArithmetic.Y] at bounds : False).elim
    | some x y e =>
      obtain ⟨h,eq'⟩ := rationalInclusion_affine e
      rw [eq] at bounds
      change 3<y ∧ y<6 at bounds
      have yy : ((y:ℝ):ℂ)=(y:ℂ) := by norm_cast
      refine ⟨(x:ℂ),(y:ℝ),yy.symm ▸ h,?_,by exact_mod_cast bounds.1,by exact_mod_cast bounds.2⟩
      rw [eq',Affine.Point.some.injEq,yy]
      exact ⟨rfl,rfl⟩

end
end OMA.SemiMagicCubes.WholeSquareTieWeierstrassCM

open OMA.SemiMagicCubes.WholeSquareTieWeierstrassCM
#print axioms rationalInclusion_injective
#print axioms rationalInclusion_affine
#print axioms conjugation_affine
#print axioms rational_fixed
#print axioms rotation
#print axioms rotation_affine
#print axioms rotation_polynomial
#print axioms conjugate_root
#print axioms inclusion_base
#print axioms base_infinite
#print axioms rotation_base
#print axioms conjugation_rotated_base
#print axioms marked_independence
#print axioms marked_independence_mod_torsion
#print axioms no_three_surfaces_of_complex_surjectivity
