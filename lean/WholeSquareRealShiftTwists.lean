import WholeSquareTieCosetGeometry
import WholeSquareTieEllipticPairEffective
import WholeSquareTieReadingProfile
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-! Real readings on the fixed Mordell curve, character blocks and the exact
cards on the two tied charts. The Kummer and arithmetic geometry inputs are
described in the accompanying note. -/
namespace OMA.SemiMagicCubes.WholeSquareRealShiftTwists

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (ratio ratio_mul ratio_range)
open WholeSquareSixShiftGlobal (Cell detRelation rectangle_relation)
open WholeSquareSixShiftShared (cells)
open WholeSquareSixShiftClassification (HasMinor digit six_independent_pairs)
open WholeSquareTieEllipticPair
open WholeSquareTieEllipticPairEffective (SumEquation ProductEquation sum_equation_iff
  product_equation_iff)
open WeierstrassCurve
open ExclusiveDiagonalMW (curve)
open ExclusiveDiagonalReduction (equation_c eqn_c negY_c addX_c addY_c)
open scoped BigOperators DirectSum

def radicand (u : ℚ) : ℚ := 9*u*(u+2)

theorem lift_degree {u : ℚ} (lo : 0 < u) (hi : u < 1) :
    ∃ x : ℝ, x^3 = (radicand u : ℝ) ∧ (3*((u:ℝ)+1))^2 = x^3+9 ∧
      0 < x ∧ 3 < 3*((u:ℝ)+1) ∧ 3*((u:ℝ)+1) < 6 ∧
      IsIntegral ℚ x ∧ (minpoly ℚ x).natDegree ≤ 3 := by
  let d : ℝ := radicand u
  have lu : 0 < (u:ℝ) := by exact_mod_cast lo
  have hu : (u:ℝ) < 1 := by exact_mod_cast hi
  have hd : 0 < d := by dsimp [d,radicand]; push_cast; positivity
  let x := d ^ (1/3 : ℝ)
  have xc : x^3 = d := by
    calc
      x^3 = d ^ ((1/3 : ℝ)*(3:ℕ)) := (Real.rpow_mul_natCast hd.le _ _).symm
      _ = d := by norm_num
  let f : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.C (radicand u)
  have monic : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have ev : Polynomial.aeval x f = 0 := by
    simp [f,xc,d]
  refine ⟨x,xc,?_,Real.rpow_pos_of_pos hd _,by linarith,by linarith,⟨f,monic,ev⟩,?_⟩
  · rw [xc]
    dsimp [d,radicand]
    push_cast
    ring
  · exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ x ev) monic.ne_zero).trans
      (Polynomial.natDegree_X_pow_sub_C.le)

theorem same_field_of_inverse_radicals {a b k : ℚ} {x y : ℝ}
    (hx : x^3 = (a:ℝ)) (hy : y^3 = (b:ℝ)) (h : a*b = k^3) :
    x*y = (k:ℝ) := by
  apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective
  change (x*y)^3=(k:ℝ)^3
  rw [mul_pow,hx,hy]
  exact_mod_cast h

theorem cube_shift_factor (q : ℚ) :
    radicand (q^3) = q^3 * (9*(q^3+2)) := by unfold radicand; ring

theorem reduction_counts :
    (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => p.2^2=p.1^3+9).card+1=6 ∧
    (Finset.univ.filter fun p : ZMod 11 × ZMod 11 => p.2^2=p.1^3+9).card+1=12 ∧
    (∀ a : ZMod 5, ∃ b : ZMod 5, b^3=a) ∧
    (∀ a : ZMod 11, ∃ b : ZMod 11, b^3=a) := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

abbrev RealCurve := (curve (9:ℝ)).toAffine

private theorem discriminant_ne_zero : RealCurve.Δ ≠ 0 := by
  norm_num [RealCurve,curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]

def realPoint (x y : ℝ) (e : y^2=x^3+9) : RealCurve.Point :=
  .some x y ((Affine.equation_iff_nonsingular_of_Δ_ne_zero discriminant_ne_zero).mp (equation_c e))

private theorem double_coordinates {x y : ℝ} (e : y^2=x^3+9) (ny : y≠0) :
    let m := 3*x^2/(2*y)
    let v := m^2-2*x
    ∃ hv : (m*(x-v)-y)^2=v^3+9,
      (2:ℕ) • realPoint x y e = realPoint v (m*(x-v)-y) hv := by
  dsimp only
  let m := 3*x^2/(2*y)
  have ne : y ≠ RealCurve.negY x y := by rw [negY_c]; exact fun h => ny (by linarith)
  have opp : ¬(x=x ∧ y=RealCurve.negY x y) := fun h => ne h.2
  have sl : RealCurve.slope x x y y=m := by
    rw [Affine.slope_of_Y_ne rfl ne]
    simp [m,curve,two_mul]
  have point_eq := (equation_c e : RealCurve.Equation x y)
  have ns := (Affine.equation_iff_nonsingular_of_Δ_ne_zero discriminant_ne_zero).mp point_eq
  have hw := eqn_c (Affine.nonsingular_add ns ns opp).1
  simp only [addY_c,addX_c,sl] at hw
  have hv : (m*(x-(m^2-2*x))-y)^2=(m^2-2*x)^3+9 := by linear_combination hw
  refine ⟨hv,?_⟩
  rw [two_nsmul,realPoint,Affine.Point.add_some opp]
  unfold realPoint
  congr 1 <;> simp only [addX_c,addY_c,sl] <;> ring

private theorem double_x_formula {x y : ℝ} (e : y^2=x^3+9) (ny : y≠0) :
    (3*x^2/(2*y))^2-2*x = x*(x^3-72)/(4*y^2) := by
  field_simp [ny]
  linear_combination -32*x*e

private theorem three_torsion_abscissa {x y : ℝ} (e : y^2=x^3+9)
    (h : (3:ℕ) • realPoint x y e = 0) : x=0 := by
  have two_neg : (2:ℕ) • realPoint x y e = -realPoint x y e := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [← succ_nsmul] using h
  by_cases ny : y=0
  · have sign : -realPoint x y e = realPoint x y e := by
      have yneg : RealCurve.negY x y = -y := negY_c (9:ℝ) x y
      unfold realPoint
      rw [Affine.Point.neg_some,Affine.Point.some.injEq]
      exact ⟨rfl,by rw [yneg,ny,neg_zero]⟩
    have h' := two_neg.trans sign
    rw [two_nsmul,add_eq_right] at h'
    cases h'
  · obtain ⟨hv,eq⟩ := double_coordinates e ny
    rw [eq] at two_neg
    unfold realPoint at two_neg
    rw [Affine.Point.neg_some,Affine.Point.some.injEq] at two_neg
    have act := two_neg.1
    rw [double_x_formula e ny,div_eq_iff (by positivity : 4*y^2≠0)] at act
    have zero : -3*x*(x^3+36)=0 := by linear_combination act + 4*x*e
    have nx : x^3+36 ≠ 0 := by nlinarith [sq_nonneg y]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right nx)).resolve_left (by norm_num)

theorem six_multiple_nonzero {x y : ℝ} (e : y^2=x^3+9) (xp : 0<x) (lo : 3<y) (hi : y<6) :
    (6:ℕ) • realPoint x y e ≠ 0 := by
  intro h
  have ny := (show 0<y by linarith).ne'
  obtain ⟨hv,two⟩ := double_coordinates e ny
  rw [show (6:ℕ)=2*3 by decide,mul_nsmul,two] at h
  have zero := three_torsion_abscissa hv h
  rw [double_x_formula e ny] at zero
  have lt : x^3 < 72 := by nlinarith [mul_pos (sub_pos.mpr hi) (show 0<6+y by linarith)]
  exact (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg xp (sub_neg.mpr lt)) (by positivity)).ne zero

section Characters

variable {K V Γ ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem independent_character_blocks (A : Γ → Module.End K V)
    (comm : ∀ s t, Commute (A s) (A t)) {χ : ι → Γ → K}
    (sep : Function.Injective χ) (S : ι → Submodule K V)
    (eigen : ∀ i s, S i ≤ (A s).eigenspace (χ i s)) : iSupIndep S := by
  have h := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo A
    (fun s t μ => Module.End.mapsTo_maxGenEigenspace_of_comm (comm t s) μ)
  exact (h.comp sep).mono fun i => le_iInf fun s =>
    (eigen i s).trans Module.End.eigenspace_le_maxGenEigenspace

theorem character_block_finrank [Fintype ι] [FiniteDimensional K V]
    (A : Γ → Module.End K V) (comm : ∀ s t, Commute (A s) (A t)) {χ : ι → Γ → K}
    (sep : Function.Injective χ) (S : ι → Submodule K V)
    (eigen : ∀ i s, S i ≤ (A s).eigenspace (χ i s)) (span : ⨆ i, S i = ⊤) :
    Module.finrank K V = ∑ i, Module.finrank K (S i) := by
  classical
  have ind := independent_character_blocks A comm sep S eigen
  calc
    _ = Module.finrank K (⨁ i, S i) := (ind.linearEquiv span).finrank_eq.symm
    _ = _ := Module.finrank_directSum K (fun i => S i)

theorem common_direction_character (A : Γ → Module.End K V) {χ : ι → Γ → K} {w : ι → V}
    (eigen : ∀ i s, A s (w i) = χ i s • w i) (nonzero : ∀ i, w i ≠ 0)
    (line : ∃ v : V, ∃ a : ι → K, ∀ i, w i=a i • v) :
    ∀ i j, χ i=χ j := by
  obtain ⟨v,a,ha⟩ := line
  intro i j
  funext s
  have nonzero_a (k : ι) : a k ≠ 0 := by
    intro z; exact nonzero k (by simp [ha,z])
  have nv : v ≠ 0 := by intro z; exact nonzero i (by simp [ha,z])
  have eq (k : ι) : A s v = χ k s • v := by
    have h := eigen k s
    rw [ha k,map_smul,smul_comm (χ k s)] at h
    exact (smul_right_injective V (nonzero_a k)) h
  exact (smul_left_injective K nv) ((eq i).symm.trans (eq j))

theorem split_real_relation [Module ℚ V] (c : V →ₗ[ℚ] V) {δ : K} (nd : δ ≠ 0)
    {u v : V} (hu : c u = u) (hv : c (δ • v) = -(δ • v))
    (h : u+δ • v=0) : u=0 ∧ v=0 := by
  have hc := congrArg c h
  rw [map_add,map_zero,hu,hv,←sub_eq_add_neg] at hc
  have eq : u=δ • v := sub_eq_zero.mp hc
  rw [eq,←two_smul ℚ] at h
  have hv' : δ • v=0 := (smul_eq_zero.mp h).resolve_left (by norm_num)
  exact ⟨eq.trans hv',(smul_eq_zero.mp hv').resolve_left nd⟩

theorem no_band_rank_one (A : Γ → Module.End K V) {χ : Fin 3 → Γ → K} {w : Fin 3 → V}
    {d : Fin 3 → WholeSquareParityRectangleShift.ShiftRep}
    (eigen : ∀ i s, A s (w i) = χ i s • w i) (nonzero : ∀ i, w i ≠ 0)
    (digits : ∀ i j, χ i=χ j → ∀ p, digit (d i) p=digit (d j) p)
    (minor : HasMinor d) :
    ¬ ∃ v : V, ∃ a : Fin 3 → K, ∀ i, w i=a i • v := by
  intro line
  obtain ⟨i,j,p,q,_,_,hm⟩ := minor
  have same := common_direction_character A eigen nonzero line i j
  apply hm
  rw [digits i j same p,digits i j same q,mul_comm,sub_self]

theorem no_grid_band_rank_one {g : Grid ℤ} (hg : g∈candidates) (A : Γ → Module.End K V)
    {χ : Fin 3 → Fin 3 → Γ → K} {w : Fin 3 → Fin 3 → V}
    (eigen : ∀ i j s, A s (w i j) = χ i j s • w i j) (nonzero : ∀ i j, w i j ≠ 0)
    (digits : ∀ i j k l, χ i j=χ k l →
      ∀ p, digit (cells hg i j) p=digit (cells hg k l) p) :
    (∀ i, ¬ ∃ v : V, ∃ a : Fin 3 → K, ∀ j, w i j=a j • v) ∧
    (∀ j, ¬ ∃ v : V, ∃ a : Fin 3 → K, ∀ i, w i j=a i • v) := by
  obtain ⟨rows,cols⟩ := six_independent_pairs hg
  exact ⟨fun i => no_band_rank_one A (eigen i) (nonzero i) (fun j k => digits i j i k) (rows i),
    fun j => no_band_rank_one A (fun i => eigen i j) (fun i => nonzero i j)
      (fun i k => digits i j k j) (cols j)⟩

end Characters

/-- Two character labels cover a valuation plane even when the characters
are viewed after the common cubic twist. -/
theorem plane_of_two_classes {K : Type*} {c : Grid WholeSquareParityRectangleShift.ShiftRep}
    (χ : Cell → K) (digits : ∀ e f, χ e=χ f →
      ∀ p, digit (c e.1 e.2) p=digit (c f.1 f.2) p)
    (e f : Cell) (cover : ∀ k, χ k=χ e ∨ χ k=χ f) :
    WholeSquareSixShiftGlobal.Plane c := by
  classical
  refine ⟨fun k => if χ k=χ e then 1 else 0, fun k => if χ k=χ e then 0 else 1, ?_⟩
  intro p _
  refine ⟨digit (c e.1 e.2) p,digit (c f.1 f.2) p,fun k => ?_⟩
  by_cases h : χ k=χ e
  · simpa [h] using digits k e h p
  · simpa [h] using digits k f ((cover k).resolve_left h) p

theorem three_classes_outside_plane {K : Type*}
    {c : Grid WholeSquareParityRectangleShift.ShiftRep}
    (χ : Cell → K) (digits : ∀ e f, χ e=χ f →
      ∀ p, digit (c e.1 e.2) p=digit (c f.1 f.2) p)
    (outside : ¬ WholeSquareSixShiftGlobal.Plane c) :
    ∃ e f k, χ e≠χ f ∧ χ e≠χ k ∧ χ f≠χ k := by
  classical
  let e : Cell := (0,0)
  have third (f : Cell) : ∃ k, χ k≠χ e ∧ χ k≠χ f := by
    by_contra absent
    apply outside (plane_of_two_classes χ digits e f ?_)
    intro k
    by_contra denied
    exact absent ⟨k,fun he => denied (Or.inl he),fun hf => denied (Or.inr hf)⟩
  obtain ⟨f,hf,_⟩ := third e
  obtain ⟨k,hk,hfk⟩ := third f
  exact ⟨e,f,k,hf.symm,hk.symm,hfk.symm⟩

open WholeSquareTieCosetGeometry (WeierstrassLineExpansions weierstrass_no_three_surfaces)

theorem conjugation_fixed_no_three_surfaces
    {A K : Type*} [AddCommGroup A] [Field K] [Algebra ℂ K] {B : A} {ζ : ℂ}
    (conj : A →+ A) (w : AddMonoid.End A) (cm : w^2+w+1=0)
    (base : conj B=B) (infiniteB : ∀ m : ℤ, m ≠ 0 → m • B ≠ 0)
    (conjugate : conj (w B) = (w^2) B)
    (M : WeierstrassLineExpansions A K B (w B) ζ) (root : ζ^2+ζ+1=0)
    (surj : ∀ m : ℤ, m ≠ 0 → Function.Surjective (fun X : A => m • X))
    (n : Fin 3 → ℤ) (R : Fin 3 → A) (real : ∀ i, conj (R i)=R i) (move : ∃ i, n i≠0)
    (yBase : ∀ i, 0 ≤ (M.expand 0 (M.y (n i) (R i))).orderTop ∧
      ∃ v : ℝ, 3<v ∧ v<6 ∧ (M.expand 0 (M.y (n i) (R i))).coeff 0=(v:ℂ)) :
    let f (i : Fin 3) := (M.toLineExpansions root).reading (n i) (R i)
    (f 0+f 1-f 2≠0) ∧ (f 0+f 1-f 2≠1) ∧
      f 0*(f 2-f 1)≠f 1*(f 1-1) := by
  let Q : AddSubgroup A := conj.eqLocus (AddMonoidHom.id A)
  exact weierstrass_no_three_surfaces Q conj (fun _ h => h) w cm base infiniteB
    conjugate M root surj n R real move yBase

open WholeSquareTieReadingProfile (profile)

abbrev Cubes (g : Grid ℤ) := fun i j => (ratio g i j)^3

private theorem one_sub_cube_ne {a : ℚ} (h : 0<a ∧ a<1) : 1-a^3≠0 :=
  (sub_pos.mpr (pow_lt_one₀ h.1.le h.2 (by decide))).ne'

theorem even_cards {g : Grid ℤ} (hg : g∈candidates) (tie : ratio g 2 0=ratio g 0 2) :
    let u := Cubes g
    SumEquation 0 (u 2 1) (u 0 1) (u 2 0) ∧
      ProductEquation (u 2 1) (u 0 1) (u 0 0) ∧
      ProductEquation (u 0 1) (u 2 1) (u 2 2) := by
  dsimp only [Cubes]
  have hp := ratio_range hg 2 1
  have hq := ratio_range hg 0 1
  have hs := ratio_range hg 2 0
  have hr := ratio_range hg 2 2
  have ht := ratio_range hg 0 0
  have pp := ratio_mul hg 2
  have pq := ratio_mul hg 0
  rw [←tie] at pq
  have det := rectangle_relation hg
  rw [←tie] at det
  have e := (even_chart hr hs ht).mp det
  rw [pp,pq] at e
  have es := show ratio g 2 0 ^ 3 = evenValue (ratio g 0 1 ^ 3) (ratio g 2 1 ^ 3) by
    rw [e]; unfold evenValue; congr 1 <;> ring
  exact ⟨(sum_equation_iff (one_sub_cube_ne hp) (one_sub_cube_ne hq)
      (one_sub_cube_ne hs)).mpr (by simpa [reading] using even_sum_reading hp hq hs e),
    (product_equation_iff (one_sub_cube_ne hp) (one_sub_cube_ne hq) (one_sub_cube_ne ht)).mpr
      (even_product_reading hp hq ht e pq.symm),
    (product_equation_iff (one_sub_cube_ne hq) (one_sub_cube_ne hp) (one_sub_cube_ne hr)).mpr
      (even_product_reading hq hp hr es (by rw [←pp,mul_comm]))⟩

theorem odd_cards {g : Grid ℤ} (hg : g∈candidates) (tie : ratio g 2 2=ratio g 0 0) :
    let u := Cubes g
    SumEquation 1 (u 2 1) (u 0 1) (u 2 2) := by
  dsimp only [Cubes]
  have hp := ratio_range hg 2 1
  have hq := ratio_range hg 0 1
  have hs := ratio_range hg 2 2
  have det := rectangle_relation hg
  rw [←tie] at det
  have e := (odd_chart (ratio_range hg 2 0) (ratio_range hg 0 2) hs).mp det
  rw [mul_comm (ratio g 2 0) (ratio g 2 2),ratio_mul hg 2,tie,ratio_mul hg 0,←tie] at e
  exact (sum_equation_iff (one_sub_cube_ne hp) (one_sub_cube_ne hq) (one_sub_cube_ne hs)).mpr
    (odd_sum_reading hp hq hs e)

private def strict (p : Grid ℚ) := ∀ i j, 0<p i j ∧ p i j<1
private def entry (p : Grid ℚ) (e : Cell) := p e.1 e.2
private def pair (p : Grid ℚ) (a b : Cell) (u v : ℚ) :=
  (entry p a=u ∧ entry p b=v) ∨ (entry p a=v ∧ entry p b=u)

theorem untied_determinant_control :
    ∃ x y z t : ℚ, x≠t ∧ y≠z ∧ detRelation x y z t ∧
      let p := profile x y z t
      strict p ∧ ∀ a b c : Cell,
        ¬ SumEquation 0 (entry p a) (entry p b) (entry p c) ∧
        ¬ SumEquation 1 (entry p a) (entry p b) (entry p c) ∧
        ¬ ProductEquation (entry p a) (entry p b) (entry p c) := by
  refine ⟨1/2,4/5,7/8,13/14,?_,?_,?_,?_,?_⟩
  all_goals dsimp [detRelation,strict,entry,SumEquation,ProductEquation]; decide +kernel

theorem even_determinant_control :
    ∃ x s t : ℚ, detRelation x s s t ∧
      let p := profile x s s t
      strict p ∧ ∀ a b c : Cell,
        (SumEquation 0 (entry p a) (entry p b) (entry p c) ↔
          pair p a b (x*s) (s*t) ∧ entry p c=s) ∧
        ¬ SumEquation 1 (entry p a) (entry p b) (entry p c) ∧
        (ProductEquation (entry p a) (entry p b) (entry p c) ↔
          (entry p a=x*s ∧ entry p b=s*t ∧ entry p c=t) ∨
          (entry p a=s*t ∧ entry p b=x*s ∧ entry p c=x)) := by
  refine ⟨1/2,3/5,1/9,?_,?_,?_⟩
  all_goals dsimp [detRelation,strict,entry,pair,SumEquation,ProductEquation]; decide +kernel

theorem odd_determinant_control :
    ∃ s y z : ℚ, detRelation s y z s ∧
      let p := profile s y z s
      strict p ∧ ∀ a b c : Cell,
        ¬ SumEquation 0 (entry p a) (entry p b) (entry p c) ∧
        (SumEquation 1 (entry p a) (entry p b) (entry p c) ↔
          pair p a b (s*y) (z*s) ∧ entry p c=s) ∧
        ¬ ProductEquation (entry p a) (entry p b) (entry p c) := by
  refine ⟨1/2,1/4,12/13,?_,?_,?_⟩
  all_goals dsimp [detRelation,strict,entry,pair,SumEquation,ProductEquation]; decide +kernel

theorem quadric_height_cap {H : ℝ} (estimate : 3*H-15 ≤ 216*H/10^2+9*10^4*848) :
    H ≤ 91_000_000 := by linarith

#print axioms lift_degree
#print axioms same_field_of_inverse_radicals
#print axioms cube_shift_factor
#print axioms reduction_counts
#print axioms realPoint
#print axioms six_multiple_nonzero
#print axioms independent_character_blocks
#print axioms character_block_finrank
#print axioms common_direction_character
#print axioms split_real_relation
#print axioms no_band_rank_one
#print axioms no_grid_band_rank_one
#print axioms plane_of_two_classes
#print axioms three_classes_outside_plane
#print axioms even_cards
#print axioms odd_cards
#print axioms untied_determinant_control
#print axioms even_determinant_control
#print axioms odd_determinant_control
#print axioms quadric_height_cap
#print axioms conjugation_fixed_no_three_surfaces

end OMA.SemiMagicCubes.WholeSquareRealShiftTwists
