import WholeSquareMixedCubicDivisors

/-! The diagonal cubic and its rational torsion in Mathlib's Weierstrass group. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicTorsion

open WeierstrassCurve WeierstrassCurve.Affine
open WeierstrassCurve.VariableChange
open WholeSquareMixedCubicDivisors
open scoped Classical

abbrev curve (d : ℚ) : WeierstrassCurve ℚ := ⟨0,0,0,0,-432*d^2⟩
abbrev RatPoint (d : ℚ) := (curve d).toAffine.Point
abbrev GeomPoint (d : ℚ) := ((curve d).toAffine ⁄ (AlgebraicClosure ℚ)).Point

/-- The projective linear change to the short Weierstrass equation. -/
theorem projective_change (d X Y W : ℚ) :
    (36*d*(W+X))^2*(W-X) - (12*d*Y)^3 + 432*d^2*(W-X)^3 =
      1728*d^2*(W^3-X^3-d*Y^3) := by ring

/-- The inverse projective change up to the nonzero scalar `72*d`. -/
theorem projective_inverse (d X Y W : ℚ) :
    (36*d*(W+X) - 36*d*(W-X), 6*(12*d*Y), 36*d*(W+X) + 36*d*(W-X)) =
      (72*d*X,72*d*Y,72*d*W) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp <;> ring

theorem disc_ne_zero {d : ℚ} (hd : d ≠ 0) : (curve d).Δ ≠ 0 := by
  have e : (curve d).Δ = -80621568 * d^4 := by
    simp [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  rw [e]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hd)

theorem equation_iff (d x y : ℚ) : (curve d).toAffine.Equation x y ↔
    y^2 = x^3 - 432*d^2 := by
  rw [Affine.equation_iff]
  change y^2 + 0*x*y + 0*y = x^3 + 0*x^2 + 0*x + (-432*d^2) ↔ _
  ring_nf

private theorem neg_y (d x y : ℚ) : (curve d).toAffine.negY x y = -y := by
  change -y - 0*x - 0 = -y
  ring

theorem affine_two_iff {d x y : ℚ} (h : (curve d).toAffine.Nonsingular x y) :
    (2 : ℕ) • Point.some x y h = 0 ↔ y = 0 := by
  rw [two_nsmul]
  constructor
  · intro h2
    by_contra hy
    have ne : y ≠ (curve d).toAffine.negY x y := by
      rw [neg_y]
      intro e
      apply hy
      linarith
    rw [Point.add_self_of_Y_ne ne] at h2
    exact Point.some_ne_zero _ h2
  · intro hy
    exact Point.add_self_of_Y_eq (by rw [neg_y,hy,neg_zero])

theorem rational_three_trivial {d : ℚ} (hd : d ≠ 0) (nc : ¬ ∃ t : ℚ, d = t^3)
    (P : RatPoint d) (hp : (3 : ℕ) • P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    let T : RatPoint d := .some x y h
    have sum : T + T + T = 0 := by
      rw [← two_nsmul,← succ_nsmul]
      exact hp
    have hy : y ≠ 0 := by
      intro zy
      have h2 := (affine_two_iff h).mpr zy
      rw [two_nsmul] at h2
      rw [show T+T = 0 from h2,zero_add] at sum
      exact Point.some_ne_zero h sum
    have ne : y ≠ (curve d).toAffine.negY x y := by
      rw [neg_y]
      intro e
      apply hy
      linarith
    have twice : T+T = -T := eq_neg_of_add_eq_zero_left sum
    change Point.some x y h + Point.some x y h = -Point.some x y h at twice
    rw [Point.add_self_of_Y_ne ne,Point.neg_some] at twice
    have xeq := (Point.some.inj twice).1
    have sl : (curve d).toAffine.slope x x y y = 3*x^2/(2*y) := by
      rw [slope_of_Y_ne rfl ne,neg_y]
      change (3*x^2 + 2*0*x + 0 - 0*y)/(y - -y) = 3*x^2/(2*y)
      ring_nf
    change (curve d).toAffine.addX x x ((curve d).toAffine.slope x x y y) = x at xeq
    rw [sl] at xeq
    change (3*x^2/(2*y))^2 + 0*(3*x^2/(2*y)) - 0 - x - x = x at xeq
    have closed : 9*x^4 = 12*x*y^2 := by
      field_simp [hy] at xeq
      linear_combination xeq
    have ey := (equation_iff d x y).mp h.1
    have split : x*(x^3 - 1728*d^2) = 0 := by
      linear_combination -closed/3 - 4*x*ey
    rcases mul_eq_zero.mp split with hx|hx
    · rw [hx] at ey
      have dp : 0 < d^2 := lt_of_le_of_ne (sq_nonneg d) (pow_ne_zero _ hd).symm
      nlinarith [sq_nonneg y]
    · have eq := sub_eq_zero.mp hx
      have nx : x ≠ 0 := by
        intro x0
        rw [x0,zero_pow (by decide : 3 ≠ 0)] at eq
        exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hd)) eq.symm
      exfalso
      apply nc
      refine ⟨12*d/x,?_⟩
      rw [div_pow,eq]
      field_simp [hd]
      ring

private theorem two_abscissa {d x : ℚ} (hd : d ≠ 0) (h : x^3 = 432*d^2) :
    ∃ t : ℚ, d = 2*t^3 := by
  have nx : x ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 3 ≠ 0)] at h
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hd)) h.symm
  refine ⟨6*d/x,?_⟩
  rw [div_pow,h]
  field_simp [hd]
  ring

private theorem unique_cubic_root {x y : ℚ} (h : x^3 = y^3) : x = y :=
  (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective h

private theorem torsion_two_of (t : ℚ) (ht : t ≠ 0) :
    ∃ h : (curve (2*t^3)).toAffine.Nonsingular (12*t^2) 0,
      (2 : ℕ) • Point.some (12*t^2) 0 h = 0 := by
  have nd : 2*t^3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
  have h : (curve (2*t^3)).toAffine.Nonsingular (12*t^2) 0 :=
    (equation_iff_nonsingular_of_Δ_ne_zero (disc_ne_zero nd)).mp
      ((equation_iff _ _ _).mpr (by ring))
  exact ⟨h,(affine_two_iff h).mpr rfl⟩

/-- Exactly two rational 2-torsion points occur in the cube class of `2`. -/
theorem rational_two_card {d : ℚ} (hd : d ≠ 0) :
    (torsion 2 : Set (RatPoint d)).ncard = if ∃ t : ℚ, d = 2*t^3 then 2 else 1 := by
  classical
  split_ifs with cls
  · obtain ⟨t,rfl⟩ := cls
    have ht : t ≠ 0 := by intro e; exact hd (by simp [e])
    obtain ⟨hT,kill⟩ := torsion_two_of t ht
    let T : RatPoint (2*t^3) := .some (12*t^2) 0 hT
    have setEq : (torsion 2 : Set (RatPoint (2*t^3))) = {0,T} := by
      ext P
      constructor
      · intro hp
        cases P with
        | zero =>
          change (0 : RatPoint (2*t^3)) ∈ ({0,T} : Set (RatPoint (2*t^3)))
          simp
        | some x y h =>
          have y0 := (affine_two_iff h).mp hp
          subst y
          have f := (equation_iff _ _ _).mp h.1
          have ex : x = 12*t^2 := unique_cubic_root (by linear_combination -f)
          subst x
          exact Set.mem_insert_of_mem _ (Set.mem_singleton T)
      · intro hp
        rcases Set.mem_insert_iff.mp hp with he|he
        · rw [he]; exact nsmul_zero _
        · rw [Set.mem_singleton_iff.mp he]; exact kill
    rw [setEq,Set.ncard_insert_of_notMem]
    · simp
    · simpa only [Set.mem_singleton_iff] using (Point.some_ne_zero hT).symm
  · have setEq : (torsion 2 : Set (RatPoint d)) = {0} := by
      ext P
      constructor
      · intro hp
        cases P with
        | zero => exact Set.mem_singleton (0 : RatPoint d)
        | some x y h =>
          have y0 := (affine_two_iff h).mp hp
          have f := (equation_iff _ _ _).mp h.1
          rw [y0] at f
          exact (cls (two_abscissa (x:=x) hd (by linear_combination -f))).elim
      · intro hp
        rw [Set.mem_singleton_iff.mp hp]; exact nsmul_zero _
    rw [setEq,Set.ncard_singleton]

/-- Rational Weierstrass changes between two models preserve precisely the cube class. -/
theorem variable_change_iff {d e : ℚ} (he : e ≠ 0) :
    (∃ C : VariableChange ℚ, C • curve d = curve e) ↔ ∃ z : ℚ, e = d*z^3 := by
  constructor
  · rintro ⟨C,h⟩
    let v : ℚ := ↑(C.u⁻¹)
    have vn : v ≠ 0 := Units.ne_zero _
    have h₁ := congrArg WeierstrassCurve.a₁ h
    rw [variableChange_a₁] at h₁
    change v * (0 + 2*C.s) = 0 at h₁
    have hs : C.s=0 := by linarith [(mul_eq_zero.mp h₁).resolve_left vn]
    have h₂ := congrArg WeierstrassCurve.a₂ h
    rw [variableChange_a₂] at h₂
    change v^2 * (0-C.s*0+3*C.r-C.s^2) = 0 at h₂
    have hr : C.r=0 := by simpa [hs,vn] using h₂
    have h₃ := congrArg WeierstrassCurve.a₃ h
    rw [variableChange_a₃] at h₃
    change v^3 * (0 + C.r*0 + 2*C.t) = 0 at h₃
    have ht : C.t=0 := by linarith [(mul_eq_zero.mp h₃).resolve_left (pow_ne_zero _ vn)]
    have h₆ := congrArg WeierstrassCurve.a₆ h
    rw [variableChange_a₆] at h₆
    change v^6 * (-432*d^2 + C.r*0 + C.r^2*0 + C.r^3 - C.t*0 - C.t^2 - C.r*C.t*0) = -432*e^2 at h₆
    rw [hr,ht] at h₆
    have sq : (e-d*v^3)*(e+d*v^3)=0 := by linear_combination h₆/432
    rcases mul_eq_zero.mp sq with p|p
    · exact ⟨v,sub_eq_zero.mp p⟩
    · exact ⟨-v,by linear_combination p⟩
  · rintro ⟨z,rfl⟩
    have hn : z≠0 := by intro hz; exact he (by simp [hz])
    let C : VariableChange ℚ := ⟨(Units.mk0 z hn)⁻¹,0,0,0⟩
    refine ⟨C,?_⟩
    apply WeierstrassCurve.ext
    · simp [C,variableChange_a₁]
    · simp [C,variableChange_a₂]
    · simp [C,variableChange_a₃]
    · simp [C,variableChange_a₄]
    · simp [C,variableChange_a₆]; ring

/-- Restriction to a quadratic field cannot merge rational cube classes. -/
theorem cube_descends_quadratic {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (degree : Module.finrank ℚ K = 2) {q : ℚ} (hq : q ≠ 0) {a : K}
    (ha : a^3 = algebraMap ℚ K q) : ∃ t : ℚ, q=t^3 := by
  have norms := congrArg (Algebra.norm ℚ) ha
  rw [map_pow,Algebra.norm_algebraMap,degree] at norms
  refine ⟨q/Algebra.norm ℚ a,?_⟩
  rw [div_pow,norms]
  field_simp [hq]

noncomputable def rationalEmbedding (d : ℚ) : RatPoint d →+ GeomPoint d :=
  Point.baseChange (W' := (curve d).toAffine) ℚ (AlgebraicClosure ℚ)

theorem rationalEmbedding_injective (d : ℚ) : Function.Injective (rationalEmbedding d) :=
  Point.map_injective (W' := (curve d).toAffine) (Algebra.ofId ℚ (AlgebraicClosure ℚ))

noncomputable def rationalSubgroup (d : ℚ) : AddSubgroup (GeomPoint d) :=
  (rationalEmbedding d).range

theorem geometric_rat_three {d : ℚ} (hd : d ≠ 0) (nc : ¬ ∃ t : ℚ, d=t^3)
    (P : GeomPoint d) (hp : P ∈ rationalSubgroup d) (kill : (3 : ℕ) • P = 0) : P = 0 := by
  obtain ⟨Q,rfl⟩ := hp
  rw [← map_nsmul,← map_zero (rationalEmbedding d)] at kill
  rw [rational_three_trivial hd nc Q (rationalEmbedding_injective d kill),map_zero]

theorem geometric_rat_two_card {d : ℚ} (hd : d ≠ 0) :
    ((rationalSubgroup d : Set (GeomPoint d)) ∩ torsion 2).ncard =
      if ∃ t : ℚ, d = 2*t^3 then 2 else 1 := by
  classical
  have eq : ((rationalSubgroup d : Set (GeomPoint d)) ∩ torsion 2) =
      (rationalEmbedding d) '' torsion 2 := by
    ext P
    constructor
    · rintro ⟨⟨Q,rfl⟩,kill⟩
      change (2 : ℕ) • rationalEmbedding d Q = 0 at kill
      rw [← map_nsmul,← map_zero (rationalEmbedding d)] at kill
      exact ⟨Q,rationalEmbedding_injective d kill,rfl⟩
    · rintro ⟨Q,kill,rfl⟩
      change (2 : ℕ) • Q = 0 at kill
      exact ⟨⟨Q,rfl⟩,by change (2 : ℕ) • rationalEmbedding d Q = 0; rw [← map_nsmul,kill,map_zero]⟩
  rw [eq,Set.ncard_image_of_injective _ (rationalEmbedding_injective d),rational_two_card hd]

theorem geometric_rat_two_le {d : ℚ} (hd : d ≠ 0) :
    ((rationalSubgroup d : Set (GeomPoint d)) ∩ torsion 2).ncard ≤ 2 := by
  classical
  rw [geometric_rat_two_card hd]
  split <;> decide

/-- The residual divisor data on one noncubic diagonal factor. -/
def CubicDivisorIdentity (limit : ℕ) : Prop :=
  ∃ d : ℚ, d ≠ 0 ∧ (¬ ∃ t : ℚ, d = t^3) ∧
    MultiplicationData (GeomPoint d) ∧ DivisorIdentity (rationalSubgroup d) limit

theorem no_cubic_divisor_identity {limit : ℕ} (h : limit ≤ 5) : ¬ CubicDivisorIdentity limit := by
  rintro ⟨d,hd,nc,geo,id⟩
  exact no_divisor_identity geo (rationalSubgroup d) (geometric_rat_three hd nc) h
    (fun _ => geometric_rat_two_le hd) id

#print axioms projective_change
#print axioms projective_inverse
#print axioms rational_three_trivial
#print axioms rational_two_card
#print axioms variable_change_iff
#print axioms cube_descends_quadratic
#print axioms geometric_rat_three
#print axioms geometric_rat_two_card
#print axioms no_cubic_divisor_identity

end OMA.SemiMagicCubes.WholeSquareMixedCubicTorsion
