import WholeSquareAxialRelationBudget

/-! Physical-strip application and the largest-gap doubling obstruction. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialRelationGrid

open WeierstrassCurve
open WholeSquareAxialHeightBridge
open WholeSquareAxialRelationBudget (lower upper rhoBound canonical_ge_lower uniform_ratio)
open WholeSquareAxialSecantHeight (form)
open ResearchClaims (Grid SortedRootGrid)
open WholeSquareBiaxialDescent (Axis axisGap jointDen jointDen_dvd)
open WholeSquareIntegralTwist (Models Q)

theorem same_pair_of_rep {D a b x y : ℚ} (dn : D≠0) {P : Point D}
    (h : Rep P a b) (k : Rep P x y) (gap : b^3-a^3=D) (gap' : y^3-x^3=D) :
    a=x ∧ b=y := by
  obtain ⟨s,sn,hs⟩ := h
  obtain ⟨t,_,ht⟩ := k
  obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj (hs.symm.trans ht)
  have f : s^3*D=t^3*D := calc
    _ = (s*b)^3-(s*a)^3 := by rw [←gap]; ring
    _ = (t*y)^3-(t*x)^3 := by rw [eq₁,eq₂]
    _ = _ := by rw [←gap']; ring
  have st : s=t := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    (mul_right_cancel₀ dn f)
  subst t
  exact ⟨mul_left_cancel₀ sn eq₁,mul_left_cancel₀ sn eq₂⟩

theorem neg_rep {D a b : ℚ} {P : Point D} (h : Rep P a b) : Rep (-P) (-b) (-a) := by
  obtain ⟨t,tn,tr⟩ := h
  cases P with
  | zero =>
      change Rep (-(0 : Point D)) (-b) (-a)
      rw [neg_zero]
      refine ⟨-t,neg_ne_zero.mpr tn,?_⟩
      simpa only [raw,Prod.swap,neg_mul_neg] using congrArg Prod.swap tr
  | some X Y ns =>
      rw [Affine.Point.neg_some]
      refine ⟨t,tn,?_⟩
      change ((E D).negY X Y-36*D,(E D).negY X Y+36*D) = _
      rw [ExclusiveDiagonalReduction.negY_c]
      change (Y-36*D,Y+36*D) = (t*a,t*b) at tr
      obtain ⟨e,f⟩ := Prod.mk.inj tr
      apply Prod.ext
      · change -Y-36*D=t*(-b)
        linear_combination -f
      · change -Y+36*D=t*(-a)
        linear_combination -e

def doubleX (x y : ℚ) : ℚ := y*(2*x^3-y^3)/(x^3+y^3)
def doubleY (x y : ℚ) : ℚ := x*(2*y^3-x^3)/(x^3+y^3)

theorem pair_double_gap {x y : ℚ} (s : x^3+y^3≠0) :
    doubleY x y ^3-doubleX x y ^3=y^3-x^3 := by
  unfold doubleX doubleY
  rw [div_pow,div_pow,←sub_div,div_eq_iff (pow_ne_zero _ s)]
  ring

theorem pair_double_rep {D x y : ℚ} (dn : D≠0) {P : Point D} (h : Rep P x y)
    (s : x^3+y^3≠0) : Rep (P+P) (doubleX x y) (doubleY x y) := by
  obtain ⟨t,tn,tr⟩ := h
  obtain ⟨k,kn,kr⟩ := raw_double dn P
  rw [tr] at kr
  have f (a b : ℚ) : form (t*a) (t*b)=t^4*form a b := by unfold form; ring
  have x' : form y x = -(x^3+y^3)*doubleX x y := by unfold form doubleX; field_simp [s]; ring
  have y' : form x y = -(x^3+y^3)*doubleY x y := by unfold form doubleY; field_simp [s]; ring
  refine ⟨-(k*t^4*(x^3+y^3)),neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero kn (pow_ne_zero _ tn)) s),?_⟩
  simp only [f,x',y'] at kr
  rw [kr]
  apply Prod.ext <;> dsimp <;> ring

/-- On the positive branch, a double that remains positive lies entirely
below the original lower endpoint. A negative double cannot be positive. -/
theorem signed_double_cross {D x y u v : ℚ} (dp : 0<D) (xp : 0<x) (xy : x<y)
    (up : 0<u) (_uv : u<v) (gap : y^3-x^3=D) (other : v^3-u^3=D)
    {P Q : Point D} (h : Rep P x y) (k : Rep Q u v) :
    (Q=P+P → v<x) ∧ Q≠ -(P+P) := by
  have yp := xp.trans xy
  have pos : 0<x^3+y^3 := by positivity
  have f := pair_double_rep dp.ne' h pos.ne'
  have gap' := (pair_double_gap pos.ne').trans gap
  have xc : x^3<y^3 := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) xy
  have yc : 0< doubleY x y := by
    unfold doubleY
    exact div_pos (mul_pos xp (by linarith [pow_pos yp 3])) pos
  constructor
  · intro eq
    rw [eq] at k
    obtain ⟨ha,hb⟩ := same_pair_of_rep dp.ne' k f other gap'
    have cx : 0 < doubleX x y := by simpa [ha] using up
    change 0 < y*(2*x^3-y^3)/(x^3+y^3) at cx
    have pc : 0 < y*(2*x^3-y^3) := by simpa using (lt_div_iff₀ pos).mp cx
    have pc' : 0<2*x^3-y^3 := pos_of_mul_pos_right pc yp.le
    rw [hb]
    unfold doubleY
    apply (div_lt_iff₀ pos).mpr
    nlinarith only [mul_pos xp pc']
  · intro eq
    have e : -Q=P+P := by rw [eq,neg_neg]
    have k' := neg_rep k
    rw [e] at k'
    have negGap : (-u)^3-(-v)^3=D := by linear_combination other
    obtain ⟨_,hb⟩ := same_pair_of_rep dp.ne' k' f negGap gap'
    linarith only [yc,up,hb]

theorem no_double_if_span {D x y u v : ℚ} (dp : 0<D) (xp : 0<x) (xy : x<y)
    (up : 0<u) (uv : u<v) (gap : y^3-x^3=D) (other : v^3-u^3=D) (span : x^3-u^3≤D)
    {P Q : Point D} (h : Rep P x y) (k : Rep Q u v) :
    Q≠ P+P ∧ Q≠ -(P+P) := by
  obtain ⟨cross,neg⟩ := signed_double_cross dp xp xy up uv gap other h k
  refine ⟨?_,neg⟩
  intro e
  have lt := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (cross e)
  linarith only [lt,span,other]

/-- Every distinct triple in {1,2,3,4} has a sum relation or a doubled pair. -/
theorem small_positive_profile {a b c : ℤ} (pa : 0<a) (pb : 0<b) (pc : 0<c)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (sa : a≠b+c) (sb : b≠a+c) (sc : c≠a+b)
    (a2b : a≠2*b) (b2a : b≠2*a) (a2c : a≠2*c) (c2a : c≠2*a)
    (b2c : b≠2*c) (c2b : c≠2*b) : 5≤a ∨ 5≤b ∨ 5≤c := by
  omega

/-- The lower endpoint on the indicated strip in its transverse position. -/
def start (g : Grid ℤ) (s : Axis) (j : Fin 3) : ℤ :=
  s.elim (fun r => g (indexPair r).1 j) (fun r => g j (indexPair r).1)

/-- The upper endpoint on the indicated strip in its transverse position. -/
def finish (g : Grid ℤ) (s : Axis) (j : Fin 3) : ℤ :=
  s.elim (fun r => g (indexPair r).2 j) (fun r => g j (indexPair r).2)

theorem ordered_endpoints {g : Grid ℤ} (hg : SortedRootGrid g) (s : Axis) (j : Fin 3) :
    0 < start g s j ∧ start g s j < finish g s j := by
  have lt : ∀ r : Fin 3, (indexPair r).1 < (indexPair r).2 := by decide
  cases s with
  | inl r => exact ⟨hg.2.1 _ _, hg.2.2.2.1 j (lt r)⟩
  | inr r => exact ⟨hg.2.1 _ _, hg.2.2.1 j (lt r)⟩

theorem physical_gap {g : Grid ℤ} (hg : SortedRootGrid g) (s : Axis) (j : Fin 3) :
    finish g s j ^ 3 - start g s j ^ 3 = axisGap g s := by
  cases s with
  | inl r =>
    change g (indexPair r).2 j ^ 3 - g (indexPair r).1 j ^ 3 =
      g (indexPair r).2 0 ^ 3 - g (indexPair r).1 0 ^ 3
    linarith only [AxialSearch.rectangle hg (indexPair r).1 (indexPair r).2 0 j]
  | inr r =>
    change g j (indexPair r).2 ^ 3 - g j (indexPair r).1 ^ 3 =
      g 0 (indexPair r).2 ^ 3 - g 0 (indexPair r).1 ^ 3
    linarith only [AxialSearch.rectangle hg 0 j (indexPair r).1 (indexPair r).2]

theorem physical_class_ge_three {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) (s : Axis) :
    3 ≤ M.d s := by
  obtain ⟨xp,xy⟩ := ordered_endpoints hg s 0
  have e := (physical_gap hg s 0).trans (M.gap s)
  have e' : (finish g s 0 : ℚ)^3 - (start g s 0 : ℚ)^3 = (M.d s : ℚ)*(M.m s : ℚ)^3 := by
    exact_mod_cast e
  obtain ⟨n₁,n₂⟩ := WholeSquareAxialSecantLattice.small_twists
    (show (0:ℚ) < start g s 0 by exact_mod_cast xp)
    (show (0:ℚ) < finish g s 0 by exact_mod_cast xp.trans xy)
    (show (0:ℚ) < M.m s by exact_mod_cast M.mp s)
  by_contra! h
  have small : M.d s = 1 ∨ M.d s = 2 := by have := M.dp s; omega
  rcases small with small|small
  · apply n₁
    simpa [small] using e'
  · apply n₂
    simpa [small] using e'

def stripMark {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) (s : Axis) (j : Fin 3) :
    Point (M.d s) :=
  scaledMark (M.dp s) (M.mp s) ((physical_gap hg s j).trans (M.gap s))

theorem strip_mark_ne_zero {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) (s : Axis) (j : Fin 3) :
    stripMark hg M s j ≠ 0 := by
  intro h
  cases h

/-- The physical marks are distinct up to sign on every strip. -/
theorem strip_marks_distinct {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) (s : Axis)
    {i j : Fin 3} (ij : i ≠ j) :
    stripMark hg M s i ≠ stripMark hg M s j ∧ stripMark hg M s i ≠ -stripMark hg M s j := by
  have mp : (0:ℚ) < M.m s := by exact_mod_cast M.mp s
  have dp : (0:ℚ) < M.d s := by exact_mod_cast M.dp s
  have gi := scaled_mark_gap (M.mp s) ((physical_gap hg s i).trans (M.gap s))
  have gj := scaled_mark_gap (M.mp s) ((physical_gap hg s j).trans (M.gap s))
  have ri : Rep (stripMark hg M s i) ((start g s i : ℚ)/M.m s) ((finish g s i : ℚ)/M.m s) :=
    marked_rep dp.ne' gi
  have rj : Rep (stripMark hg M s j) ((start g s j : ℚ)/M.m s) ((finish g s j : ℚ)/M.m s) :=
    marked_rep dp.ne' gj
  constructor
  · intro h
    rw [h] at ri
    obtain ⟨eq,_⟩ := same_pair_of_rep dp.ne' ri rj gi gj
    have eq' : (start g s i : ℚ) = (start g s j : ℚ) := by
      exact mul_right_cancel₀ (inv_ne_zero mp.ne') (by simpa only [div_eq_mul_inv] using eq)
    have E : start g s i = start g s j := by exact_mod_cast eq'
    cases s with
    | inl r => exact ij (hg.1 E).2
    | inr r => exact ij (hg.1 E).1
  · intro h
    rw [h] at ri
    have rev : (-((start g s j : ℚ)/M.m s))^3 - (-((finish g s j : ℚ)/M.m s))^3 = M.d s := by
      linear_combination gj
    obtain ⟨eq,_⟩ := same_pair_of_rep dp.ne' ri (neg_rep rj) gi rev
    have a : (0:ℚ) < (start g s i : ℚ)/M.m s :=
      div_pos (by exact_mod_cast (ordered_endpoints hg s i).1) mp
    obtain ⟨x,y⟩ := ordered_endpoints hg s j
    have b : (0:ℚ) < (finish g s j : ℚ)/M.m s := div_pos (by exact_mod_cast x.trans y) mp
    linarith only [a,b,eq]

/-- The same explicit ratio budget applies to all eighteen actual marks. -/
theorem physical_budget {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g) (s : Axis)
    {rho : ℝ} (rho0 : 0 ≤ rho) (cap : Real.log (axisGap g s) ≤ rho*Real.log (M.d s)) :
    (∀ p : Point (M.d s), p ≠ 0 →
      lower (M.d s) ≤ ratioCanonical (by have := M.dp s; positivity) p) ∧
    (∀ j, ratioCanonical (by have := M.dp s; positivity) (stripMark hg M s j) ≤
      rhoBound rho * lower (M.d s)) := by
  constructor
  · intro p nz
    exact canonical_ge_lower (physical_class_ge_three hg M s) (by decide : 0 < (1:ℕ))
      (M.free s) (by simp) (by have := M.dp s; positivity) nz
  · intro j
    obtain ⟨xp,xy⟩ := ordered_endpoints hg s j
    have h := ratioCanonical_mark_upper (M.dp s) (M.mp s)
      ((physical_gap hg s j).trans (M.gap s)) xp xy
    have e : ((finish g s j ^ 3 - start g s j ^ 3 : ℤ):ℝ) = axisGap g s :=
      congrArg (Int.cast : ℤ → ℝ) (physical_gap hg s j)
    rw [e] at h
    exact h.trans (uniform_ratio rho0 cap)

/-- A rank test imposing `K ≤ M/ell` pushes the core into a power-saving range. -/
theorem escape_log {d D K : ℝ} (kp : 0 < K) (h : K * lower d ≤ upper D) :
    Real.log d ≤ Real.log 12 + ((3/2)*Real.log D + Real.log 3)/K := by
  have l : (Real.log d - Real.log 12)/3 ≤ lower d := le_max_right _ _
  have z := (mul_le_mul_of_nonneg_left l kp.le).trans h
  suffices h' : Real.log d - Real.log 12 ≤ ((3/2)*Real.log D + Real.log 3)/K by
    linarith only [h']
  apply (le_div_iff₀ kp).mpr
  unfold upper at z
  nlinarith only [z]

private theorem floor_abs {a : ℤ} {R : ℝ} (Rp : 0 ≤ R) (h : (a:ℝ)^2 ≤ R^2) :
    |a| ≤ ⌊R⌋ := by
  apply Int.le_floor.mpr
  rw [Int.cast_abs]
  by_contra! bad
  have t := mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg (Rp.trans_lt bad) Rp)
  nlinarith only [t,h,sq_abs (a:ℝ)]

/-- The rank-two cofactor inequality rounded in the correct direction. -/
theorem rank_two_floor {a : ℤ} {L : ℝ} (Lp : 0 ≤ L) (h : 3*(a:ℝ)^2 ≤ 4*L^2) :
    |a| ≤ ⌊2*L/Real.sqrt 3⌋ := by
  have p := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)
  apply floor_abs (div_nonneg (by positivity) p.le)
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  nlinarith only [h]

/-- The rank-one gcd-reduced relation coefficients have a square-root budget. -/
theorem rank_one_floor {a : ℤ} {L : ℝ} (Lp : 0 ≤ L) (h : (a:ℝ)^2 ≤ L) :
    |a| ≤ ⌊Real.sqrt L⌋ := by
  apply floor_abs (Real.sqrt_nonneg _)
  rwa [Real.sq_sqrt Lp]

/-- A large mark on the generated line imposes the full squared-index cost. -/
theorem line_index_cost {ell V M : ℝ} (ellp : 0 < ell) (lev : ell ≤ V)
    {a k : ℤ} (kp : 0 ≤ k) (ka : k ≤ |a|) (h : V*(a:ℝ)^2 ≤ M) :
    (k:ℝ)^2*ell ≤ M := by
  have S : (k:ℝ)^2 ≤ (a:ℝ)^2 := by
    have ka' : (k:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast ka
    simpa only [sq_abs] using pow_le_pow_left₀ (by exact_mod_cast kp : (0:ℝ) ≤ k) ka' 2
  calc
    (k:ℝ)^2*ell ≤ (a:ℝ)^2*ell := mul_le_mul_of_nonneg_right S ellp.le
    _ ≤ (a:ℝ)^2*V := mul_le_mul_of_nonneg_left lev (sq_nonneg _)
    _ ≤ M := by simpa only [mul_comm] using h

/-- The three supplied C7 pairs have the same gap and pass the largest-span test. -/
theorem C7_span_control :
    (3043724:ℤ)^3-1521862^3 = 7*1521862^3 ∧
    (2923577:ℤ)^3-680833^3 = 7*1521862^3 ∧
    (3430298:ℤ)^3-2503516^3 = 7*1521862^3 ∧
    (2503516:ℤ)^3-680833^3 < 7*1521862^3 := by norm_num

private def C7 (x y : ℚ) (gap : y^3-x^3=7) : Point 7 := marked (by norm_num) gap

/-- The supplied C7 control consists of the signed indices 1, -3, 5 in
actual Weierstrass group coordinates. -/
theorem C7_group_control :
    let G := C7 1 2 (by norm_num)
    C7 (17/38) (73/38) (by norm_num) = -((3:ℕ) • G) ∧
      C7 (65882/40049) (90271/40049) (by norm_num) = (5:ℕ) • G := by
  let G := C7 1 2 (by norm_num)
  let P₂ := C7 (-4/3) (5/3) (by norm_num)
  let P₄ := C7 (-1265/183) (-1256/183) (by norm_num)
  let P₃ := C7 (17/38) (73/38) (by norm_num)
  let P₅ := C7 (65882/40049) (90271/40049) (by norm_num)
  have two : G+G=P₂ := by
    dsimp only [G,P₂,C7,marked]
    rw [Affine.Point.add_self_of_Y_ne (by
      rw [ExclusiveDiagonalReduction.negY_c]
      norm_num [markedY])]
    simp only [Affine.Point.some.injEq]
    rw [Affine.slope_of_Y_ne rfl (by rw [ExclusiveDiagonalReduction.negY_c] <;> norm_num [markedY])]
    norm_num [ExclusiveDiagonalReduction.negY_c, ExclusiveDiagonalReduction.addX_c,
      ExclusiveDiagonalReduction.addY_c, ExclusiveDiagonalMW.curve_a₁,
      ExclusiveDiagonalMW.curve_a₂, ExclusiveDiagonalMW.curve_a₄, markedX, markedY]
  have four : P₂+P₂=P₄ := by
    dsimp only [P₂,P₄,C7,marked]
    rw [Affine.Point.add_self_of_Y_ne (by
      rw [ExclusiveDiagonalReduction.negY_c]
      norm_num [markedY])]
    simp only [Affine.Point.some.injEq]
    rw [Affine.slope_of_Y_ne rfl (by rw [ExclusiveDiagonalReduction.negY_c] <;> norm_num [markedY])]
    norm_num [ExclusiveDiagonalReduction.negY_c, ExclusiveDiagonalReduction.addX_c,
      ExclusiveDiagonalReduction.addY_c, ExclusiveDiagonalMW.curve_a₁,
      ExclusiveDiagonalMW.curve_a₂, ExclusiveDiagonalMW.curve_a₄, markedX, markedY]
  have three : G+P₂ = -P₃ := by
    dsimp only [G,P₂,P₃,C7,marked]
    rw [Affine.Point.add_of_X_ne (by norm_num [markedX]), Affine.Point.neg_some]
    simp only [Affine.Point.some.injEq]
    rw [Affine.slope_of_X_ne (by norm_num [markedX])]
    norm_num [ExclusiveDiagonalReduction.negY_c, ExclusiveDiagonalReduction.addX_c,
      ExclusiveDiagonalReduction.addY_c, markedX, markedY]
  have five : G+P₄=P₅ := by
    dsimp only [G,P₄,P₅,C7,marked]
    rw [Affine.Point.add_of_X_ne (by norm_num [markedX])]
    simp only [Affine.Point.some.injEq]
    rw [Affine.slope_of_X_ne (by norm_num [markedX])]
    norm_num [ExclusiveDiagonalReduction.addX_c, ExclusiveDiagonalReduction.addY_c, markedX, markedY]
  change P₃ = -((3:ℕ) • G) ∧ P₅ = (5:ℕ) • G
  rw [← two] at three four
  rw [← four] at five
  constructor
  · rw [← neg_neg P₃, ← three]
    abel
  · rw [← five]
    abel

/-- The six actual denominator budgets expressed in logarithmic form. -/
theorem grid_denominator_log {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (M : Models g) :
    12*Real.log (g 2 2) < (∑ s, Real.log (M.d s)) + 4*Real.log (Q M) := by
  have h := WholeSquareBiaxialDescent.cubefree_height hg prim M.d M.m M.mp M.dp M.free M.gap
  have h' : (g 2 2 : ℝ)^12 < (∏ s, (M.d s:ℝ))*(Q M : ℝ)^4 := by
    unfold Q
    exact_mod_cast h
  have zp : (0:ℝ) < g 2 2 := by exact_mod_cast hg.2.1 2 2
  have dp (s : Axis) : 0 < (M.d s : ℝ) := by have := M.dp s; positivity
  have qp : (0:ℝ) < Q M := by
    unfold Q
    have hp : ∀ s, 0 < jointDen g s (M.m s) :=
      fun s => Nat.pos_of_dvd_of_pos (jointDen_dvd g s _) (M.mp s)
    exact_mod_cast (Finset.prod_pos fun i _ => hp i)
  have l := Real.log_lt_log (pow_pos zp 12) h'
  rw [Real.log_pow, Real.log_mul (Finset.prod_pos fun i _ => dp i).ne'
    (pow_pos qp 4).ne', Real.log_pow, Real.log_prod (fun i _ => (dp i).ne')] at l
  norm_num at l ⊢
  exact l

/-- Affine upper bounds for the six logarithmic cores give a joint floor,
allowing different tests on different strips. -/
theorem grid_denominator_budget {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (M : Models g) (a b : Axis → ℝ)
    (cap : ∀ s, Real.log (M.d s) ≤ a s + b s * Real.log (g 2 2)) :
    (3 - (∑ s, b s)/4) * Real.log (g 2 2) - (∑ s, a s)/4 < Real.log (Q M) := by
  have add := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => cap s)
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at add
  have gt := grid_denominator_log hg prim M
  linarith only [add,gt]

/-- The starts of a largest axial gap span at most that gap in cube values. -/
theorem largest_span {g : Grid ℤ} (hg : SortedRootGrid g) (s : Axis)
    (largest : ∀ t, axisGap g t ≤ axisGap g s) (i j : Fin 3) :
    start g s i ^ 3 - start g s j ^ 3 ≤ axisGap g s := by
  have mi : i ≤ 2 := by omega
  have mj : 0 ≤ j := Fin.zero_le j
  have cube := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
  cases s with
  | inl r =>
    let a := (indexPair r).1
    have outer := physical_gap hg (.inr 1) a
    change g a 2 ^ 3 - g a 0 ^ 3 = axisGap g (.inr 1) at outer
    change g a i ^ 3 - g a j ^ 3 ≤ _
    apply (sub_le_sub (cube ((hg.2.2.1 a).monotone mi))
      (cube ((hg.2.2.1 a).monotone mj))).trans
    rw [outer]
    exact largest (.inr 1)
  | inr r =>
    let a := (indexPair r).1
    have outer := physical_gap hg (.inl 1) a
    change g 2 a ^ 3 - g 0 a ^ 3 = axisGap g (.inl 1) at outer
    change g i a ^ 3 - g j a ^ 3 ≤ _
    apply (sub_le_sub (cube ((hg.2.2.2.1 a).monotone mi))
      (cube ((hg.2.2.2.1 a).monotone mj))).trans
    rw [outer]
    exact largest (.inl 1)

/-- The height cut from doubled pairs uses the same points as the rank test. -/
theorem physical_largest_no_double {g : Grid ℤ} (hg : SortedRootGrid g) (M : Models g)
    (s : Axis) (largest : ∀ t, axisGap g t ≤ axisGap g s) (i j : Fin 3) :
    stripMark hg M s j ≠ stripMark hg M s i + stripMark hg M s i ∧
    stripMark hg M s j ≠ -(stripMark hg M s i + stripMark hg M s i) := by
  have mp : (0:ℚ) < M.m s := by exact_mod_cast M.mp s
  have dp : (0:ℚ) < M.d s := by exact_mod_cast M.dp s
  have I := ordered_endpoints hg s i
  have J := ordered_endpoints hg s j
  have gi := scaled_mark_gap (M.mp s) ((physical_gap hg s i).trans (M.gap s))
  have gj := scaled_mark_gap (M.mp s) ((physical_gap hg s j).trans (M.gap s))
  have span : ((start g s i : ℚ)/M.m s)^3 - ((start g s j : ℚ)/M.m s)^3 ≤ M.d s := by
    rw [div_pow,div_pow,←sub_div,div_le_iff₀ (pow_pos mp 3)]
    exact_mod_cast (largest_span hg s largest i j).trans_eq (M.gap s)
  exact no_double_if_span dp (div_pos (by exact_mod_cast I.1) mp)
    ((div_lt_div_iff_of_pos_right mp).mpr (by exact_mod_cast I.2))
    (div_pos (by exact_mod_cast J.1) mp)
    ((div_lt_div_iff_of_pos_right mp).mpr (by exact_mod_cast J.2)) gi gj span
    (marked_rep dp.ne' gi) (marked_rep dp.ne' gj)

/-- Every gap is smaller than the cube of the largest root. -/
theorem gap_lt_top_cube {g : Grid ℤ} (hg : SortedRootGrid g) (s : Axis) :
    axisGap g s < (g 2 2)^3 := by
  have Z (i j : Fin 3) : g i j ≤ g 2 2 :=
    ((hg.2.2.2.1 j).monotone (by omega : i ≤ 2)).trans
      ((hg.2.2.1 2).monotone (by omega : j ≤ 2))
  have u : finish g s 0 ≤ g 2 2 := by cases s <;> exact Z _ _
  have l := (ordered_endpoints hg s 0).1
  rw [← physical_gap hg s 0]
  exact (sub_lt_self _ (pow_pos l 3)).trans_le
    ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone u)

/-- On a primitive full grid, all six high-ratio cores debit the same
product of *actual* affine denominators. -/
theorem grid_denominator_ratio {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (M : Models g) :
    (3 - (3/4) * ∑ s, Real.log (M.d s) / Real.log (axisGap g s)) * Real.log (g 2 2)
      < Real.log (Q M) := by
  have bound (s : Axis) : Real.log (M.d s) ≤
      (3 * Real.log (g 2 2)) * (Real.log (M.d s) / Real.log (axisGap g s)) := by
    have dp : (1:ℝ) < M.d s := by have := physical_class_ge_three hg M s; exact_mod_cast (by omega : 1 < M.d s)
    have gap : (1:ℝ) < axisGap g s := by
      rw [M.gap]
      push_cast
      have m1 : (1:ℝ) ≤ M.m s := by have := M.mp s; exact_mod_cast (by omega : 1 ≤ M.m s)
      exact dp.trans_le (le_mul_of_one_le_right (by positivity) (one_le_pow₀ m1))
    have A := Real.log_pos dp
    have B := Real.log_pos gap
    have lg := Real.log_lt_log (zero_lt_one.trans gap)
      (show (axisGap g s:ℝ) < (g 2 2:ℝ)^3 by exact_mod_cast gap_lt_top_cube hg s)
    rw [Real.log_pow] at lg
    norm_num at lg
    calc
      Real.log (M.d s) = Real.log (axisGap g s) *
          (Real.log (M.d s) / Real.log (axisGap g s)) := by field_simp [B.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right lg.le (div_nonneg A.le B.le)
  have add := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => bound s)
  rw [← Finset.mul_sum] at add
  have gt := grid_denominator_log hg prim M
  linarith only [add,gt]

end OMA.SemiMagicCubes.WholeSquareAxialRelationGrid

open OMA.SemiMagicCubes.WholeSquareAxialRelationGrid
#print axioms same_pair_of_rep
#print axioms neg_rep
#print axioms pair_double_gap
#print axioms pair_double_rep
#print axioms signed_double_cross
#print axioms no_double_if_span
#print axioms small_positive_profile
#print axioms ordered_endpoints
#print axioms physical_gap
#print axioms physical_class_ge_three
#print axioms strip_mark_ne_zero
#print axioms strip_marks_distinct
#print axioms physical_budget
#print axioms escape_log
#print axioms rank_two_floor
#print axioms rank_one_floor
#print axioms line_index_cost
#print axioms C7_span_control
#print axioms C7_group_control
#print axioms grid_denominator_log
#print axioms grid_denominator_budget
#print axioms largest_span
#print axioms physical_largest_no_double
#print axioms gap_lt_top_cube
#print axioms grid_denominator_ratio
