import CubeProgressions

/-! Opposite-direction subtraction at the four normalized taxicab crossings. -/
namespace OMA.SemiMagicCubes.WholeSquareCrossedSubtraction

open scoped BigOperators

private theorem cube_mono : StrictMono (fun x : ℚ => x^3) :=
  Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)

structure Crossing (x y w : ℚ) : Prop where
  x_pos : 0 < x
  x_lt : x < 1
  y_pos : 0 < y
  y_lt : y < 1
  w_pos : 0 < w
  cubes : x^3+y^3=1+w^3

theorem Crossing.swap {x y w : ℚ} (h : Crossing x y w) : Crossing y x w :=
  ⟨h.y_pos,h.y_lt,h.x_pos,h.x_lt,h.w_pos,by linarith [h.cubes]⟩

/-- Slope of the chord from the tested point `(y,w)` to the negative
    of the flex-based anchor `(1,x)` on the difference cubic. -/
def slope (x y w : ℚ) : ℚ := (1+w)/(x+y)

def thirdX (m x y : ℚ) : ℚ := 3*m^2*(m*x-1)/(1-m^3)+x-y
def thirdY (m x y : ℚ) : ℚ := m*thirdX m x y + (m*x-1)

/-- The projective difference-cubic inverse swaps the coordinates and
    negates both. Thus `P-B` has crossing coordinate `-thirdX`. -/
def subtraction (x y w : ℚ) : ℚ × ℚ :=
  (-thirdY (slope x y w) x y, -thirdX (slope x y w) x y)

def involution (x y w : ℚ) : ℚ × ℚ :=
  (thirdX (slope x y w) x y, thirdY (slope x y w) x y)

theorem slope_swap (x y w : ℚ) : slope x y w = slope y x w := by
  simp [slope, add_comm x y]

theorem slope_mul {x y w : ℚ} (h : Crossing x y w) : slope x y w*(x+y)=1+w :=
  div_mul_cancel₀ _ (add_pos h.x_pos h.y_pos).ne'

theorem slope_bounds {x y w : ℚ} (h : Crossing x y w) : 0<slope x y w ∧ slope x y w<1 := by
  have cy : y^3 < 1 := by simpa using cube_mono h.y_lt
  have wx : w<x := cube_mono.lt_iff_lt.mp (by linarith [h.cubes])
  have eq : (1+w-x)^3-y^3 = -3*(1+w)*(x-w)*(1-x) := by
    linear_combination -h.cubes
  have sp : 0 < 1+w := add_pos (by norm_num) h.w_pos
  have neg := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num : (-3:ℚ)<0) sp)
      (sub_pos.mpr wx)) (sub_pos.mpr h.x_lt)
  have lt : 1+w-x<y := cube_mono.lt_iff_lt.mp (by linarith only [eq,neg])
  have den := add_pos h.x_pos h.y_pos
  exact ⟨div_pos sp den,(div_lt_iff₀ den).mpr (by linarith)⟩

private theorem denominator_pos {x y w : ℚ} (h : Crossing x y w) :
    0 < 1-(slope x y w)^3 := by
  have eq := cube_mono (slope_bounds h).2
  norm_num at eq
  linarith

private def weight (m b x y : ℚ) : ℚ := 3*m^2*b+(1-m^3)*(x-y)

/-- The constant term of the chord cubic after using the two known roots. -/
private theorem constant_term {m b x y d : ℚ} (hx : 0<x) (hy : 0<y)
    (f : y^3-(m*y+b)^3-d=0) (g : (-x)^3-(m*(-x)+b)^3-d=0) :
    -b^3-d = x*y*weight m b x y := by
  have equ : (x+y)*((-b^3-d)-x*y*weight m b x y)=0 := by
    unfold weight
    linear_combination x*f+y*g
  exact sub_eq_zero.mp ((mul_eq_zero.mp equ).resolve_left (add_pos hx hy).ne')

private theorem chord_factor {m b x y d : ℚ} (hx : 0<x) (hy : 0<y)
    (f : y^3-(m*y+b)^3-d=0) (g : (-x)^3-(m*(-x)+b)^3-d=0) (z : ℚ) :
    z^3-(m*z+b)^3-d = (z+x)*(z-y)*((1-m^3)*z-weight m b x y) := by
  have c := constant_term hx hy f g
  have hlin : y*(-3*m*b^2+(1-m^3)*x*y+weight m b x y*(x-y))=0 := by
    unfold weight at *
    linear_combination f-c
  have l := (mul_eq_zero.mp hlin).resolve_left hy.ne'
  unfold weight at *
  linear_combination z*l+c

private theorem chordInputs {x y w : ℚ} (h : Crossing x y w) :
    let m := slope x y w
    let b := m*x-1
    let d := 1-x^3
    y^3-(m*y+b)^3-d=0 ∧ (-x)^3-(m*(-x)+b)^3-d=0 := by
  dsimp only
  have l : slope x y w*y+(slope x y w*x-1)=w := by
    linarith only [slope_mul h, mul_add (slope x y w) x y]
  constructor
  · rw [l]
    linarith only [h.cubes]
  · have eq : slope x y w*(-x)+(slope x y w*x-1) = -1 := by ring
    rw [eq]
    ring

private theorem weight_eq {m x y : ℚ} (hd : 1-m^3≠0) :
    (1-m^3)*thirdX m x y=weight m (m*x-1) x y := by
  unfold thirdX weight
  field_simp [hd]
  ring

/-- The chord formulas really stay on the original difference cubic. -/
theorem subtraction_on_cubic {x y w : ℚ} (h : Crossing x y w) :
    (subtraction x y w).1^3-(subtraction x y w).2^3=1-x^3 := by
  obtain ⟨f,g⟩ := chordInputs h
  have k := chord_factor h.x_pos h.y_pos f g (thirdX (slope x y w) x y)
  rw [weight_eq (denominator_pos h).ne',sub_self,mul_zero] at k
  unfold subtraction thirdY
  dsimp only
  linear_combination k

/-- The exact discrepancy of the two proposed corner roots under subtraction. -/
theorem subtract_difference {m x y : ℚ} (hn : 1-m^3≠0) :
    -thirdX m x y - (-thirdX m y x)=(2+m^3)*(y-x)/(1-m^3) := by
  unfold thirdX
  field_simp [hn]
  ring

/-- The companion discrepancy for the involution `B-P`. -/
theorem involution_difference {m x y : ℚ} (hn : 1-m^3≠0) :
    thirdY m x y-thirdY m y x=3*m*(x-y)/(1-m^3) := by
  unfold thirdY thirdX
  field_simp [hn]
  ring

theorem subtraction_agrees_iff {x y w : ℚ} (h : Crossing x y w) :
    (subtraction x y w).2=(subtraction y x w).2 ↔ x=y := by
  let m := slope x y w
  have nd := (denominator_pos h).ne'
  have mp : 0 < m := (slope_bounds h).1
  constructor
  · intro eq
    have e := sub_eq_zero.mpr eq
    change -thirdX (slope x y w) x y - (-thirdX (slope y x w) y x) = 0 at e
    rw [← slope_swap x y w, subtract_difference nd] at e
    have nz : 2+m^3≠0 := (by positivity : 0<2+m^3).ne'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right nd)).resolve_left nz)).symm
  · rintro rfl
    rfl

theorem involution_agrees_iff {x y w : ℚ} (h : Crossing x y w) :
    (involution x y w).2=(involution y x w).2 ↔ x=y := by
  let m := slope x y w
  have nd := (denominator_pos h).ne'
  have mp : 0 < m := (slope_bounds h).1
  constructor
  · intro eq
    have e := sub_eq_zero.mpr eq
    change thirdY (slope x y w) x y-thirdY (slope y x w) y x = 0 at e
    rw [← slope_swap x y w, involution_difference nd] at e
    have nz : 3*m≠0 := (by positivity : 0<3*m).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right nd)).resolve_left nz)
  · rintro rfl
    rfl

/-- The chord through the signed anchor has both third coordinates negative
    throughout the positive maximal-corner chart. -/
theorem involution_negative {x y w : ℚ} (h : Crossing x y w) :
    (involution x y w).1<0 ∧ (involution x y w).2<0 := by
  let m := slope x y w
  have mp : 0 < m := (slope_bounds h).1
  have m1 : m < 1 := (slope_bounds h).2
  have ld : 0 < 1-m^3 := denominator_pos h
  have wx : w<y := by
    have x3 : x^3<1 := by simpa using cube_mono h.x_lt
    exact cube_mono.lt_iff_lt.mp (by linarith only [x3,h.cubes])
  have hA : (1-x)^3<1-x^3 := by
    have pos := mul_pos (mul_pos (by norm_num : (0:ℚ)<3) h.x_pos) (sub_pos.mpr h.x_lt)
    nlinarith only [pos]
  have hB : (y-w)^3<1-x^3 := by
    have pos := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℚ)<3) h.y_pos) h.w_pos) (sub_pos.mpr wx)
    nlinarith only [pos,h.cubes]
  have maxLt : (max (1-x) (y-w))^3<1-x^3 := by
    rcases le_total (1-x) (y-w) with A|B
    · simpa only [max_eq_right A] using hB
    · simpa only [max_eq_left B] using hA
  have avg : (1-m*x)*(x+y)=y*(1-x)+x*(y-w) := by
    change (1-slope x y w*x)*(x+y)=_
    linear_combination -x*slope_mul h
  have cap : 1-m*x ≤ max (1-x) (y-w) := by
    by_contra! contra
    have cut := mul_lt_mul_of_pos_right contra (add_pos h.x_pos h.y_pos)
    rw [avg] at cut
    have r := mul_le_mul_of_nonneg_left (le_max_left (1-x) (y-w)) h.y_pos.le
    have s := mul_le_mul_of_nonneg_left (le_max_right (1-x) (y-w)) h.x_pos.le
    nlinarith only [cut,r,s]
  have b3 : (1-m*x)^3<1-x^3 := (cube_mono.monotone cap).trans_lt maxLt
  obtain ⟨f,g⟩ := chordInputs h
  have c := constant_term h.x_pos h.y_pos f g
  change -(m*x-1)^3-(1-x^3)=x*y*weight m (m*x-1) x y at c
  have sneg : thirdX m x y<0 := by
    by_contra! n
    have q := mul_nonneg (mul_pos (mul_pos h.x_pos h.y_pos) ld).le n
    rw [mul_assoc (x*y),weight_eq ld.ne'] at q
    nlinarith only [c,q,b3]
  have bneg : m*x-1<0 := by
    have lt := mul_lt_mul_of_pos_right m1 h.x_pos
    linarith only [lt,h.x_lt]
  exact ⟨sneg,add_neg (mul_neg_of_pos_of_neg mp sneg) bneg⟩

theorem mixed_no_agreement {x y w : ℚ} (h : Crossing x y w) :
    (subtraction x y w).2 ≠ (involution y x w).2 := by
  have subPos : 0 < (subtraction x y w).2 := neg_pos.mpr (involution_negative h).1
  exact ne_of_gt ((involution_negative h.swap).2.trans subPos)

/-- At the apparent exceptional diagonal the three distinct positive cubes
    would be in arithmetic progression. -/
theorem crossing_off_diagonal {x y w : ℚ} (h : Crossing x y w) : x≠y := by
  intro eq
  subst y
  have x3 : x^3<1 := by simpa using cube_mono h.x_lt
  have wx : w<x := cube_mono.lt_iff_lt.mp (by linarith only [x3,h.cubes])
  exact CubeProgressions.no_positive_rational_cube_progression h.w_pos wx h.x_lt
    (by norm_num; linarith only [h.cubes])

/-- All four crossings cannot simultaneously supply one corner per cell
    by subtracting both flex-based anchors in the common normalization. -/
theorem no_four_subtractions {x y : Fin 2 → ℚ} {w : Fin 2 → Fin 2 → ℚ}
    (cross : ∀ i j, Crossing (x i) (y j) (w i j)) :
    ¬ ∀ i j, (subtraction (x i) (y j) (w i j)).2 = (subtraction (y j) (x i) (w i j)).2 := by
  intro glue
  exact crossing_off_diagonal (cross 0 0) ((subtraction_agrees_iff (cross 0 0)).mp (glue 0 0))

theorem no_four_involutions {x y : Fin 2 → ℚ} {w : Fin 2 → Fin 2 → ℚ}
    (cross : ∀ i j, Crossing (x i) (y j) (w i j)) :
    ¬ ∀ i j, (involution (x i) (y j) (w i j)).2 = (involution (y j) (x i) (w i j)).2 := by
  intro glue
  exact crossing_off_diagonal (cross 0 0) ((involution_agrees_iff (cross 0 0)).mp (glue 0 0))

/-- The two actual ordered compositions on a single cubic surface have
    different first coordinates at the primitive taxicab identity 1729. -/
def horizontal (p : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (p.1,subtraction p.1 p.2.1 p.2.2)

def vertical (p : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  ((subtraction p.2.1 p.1 p.2.2).1,p.2.1,(subtraction p.2.1 p.1 p.2.2).2)

def regular (p : ℚ × ℚ × ℚ) : Prop :=
  p.1+p.2.1≠0 ∧ 1-(slope p.1 p.2.1 p.2.2)^3≠0

theorem generic_operators_differ :
    let p : ℚ × ℚ × ℚ := (3/4,5/6,1/12)
    Crossing p.1 p.2.1 p.2.2 ∧ regular p ∧ regular (horizontal p) ∧ regular (vertical p) ∧
      (horizontal (vertical p)).1 ≠ (vertical (horizontal p)).1 := by
  dsimp only
  refine ⟨⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩,?_⟩
  norm_num [regular,horizontal,vertical,subtraction,slope,thirdX,thirdY]

/-- The anchored difference is never a rational cube at a positive edge. -/
theorem gap_noncube {x : ℚ} (hx : 0<x) (h1 : x<1) :
    ¬ CubeProgressions.CubeValue (1-x^3) := by
  rintro ⟨r,hr⟩
  have x3 : x^3 < 1 := by simpa using cube_mono h1
  have pos : 0<1-x^3 := sub_pos.mpr x3
  have rne : r≠0 := by rintro rfl; norm_num at hr; linarith
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) x r 1 hx.ne' rne one_ne_zero (by linarith)

/-- The diagonal cubic has no rational finite flex when the gap is a noncube.
    The external Hessian criterion says that the flex coordinates satisfy `Y W D=0`. -/
theorem diagonal_flex_at_infinity {d Y W D : ℚ} (nc : ¬ CubeProgressions.CubeValue d)
    (eq : Y^3-W^3=d*D^3) (flex : Y*W*D=0) : D=0 ∧ Y=W := by
  by_cases h : D=0
  · subst D
    exact ⟨rfl,cube_mono.injective (by linarith [eq])⟩
  · exfalso
    apply nc
    rcases mul_eq_zero.mp ((mul_eq_zero.mp flex).resolve_right h) with e|e
    · refine ⟨-W/D,?_⟩
      rw [div_pow]
      apply (div_eq_iff (pow_ne_zero 3 h)).mpr
      rw [e] at eq
      linear_combination eq
    · refine ⟨Y/D,?_⟩
      rw [div_pow]
      apply (div_eq_iff (pow_ne_zero 3 h)).mpr
      rw [e] at eq
      linear_combination eq

/-- A permutation of nine points with sum zero forces any common
    additive offset after a group homomorphism to be killed by nine. -/
theorem nine_branch_sum {G : Type*} [AddCommGroup G] (S : Fin 9 → G)
    (total : ∑ i,S i=0) (B : G) (f : G →+ G) (σ : Equiv.Perm (Fin 9))
    (perm : ∀ i, S (σ i)=f (S i)+B) : (9:ℕ) • B = 0 := by
  calc
    (9:ℕ) • B = ∑ _ : Fin 9, B := by simp
    _ = ∑ i, (f (S i)+B) := by
      rw [Finset.sum_add_distrib, ← map_sum, total, map_zero, zero_add]
    _ = ∑ i, S (σ i) := by simp only [perm]
    _ = 0 := (Equiv.sum_comp σ S).trans total

/-- Rational and geometric points use separate groups. The no-three-torsion
    hypothesis is required only on the group that contains the rational anchor. -/
theorem no_rational_branch_symmetry {R G : Type*} [AddCommGroup R] [AddCommGroup G]
    (inc : R →+ G) (injective : Function.Injective inc)
    (no3 : ∀ P : R, (3:ℕ) • P=0 → P=0) {B : R} (nz : B≠0)
    (S : Fin 9 → G) (total : ∑ i,S i=0) (f : G →+ G) :
    ¬ ∃ σ : Equiv.Perm (Fin 9), ∀ i, S (σ i)=f (S i)+inc B := by
  rintro ⟨σ,perm⟩
  have h9G := nine_branch_sum S total (inc B) f σ perm
  have h9 : (9:ℕ) • B=0 := injective (by simpa only [map_nsmul,map_zero] using h9G)
  have h3 : (3:ℕ) • ((3:ℕ) • B) = 0 := by
    simpa [smul_smul] using h9
  exact nz (no3 B (no3 _ h3))

#print axioms slope_bounds
#print axioms subtraction_on_cubic
#print axioms subtract_difference
#print axioms involution_difference
#print axioms subtraction_agrees_iff
#print axioms involution_agrees_iff
#print axioms involution_negative
#print axioms mixed_no_agreement
#print axioms crossing_off_diagonal
#print axioms no_four_subtractions
#print axioms no_four_involutions
#print axioms generic_operators_differ
#print axioms gap_noncube
#print axioms diagonal_flex_at_infinity
#print axioms nine_branch_sum
#print axioms no_rational_branch_symmetry

end OMA.SemiMagicCubes.WholeSquareCrossedSubtraction
