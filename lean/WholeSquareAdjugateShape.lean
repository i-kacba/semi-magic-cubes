import WholeSquareAdjugateCofactorBudget

/-! Shape-sensitive estimates for the five-family cofactor test. -/
namespace OMA.SemiMagicCubes.WholeSquareAdjugateShape

open WholeSquareCrossNormCoupling (Q)
open scoped BigOperators

private theorem quad_bounds {x y : ℝ} (xp : 0 ≤ x) (xy : x ≤ y) :
    y^2 ≤ Q x y ∧ Q x y ≤ 3*y^2 := by
  have yp := xp.trans xy
  unfold Q
  constructor
  · nlinarith only [sq_nonneg x, mul_nonneg xp yp]
  · nlinarith only [pow_le_pow_left₀ xp xy 2, mul_le_mul_of_nonneg_right xy yp]

private theorem cube_fact (x y : ℝ) : y^3-x^3=(y-x)*Q x y := by unfold Q; ring

private theorem term_bounds {m c q A B : ℝ} (m0 : 0 ≤ m) (A0 : 0 ≤ A) (B0 : 0 < B)
    (cl : A ≤ c) (cu : c ≤ 3*A) (ql : B ≤ q) (qu : q ≤ 3*B) :
    (m*A/B)/3 ≤ m*c/q ∧ m*c/q ≤ 3*(m*A/B) := by
  have qp := B0.trans_le ql
  have cp := A0.trans cl
  constructor
  · rw [div_div]
    apply (div_le_div_iff₀ (by positivity) qp).2
    have h := mul_le_mul cl qu qp.le cp
    have h' := mul_le_mul_of_nonneg_left h m0
    nlinarith only [h']
  · rw [show 3*(m*A/B)=(3*(m*A))/B by ring]
    apply (div_le_div_iff₀ qp B0).2
    have h := mul_le_mul cu ql B0.le (by positivity : 0 ≤ 3*A)
    have h' := mul_le_mul_of_nonneg_left h m0
    nlinarith only [h']

/-- Two positive terms give the size of the affine determinant, including
when any of its six roots are of different orders. -/
theorem affine_secant_bounds {a b c d e f : ℝ}
    (pa : 0 < a) (ab : a < b) (bc : b < c)
    (ad : a < d) (de : d < e) (ef : e < f)
    (l : b^3-a^3=e^3-d^3) (r : c^3-b^3=f^3-e^3)
    (mb : 0 ≤ b*d-a*e) (mc : 0 ≤ c*e-b*f) :
    let M := (b-a)*(c-b)*((b*d-a*e)*b/e^3+(c*e-b*f)*c/(e*f^2))
    let S := (b-a)*(f-e)-(c-b)*(e-d)
    M/3 ≤ S ∧ S ≤ 3*M := by
  dsimp only
  have b0 := pa.trans ab
  have d0 := pa.trans ad
  have e0 := d0.trans de
  have f0 := e0.trans ef
  have ql := quad_bounds d0.le de.le
  have qr := quad_bounds e0.le ef.le
  have qlp : 0 < Q d e := (sq_pos_of_pos e0).trans_le ql.1
  have qrp : 0 < Q e f := (sq_pos_of_pos f0).trans_le qr.1
  have l' : e-d = (b-a)*Q a b/Q d e := by
    rw [cube_fact,cube_fact] at l
    exact (eq_div_iff qlp.ne').2 l.symm
  have r' : f-e = (c-b)*Q b c/Q e f := by
    rw [cube_fact,cube_fact] at r
    exact (eq_div_iff qrp.ne').2 r.symm
  have idl : b^2/e^2-Q a b/Q d e =
      (b*d-a*e)*(b*d+a*e+b*e)/(e^2*Q d e) := by
    field_simp [e0.ne', qlp.ne']
    unfold Q
    ring
  have idr : Q b c/Q e f-b^2/e^2 =
      (c*e-b*f)*(c*e+b*f+b*e)/(e^2*Q e f) := by
    field_simp [e0.ne', qrp.ne']
    unfold Q
    ring
  have a₁ : b*e ≤ b*d+a*e+b*e := by
    linarith only [mul_pos b0 d0,mul_pos pa e0]
  have a₂ : b*d+a*e+b*e ≤ 3*(b*e) := by
    nlinarith only [mul_le_mul_of_nonneg_left de.le b0.le, mul_le_mul_of_nonneg_right ab.le e0.le]
  have b₁ : c*e ≤ c*e+b*f+b*e := by
    have hf := mul_pos b0 f0
    have he := mul_pos b0 e0
    linarith
  have b₂ : c*e+b*f+b*e ≤ 3*(c*e) := by
    nlinarith only [mc, mul_le_mul_of_nonneg_right bc.le e0.le]
  have L := term_bounds (q := e^2*Q d e) mb (mul_nonneg b0.le e0.le) (show 0<e^4 by positivity)
    a₁ a₂ (by nlinarith only [mul_le_mul_of_nonneg_left ql.1 (sq_nonneg e)])
      (by nlinarith only [mul_le_mul_of_nonneg_left ql.2 (sq_nonneg e)])
  have R := term_bounds mc (mul_nonneg (b0.trans bc).le e0.le) (show 0<e^2*f^2 by positivity)
    b₁ b₂ (mul_le_mul_of_nonneg_left qr.1 (sq_nonneg e))
      (by nlinarith only [mul_le_mul_of_nonneg_left qr.2 (sq_nonneg e)])
  have z₁ : (b*d-a*e)*(b*e)/e^4 = (b*d-a*e)*b/e^3 := by
    field_simp [e0.ne']
  have z₂ : (c*e-b*f)*(c*e)/(e^2*f^2) = (c*e-b*f)*c/(e*f^2) := by
    field_simp [e0.ne',f0.ne']
  rw [z₁, ←idl] at L
  rw [z₂, ←idr] at R
  have eq : (b-a)*(f-e)-(c-b)*(e-d) =
      (b-a)*(c-b)*((b^2/e^2-Q a b/Q d e)+(Q b c/Q e f-b^2/e^2)) := by
    rw [l',r']
    ring
  rw [eq]
  have h := mul_nonneg (sub_nonneg.mpr ab.le) (sub_nonneg.mpr bc.le)
  constructor
  · have v := mul_le_mul_of_nonneg_left (add_le_add L.1 R.1) h
    nlinarith only [v]
  · have v := mul_le_mul_of_nonneg_left (add_le_add L.2 R.2) h
    nlinarith only [v]

/-- A mixed difference uses the larger endpoints of the three adjacent
faces, even in a corner where the smallest root tends to zero. -/
theorem mixed_rectangle_upper {a b c d : ℝ}
    (pa : 0 < a) (ab : a < b) (ac : a < c) (bd : b < d) (cd : c < d)
    (balance : a^3+d^3=b^3+c^3) :
    (b+c-a-d)*b^2*c^2*d ≤ 6*(b^3-a^3)*(c^3-a^3) := by
  have bp := pa.trans ab
  have cp := pa.trans ac
  have dp := cp.trans cd
  have qab := quad_bounds pa.le ab.le
  have qac := quad_bounds pa.le ac.le
  have qbd := quad_bounds bp.le bd.le
  have hn : Q a b ≤ Q c d := by
    unfold Q
    nlinarith only [pow_le_pow_left₀ pa.le ac.le 2, pow_le_pow_left₀ bp.le bd.le 2,
      mul_le_mul ac.le bd.le bp.le cp.le]
  have st : d-c ≤ b-a := by
    have hb : (d-c)*Q c d=(b-a)*Q a b := by rw [←cube_fact,←cube_fact]; linarith
    by_contra! h
    have e₁ := mul_lt_mul_of_pos_right h (show 0 < Q a b from (sq_pos_of_pos bp).trans_le qab.1)
    have e₂ := mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr cd.le)
    linarith only [hb,e₁,e₂]
  have df : Q b d-Q a c ≤ 6*d*(b-a) := by
    have h₁ : b+a+d ≤ 3*d := by linarith
    have h₂ : d+c+a ≤ 3*d := by linarith
    have h₃ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr ab.le)
    have h₄ := mul_le_mul h₂ st (sub_nonneg.mpr cd.le) (by positivity : 0≤3*d)
    unfold Q
    nlinarith only [h₃,h₄]
  have dfp : 0 ≤ Q b d-Q a c := by
    unfold Q
    nlinarith only [mul_pos (sub_pos.mpr ab) (show 0 < b+a+d by positivity),
      mul_pos (sub_pos.mpr cd) (show 0 < d+c+a by positivity)]
  let V := c^3-a^3
  let H := b^3-a^3
  let M := b+c-a-d
  have vp : 0 < V := by dsimp [V]; rw [cube_fact]; exact mul_pos (sub_pos.mpr ac) (by unfold Q; positivity)
  have eq : M*(Q a c*Q b d)=V*(Q b d-Q a c) := by
    have u := cube_fact a c
    have v := cube_fact b d
    dsimp [M,V]
    linear_combination -Q b d*u+Q a c*v-Q a c*balance
  have qp : 0 < Q a c*Q b d := by
    exact mul_pos ((sq_pos_of_pos cp).trans_le qac.1) ((sq_pos_of_pos dp).trans_le qbd.1)
  have mp : 0 ≤ M := nonneg_of_mul_nonneg_left (eq ▸ mul_nonneg vp.le dfp) qp
  have z₁ := mul_le_mul_of_nonneg_left (mul_le_mul qac.1 qbd.1 (sq_nonneg d)
    ((sq_nonneg c).trans qac.1)) mp
  have z₂ := mul_le_mul_of_nonneg_left df vp.le
  have z₃ := mul_le_mul_of_nonneg_right (show b^2*(b-a) ≤ H by
    dsimp [H]
    rw [cube_fact]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left qab.1 (sub_nonneg.mpr ab.le))
    (show 0 ≤ 6*V*d by positivity)
  apply le_of_mul_le_mul_right ?_ dp
  calc
    (M*b^2*c^2*d)*d ≤ b^2*(M*(Q a c*Q b d)) := by
      nlinarith only [mul_le_mul_of_nonneg_left z₁ (sq_nonneg b)]
    _ = b^2*(V*(Q b d-Q a c)) := by rw [eq]
    _ ≤ b^2*(V*(6*d*(b-a))) := mul_le_mul_of_nonneg_left z₂ (sq_nonneg b)
    _ ≤ (6*H*V)*d := by nlinarith only [z₃]

section Shape

open SixGapSharpness (indexPair)

variable {R : Type} [LinearOrder R] [Field R] [IsStrictOrderedRing R]

def nodes (a b : R) : Fin 3 → R := ![0,a,max a b]
def gaps (a b : R) : Fin 3 → R := ![3*a,3*max a b,3*b]

def roots (t a b c d : R) (i j : Fin 3) : R :=
  max t (max (nodes a b i) (nodes c d j))

def steps (t a b c d : R) (i j : Fin 3) : R :=
  gaps a b i-2*roots t a b c d (indexPair i).2 j

def minors (t a b c d : R) (i j : Fin 3) : R :=
  gaps a b i + gaps c d j -
    2*(roots t a b c d (indexPair i).1 (indexPair j).2 +
      roots t a b c d (indexPair i).2 (indexPair j).1)

def mixed (t a b c d : R) (i j : Fin 3) : R :=
  minors t a b c d i j-roots t a b c d (indexPair i).2 (indexPair j).2

def affine (t a b c d : R) (j : Fin 3) : R :=
  let u := (indexPair j).1
  let v := (indexPair j).2
  let g := roots t a b c d
  steps t a b c d 0 u+steps t a b c d 2 u +
    max (minors t a b c d 0 j+g 1 u-3*g 1 v)
      (minors t a b c d 2 j+g 2 u-g 1 v-2*g 2 v)

def stepCap (t a b c d : R) : R :=
  3*min a b-2*max t (max a (max c d)) +
    (3*min c d-2*max t (max c (max a b)))

def score (w t a b c d : R) : R :=
  let S := (∑ i : Fin 3, ∑ j : Fin 3,
      (steps t a b c d i j+steps t c d a b i j+minors t a b c d i j)) -
      ∑ i : Fin 3, (gaps a b i+gaps c d i)
  let A := ∑ j : Fin 3, (affine t a b c d j+affine t c d a b j)
  let D := (6*w+3*(mixed t a b c d 0 0+mixed t a b c d 2 2))/4
  110*S-83*D-137*A-33*stepCap t a b c d

def admissible (t a b c d : R) : Prop :=
  0 ≤ t ∧ 4/9 ≤ a ∧ 4/9 ≤ b ∧ 4/9 ≤ c ∧ 4/9 ≤ d ∧
    max t (max (max a b) (max c d)) = 1 ∧
    ((2/3 ≤ a ∧ 2/3 ≤ b ∧ 2/3 ≤ c ∧ 2/3 ≤ d) ∨
      (b=1 ∧ 2/3 ≤ c ∧ 2/3 ≤ d) ∨ (d=1 ∧ 2/3 ≤ a ∧ 2/3 ≤ b))

end Shape

private def level : Fin 4 → ℚ := ![0,4/9,2/3,1]

theorem vertex_margin : ∀ t a b c d : Fin 4,
    admissible (level t) (level a) (level b) (level c) (level d) →
    13 ≤ score 1 (level t) (level a) (level b) (level c) (level d) := by
  unfold admissible score
  decide +kernel

private noncomputable def low (x : ℝ) : ℝ := if x < 4/9 then 0 else if x < 2/3 then 4/9 else 2/3
private noncomputable def high (x : ℝ) : ℝ := if x < 4/9 then 4/9 else if x < 2/3 then 2/3 else 1
private noncomputable def fraction (x : ℝ) : ℝ := (x-low x)/(high x-low x)

noncomputable def snap (u x : ℝ) : ℝ := if u < fraction x then high x else low x

theorem snap_monotone (u : ℝ) : Monotone (snap u) := by
  intro x y le
  unfold snap fraction high low
  split_ifs <;> norm_num at * <;> linarith

theorem snap_fixes {u : ℝ} (u0 : 0 ≤ u) (u1 : u < 1) :
    snap u 0 = 0 ∧ snap u (4/9) = 4/9 ∧ snap u (2/3) = 2/3 ∧ snap u 1 = 1 := by
  norm_num [snap, fraction, low, high, not_lt.mpr u0, u1]

theorem snap_endpoints (u x : ℝ) : ∃ i : Fin 4, snap u x = (level i : ℝ) := by
  unfold snap high low
  split_ifs
  · refine ⟨1,?_⟩; change (4/9:ℝ) = ((4/9:ℚ):ℝ); norm_num
  · refine ⟨2,?_⟩; change (2/3:ℝ) = ((2/3:ℚ):ℝ); norm_num
  · refine ⟨3,?_⟩; change (1:ℝ) = ((1:ℚ):ℝ); norm_num
  · refine ⟨0,?_⟩; change (0:ℝ) = ((0:ℚ):ℝ); norm_num
  · refine ⟨1,?_⟩; change (4/9:ℝ) = ((4/9:ℚ):ℝ); norm_num
  · refine ⟨2,?_⟩; change (2/3:ℝ) = ((2/3:ℚ):ℝ); norm_num

theorem snap_mean_weights {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    0 ≤ fraction x ∧ fraction x ≤ 1 ∧ low x + (high x-low x)*fraction x = x := by
  unfold fraction high low
  split_ifs <;> norm_num at * <;> constructor <;> first | linarith | constructor <;> linarith

theorem snap_admissible {t a b c d u : ℝ} (u0 : 0 ≤ u) (u1 : u < 1)
    (h : admissible t a b c d) :
    admissible (snap u t) (snap u a) (snap u b) (snap u c) (snap u d) := by
  obtain ⟨ht,ha,hb,hc,hd,hmax,ha'⟩ := h
  obtain ⟨z,f,s,o⟩ := snap_fixes u0 u1
  have mo := snap_monotone u
  have lower {x : ℝ} (hx : 4/9 ≤ x) : 4/9 ≤ snap u x := f ▸ mo hx
  have middle {x : ℝ} (hx : 2/3 ≤ x) : 2/3 ≤ snap u x := s ▸ mo hx
  have one {x : ℝ} (hx : x = 1) : snap u x = 1 := hx.symm ▸ o
  refine ⟨z ▸ mo ht,lower ha,lower hb,lower hc,lower hd,?_,?_⟩
  · simp only [←mo.map_max, hmax, o]
  · rcases ha' with ⟨a,b,c,d⟩ | ⟨b,c,d⟩ | ⟨d,a,b⟩
    · exact Or.inl ⟨middle a,middle b,middle c,middle d⟩
    · exact Or.inr (Or.inl ⟨one b,middle c,middle d⟩)
    · exact Or.inr (Or.inr ⟨one d,middle a,middle b⟩)

private theorem cast_nodes (a b : ℚ) (i : Fin 3) : ((nodes a b i : ℚ):ℝ) = nodes (a:ℝ) b i := by
  fin_cases i
  · change ((0:ℚ):ℝ) = 0; norm_num
  · rfl
  · exact Rat.cast_max _ _

private theorem cast_gaps (a b : ℚ) (i : Fin 3) : ((gaps a b i : ℚ):ℝ) = gaps (a:ℝ) b i := by
  fin_cases i
  · change ((3*a:ℚ):ℝ)=3*(a:ℝ)
    push_cast
    rfl
  · change ((3*max a b:ℚ):ℝ)=3*max (a:ℝ) (b:ℝ)
    push_cast
    rfl
  · change ((3*b:ℚ):ℝ)=3*(b:ℝ)
    push_cast
    rfl

theorem snap_vertex_margin {t a b c d u : ℝ} (u0 : 0 ≤ u) (u1 : u < 1)
    (h : admissible t a b c d) :
    13 ≤ score 1 (snap u t) (snap u a) (snap u b) (snap u c) (snap u d) := by
  have app := snap_admissible u0 u1 h
  obtain ⟨it,ht⟩ := snap_endpoints u t
  obtain ⟨ia,ha⟩ := snap_endpoints u a
  obtain ⟨ib,hb⟩ := snap_endpoints u b
  obtain ⟨ic,hc⟩ := snap_endpoints u c
  obtain ⟨id,hd⟩ := snap_endpoints u d
  rw [ht,ha,hb,hc,hd] at app ⊢
  have ratApp : admissible (level it) (level ia) (level ib) (level ic) (level id) := by
    have c4 : (4/9:ℝ) = ((4/9:ℚ):ℝ) := by norm_num
    have c6 : (2/3:ℝ) = ((2/3:ℚ):ℝ) := by norm_num
    simp only [admissible,c4,c6] at app
    unfold admissible
    exact_mod_cast app
  have v := vertex_margin it ia ib ic id ratApp
  have pv : (13:ℝ) ≤ ((score 1 (level it) (level ia) (level ib) (level ic) (level id) : ℚ):ℝ) :=
    by exact_mod_cast v
  simp only [score, affine, steps, minors, mixed, stepCap, roots, Fin.sum_univ_three] at pv ⊢
  push_cast [cast_nodes,cast_gaps] at pv
  exact pv

/-- Arithmetic side of the all-shape comparison. Extra contributions to
the gap, step, minor, determinant and affine products are kept separately. -/
theorem arithmetic_margin {L I F s m g d a e dExtra aExtra : ℝ}
    (balance : s+m-g=18*L+5*I+2*F+e)
    (det : 2*L+I+F+dExtra≤d) (aff : 13*L+4*I+F+aExtra≤a)
    {u : ℝ} (lu : L≤u) :
    110*(s+m-g)-83*d-137*a-33*u ≤
      110*e-83*dExtra-137*aExtra-81*I := by
  linarith only [balance,det,aff,lu]

/-- Sum the losses going from the box model back to actual heights. -/
theorem margin_of_envelopes {w S D A u S₀ D₀ A₀ e dExtra aExtra I : ℝ}
    (margin : 13*w ≤ 110*S₀-83*D₀-137*A₀-33*u)
    (sm : S₀-132*Real.log 2≤S) (dm : D≤D₀+8*Real.log 2) (am : A≤A₀+36*Real.log 2)
    (paid : 110*S-83*D-137*A-33*u ≤ 110*e-83*dExtra-137*aExtra-81*I) :
    13*w-20116*Real.log 2+83*dExtra+137*aExtra+81*I ≤ 110*e := by
  linarith only [margin,sm,dm,am,paid]

theorem height_of_five_family_margin {W Z : ℝ} (wp : 0<W)
    (zw : Z≤2*W) (margin : 13*Real.log W≤20116*Real.log 2) :
    Z≤2^1549 := by
  have l : Real.log W ≤ Real.log ((2:ℝ)^1548) := by
    rw [Real.log_pow]
    norm_num
    linarith only [margin, Real.log_pos (by norm_num : (1:ℝ)<2)]
  have ww := (Real.strictMonoOn_log.le_iff_le wp (by positivity : (0:ℝ)<2^1548)).mp l
  calc
    Z ≤ 2*W := zw
    _ ≤ 2*(2:ℝ)^1548 := mul_le_mul_of_nonneg_left ww (by norm_num)
    _ = _ := (pow_succ' (2:ℝ) 1548).symm

#print axioms quad_bounds
#print axioms cube_fact
#print axioms term_bounds
#print axioms affine_secant_bounds
#print axioms mixed_rectangle_upper
#print axioms nodes
#print axioms gaps
#print axioms roots
#print axioms steps
#print axioms minors
#print axioms mixed
#print axioms affine
#print axioms stepCap
#print axioms score
#print axioms admissible
#print axioms level
#print axioms vertex_margin
#print axioms low
#print axioms high
#print axioms fraction
#print axioms snap
#print axioms snap_monotone
#print axioms snap_fixes
#print axioms snap_endpoints
#print axioms snap_mean_weights
#print axioms snap_admissible
#print axioms cast_nodes
#print axioms cast_gaps
#print axioms snap_vertex_margin
#print axioms arithmetic_margin
#print axioms margin_of_envelopes
#print axioms height_of_five_family_margin

end OMA.SemiMagicCubes.WholeSquareAdjugateShape
