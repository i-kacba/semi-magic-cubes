import CubeProgressions
import Mathlib.NumberTheory.FLT.Three

/-! The short-vector calculation in integral coordinates and the reflected
chord test on the positive branch of `y³ - x³ = D`. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialSecantLattice

def form (A B C : ℝ) (u : ℤ × ℤ) : ℝ :=
  A * (u.1 : ℝ)^2 + 2*C*(u.1 : ℝ)*(u.2 : ℝ) + B*(u.2 : ℝ)^2

def det (u v : ℤ × ℤ) : ℤ := u.1*v.2-u.2*v.1

theorem reduced_area_floor {m A B C : ℝ} (hm : 0 < m) (hA : m ≤ A)
    (hB : A ≤ B) (hC : -A ≤ 2*C ∧ 2*C ≤ A) :
    3*m^2 ≤ 4*(A*B-C^2) := by
  have ha : 0 ≤ A := hm.le.trans hA
  have one := mul_nonneg (sub_nonneg.mpr hC.2) (by linarith only [hC.1] : 0 ≤ A+2*C)
  have two := mul_nonneg ha (sub_nonneg.mpr hB)
  have three := mul_nonneg (sub_nonneg.mpr hA) (add_nonneg ha hm.le)
  nlinarith only [one, two, three]

theorem gram_det (A B C : ℝ) (u v : ℤ × ℤ) :
    form A B C u * form A B C v -
      (A*(u.1 : ℝ)*(v.1 : ℝ) + C*((u.1 : ℝ)*(v.2 : ℝ)+(u.2 : ℝ)*(v.1 : ℝ)) +
        B*(u.2 : ℝ)*(v.2 : ℝ))^2 = (A*B-C^2)*(det u v : ℝ)^2 := by
  unfold form det
  push_cast
  ring

private theorem int_square_floor {a : ℤ} (ha : a ≠ 0) (h₁ : a ≠ 1) (h₂ : a ≠ -1) :
    4 ≤ (a : ℝ)^2 := by
  have d : a ≤ -2 ∨ 2 ≤ a := by omega
  rcases d with d|d
  · have dd : (a : ℝ) ≤ -2 := by exact_mod_cast d
    nlinarith only [mul_nonneg (show 0 ≤ -(a : ℝ)-2 by linarith)
      (show 0 ≤ 2-(a : ℝ) by linarith)]
  · have dd : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast d
    nlinarith only [mul_nonneg (show 0 ≤ (a : ℝ)-2 by linarith)
      (show 0 ≤ (a : ℝ)+2 by linarith)]

/-- A nonparallel pair of short vectors has unimodular determinant in a reduced
basis of the full lattice in its plane. -/
theorem short_pair_det {m A B C : ℝ} (hm : 0 < m) (hA : m ≤ A) (hB : A ≤ B)
    (hC : -A ≤ 2*C ∧ 2*C ≤ A) {u v : ℤ × ℤ} (hne : det u v ≠ 0)
    (hu' : form A B C u ≤ (5/3)*m) (hv' : form A B C v ≤ (5/3)*m) :
    det u v = 1 ∨ det u v = -1 := by
  by_contra! h
  have hd := int_square_floor hne h.1 h.2
  have area := reduced_area_floor hm hA hB hC
  have hpos : 0 ≤ A*B-C^2 := by nlinarith only [area, sq_nonneg m]
  have hv : 0 ≤ form A B C v := by
    apply (mul_le_mul_iff_right₀ (hm.trans_le hA)).mp
    rw [mul_zero]
    calc
      0 ≤ (A*(v.1 : ℝ)+C*(v.2 : ℝ))^2+(A*B-C^2)*(v.2 : ℝ)^2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg hpos (sq_nonneg _))
      _ = A * form A B C v := by unfold form; ring
  have low := mul_le_mul_of_nonneg_left hd hpos
  have upper := mul_le_mul hu' hv' hv (by positivity)
  have gram := gram_det A B C u v
  have inner := sq_nonneg (A*(u.1 : ℝ)*(v.1 : ℝ) +
    C*((u.1 : ℝ)*(v.2 : ℝ)+(u.2 : ℝ)*(v.1 : ℝ)) + B*(u.2 : ℝ)*(v.2 : ℝ))
  nlinarith only [gram, inner, low, area, upper, sq_pos_of_pos hm]

theorem short_line_coefficient {m A : ℝ} (hm : 0 < m) (hA : m ≤ A)
    {a : ℤ} (ha : a ≠ 0) (h : A*(a : ℝ)^2 ≤ (5/3)*m) : a = 1 ∨ a = -1 := by
  by_contra! hn
  have hh := int_square_floor ha hn.1 hn.2
  have four := mul_le_mul_of_nonneg_left hh (hm.le.trans hA)
  linarith only [four, hA, hm, h]

theorem short_collinear_pair {G : Type*} [AddCommGroup G] {w : G} {m A : ℝ}
    (hm : 0 < m) (hA : m ≤ A) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : A*(a : ℝ)^2 ≤ (5/3)*m) (hv : A*(b : ℝ)^2 ≤ (5/3)*m) :
    a • w = b • w ∨ a • w = -(b • w) := by
  rcases short_line_coefficient hm hA ha hu with rfl|rfl <;>
    rcases short_line_coefficient hm hA hb hv with rfl|rfl <;> simp

theorem cramer_relation (u v w : ℤ × ℤ) :
    det v w • u + det w u • v + det u v • w = 0 := by
  ext <;> simp [det, zsmul_eq_mul] <;> ring

theorem primitive_coefficients {u v w : ℤ × ℤ} {a b c : ℤ}
    (huv : det u v = 1 ∨ det u v = -1) (hvw : det v w = 1 ∨ det v w = -1)
    (hwu : det w u = 1 ∨ det w u = -1) (rel : a • u + b • v + c • w = 0)
    (prim : ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → d = 1 ∨ d = -1) :
    (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1) := by
  have x : a*u.1+b*v.1+c*w.1=0 := by simpa [zsmul_eq_mul] using congrArg Prod.fst rel
  have y : a*u.2+b*v.2+c*w.2=0 := by simpa [zsmul_eq_mul] using congrArg Prod.snd rel
  have ea : a*det u v=c*det v w := by
    unfold det
    linear_combination v.2*x-v.1*y
  have eb : b*det u v=c*det w u := by
    unfold det
    linear_combination u.1*y-u.2*x
  have ac : a=c ∨ a= -c := by rcases huv with h|h <;> rcases hvw with k|k <;> rw [h,k] at ea <;> omega
  have bc : b=c ∨ b= -c := by rcases huv with h|h <;> rcases hwu with k|k <;> rw [h,k] at eb <;> omega
  have dvd (z : ℤ) (e : z=c ∨ z= -c) : c ∣ z := by rcases e with rfl|rfl <;> simp
  have hc := prim c (dvd a ac) (dvd b bc) (dvd_refl c)
  refine ⟨?_,?_,hc⟩
  · rcases ac with h|h <;> rcases hc with k|k <;> omega
  · rcases bc with h|h <;> rcases hc with k|k <;> omega

/-- Moving the negative terms of a unit-coefficient relation across the equality. -/
theorem signed_relation_forms {G : Type*} [AddCommGroup G] {p q r : G} {a b c : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (h : a • p + b • q + c • r = 0) :
    p+q+r=0 ∨ p=q+r ∨ q=p+r ∨ r=p+q := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    simp only [one_zsmul,neg_zsmul] at h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (calc
      r = (p+q) - (p+q + -r) := by abel
      _ = p+q := by rw [h,sub_zero])))
  · exact Or.inr (Or.inr (Or.inl (calc
      q = (p+r) - (p + -q + r) := by abel
      _ = p+r := by rw [h,sub_zero])))
  · exact Or.inr (Or.inl (calc
      p = (q+r) + (p + -q + -r) := by abel
      _ = q+r := by rw [h,add_zero]))
  · exact Or.inr (Or.inl (calc
      p = (q+r) - (-p + q + r) := by abel
      _ = q+r := by rw [h,sub_zero]))
  · exact Or.inr (Or.inr (Or.inl (calc
      q = (p+r) + (-p + q + -r) := by abel
      _ = p+r := by rw [h,add_zero])))
  · exact Or.inr (Or.inr (Or.inr (calc
      r = (p+q) + (-p + -q + r) := by abel
      _ = p+q := by rw [h,add_zero])))
  · exact Or.inl (calc
      p+q+r = -(-p + -q + -r) := by abel
      _ = 0 := by rw [h,neg_zero])

/-- The two cube classes that could give rational torsion have no positive mark. -/
theorem small_twists {x y u : ℚ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) :
    y^3-x^3 ≠ u^3 ∧ y^3-x^3 ≠ 2*u^3 := by
  constructor
  · intro h
    exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) x u y hx.ne' hu.ne' hy.ne'
      (by linarith only [h])
  · intro h
    have c : (-x)^3+y^3=2*u^3 := by linear_combination h
    rcases CubeProgressions.rational_cube_progression.mp c with ⟨e,_⟩|⟨e,_⟩
    · linarith only [e,hx,hu]
    · exact hu.ne' e

/-- The two relevant Weierstrass abscissae cannot occur on a marked twist. -/
theorem torsion_abscissae_excluded {D x y X : ℚ} (hD : 0 < D) (hx : 0 < x) (hy : 0 < y)
    (gap : y^3-x^3=D) : X^3 ≠ 432*D^2 ∧ X^3 ≠ 1728*D^2 := by
  have xp {k : ℚ} (hk : 0 < k) (h : X^3=k*D^2) : 0 < X := by
    apply (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).lt_iff_lt.mp
    rw [h]
    simpa using mul_pos hk (sq_pos_of_pos hD)
  constructor
  · intro h
    have xP := xp (by norm_num) h
    have ex : 2*(6*D/X)^3=D := by
      rw [div_pow,h]
      field_simp [hD.ne']
      ring
    exact (small_twists hx hy (show 0 < 6*D/X by positivity)).2 (gap.trans ex.symm)
  · intro h
    have xP := xp (by norm_num) h
    have ex : (12*D/X)^3=D := by
      rw [div_pow,h]
      field_simp [hD.ne']
      ring
    exact (small_twists hx hy (show 0 < 12*D/X by positivity)).1 (gap.trans ex.symm)

section Geometry

abbrev Point := ℝ × ℝ

def onCurve (D : ℝ) (p : Point) : Prop := p.2^3-p.1^3=D

def positive (D : ℝ) (p : Point) : Prop := 0 < p.1 ∧ onCurve D p

def reflect (p : Point) : Point := (-p.2,-p.1)

noncomputable def slope (p q : Point) : ℝ := (q.2-p.2)/(q.1-p.1)

def chord (p q r : Point) : ℝ := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)

def secantPolynomial (p q r : Point) : ℝ :=
    (r.1-q.1)*(q.2+p.1)-(r.2-q.2)*(q.1+p.2)

theorem reflected_chord (p q r : Point) : chord (reflect p) q r = -secantPolynomial p q r := by
  unfold chord reflect secantPolynomial
  dsimp
  ring

theorem reflect_onCurve {D : ℝ} {p : Point} (h : onCurve D p) : onCurve D (reflect p) := by
  unfold onCurve reflect at *
  dsimp
  linear_combination h

private theorem ordinate_gt_abscissa {D : ℝ} (hD : 0 < D) {p : Point}
    (hp : positive D p) : p.1 < p.2 := by
  apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).lt_iff_lt.mp
  have ep : p.2^3-p.1^3=D := hp.2
  linarith only [ep,hD]

theorem ordinate_increases {D : ℝ} {p q : Point} (hp : onCurve D p) (hq : onCurve D q)
    (hx : p.1 < q.1) : p.2 < q.2 := by
  have hc := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  unfold onCurve at hp hq
  exact hc.lt_iff_lt.mp (by linarith only [hc hx,hp,hq])

/-- Strict convexity on the positive branch in endpoint-tangent form. -/
theorem slope_between_tangents {D : ℝ} (hD : 0 < D) {p q : Point}
    (hp : positive D p) (hq : positive D q) (hx : p.1 < q.1) :
    (p.1/p.2)^2 < slope p q ∧ slope p q < (q.1/q.2)^2 := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  have py : 0 < y := hp.1.trans (ordinate_gt_abscissa hD hp)
  have pv : 0 < v := hq.1.trans (ordinate_gt_abscissa hD hq)
  have px : 0 < x := hp.1
  have pu : 0 < u := hq.1
  have ep : y^3-x^3=D := hp.2
  have eq : v^3-u^3=D := hq.2
  have xu : x < u := hx
  have hc := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  have epq : x*v < u*y := by
    apply hc.lt_iff_lt.mp
    have e : (u*y)^3-(x*v)^3=D*(u^3-x^3) := by linear_combination u^3*ep-x^3*eq
    have h := mul_pos hD (sub_pos.mpr (hc xu))
    linarith only [e,h]
  have nd : 0 < v^2+v*y+y^2 := by positivity
  have calcSlope : slope (x,y) (u,v) = (u^2+u*x+x^2)/(v^2+v*y+y^2) := by
    unfold slope
    dsimp
    field_simp [sub_ne_zero.mpr xu.ne', nd.ne']
    linear_combination eq-ep
  rw [calcSlope]
  dsimp
  constructor
  · rw [div_pow]
    apply (div_lt_div_iff₀ (sq_pos_of_pos py) nd).mpr
    have f : (u^2+u*x+x^2)*y^2-x^2*(v^2+v*y+y^2) =
        (u*y-x*v)*(u*y+x*v+x*y) := by ring
    have pp := mul_pos (sub_pos.mpr epq) (show 0 < u*y+x*v+x*y by positivity)
    linarith only [f, pp]
  · rw [div_pow]
    apply (div_lt_div_iff₀ nd (sq_pos_of_pos pv)).mpr
    have f : u^2*(v^2+v*y+y^2)-(u^2+u*x+x^2)*v^2 =
        (u*y-x*v)*(u*v+u*y+x*v) := by ring
    have pp := mul_pos (sub_pos.mpr epq) (show 0 < u*v+u*y+x*v by positivity)
    linarith only [f, pp]

theorem positive_not_collinear {D : ℝ} (hD : 0 < D) {p q r : Point}
    (hp : positive D p) (hq : positive D q) (hr : positive D r)
    (hx : p.1 < q.1) (hy : q.1 < r.1) : chord p q r ≠ 0 := by
  have h := (slope_between_tangents hD hp hq hx).2.trans (slope_between_tangents hD hq hr hy).1
  intro e
  apply h.ne
  unfold slope
  apply (div_eq_div_iff (sub_ne_zero.mpr hx.ne') (sub_ne_zero.mpr hy.ne')).mpr
  unfold chord at e
  linear_combination -e

theorem step_decreases {D : ℝ} (hD : 0 < D) {p q : Point}
    (hp : positive D p) (hq : positive D q) (hx : p.1 < q.1) : q.2-q.1 < p.2-p.1 := by
  have h := (slope_between_tangents hD hp hq hx).2
  rw [slope,div_pow] at h
  have yy := ordinate_gt_abscissa hD hq
  have hh : q.1^2/q.2^2 < 1 := (div_lt_one (sq_pos_of_pos (hq.1.trans yy))).mpr
    (by nlinarith only [mul_pos (sub_pos.mpr yy) (add_pos hq.1 (hq.1.trans yy))])
  have h' := (div_lt_one (sub_pos.mpr hx)).mp (h.trans hh)
  linarith only [h']

theorem mordell_ordinate_increases {D : ℝ} (hD : 0 < D) {p q : Point}
    (hp : positive D p) (hq : positive D q) (hx : p.1 < q.1) :
    36*D*(p.1+p.2)/(p.2-p.1) < 36*D*(q.1+q.2)/(q.2-q.1) := by
  have dp := sub_pos.mpr (ordinate_gt_abscissa hD hp)
  have dq := sub_pos.mpr (ordinate_gt_abscissa hD hq)
  have steps := step_decreases hD hp hq hx
  have ys := ordinate_increases hp.2 hq.2 hx
  have sp := add_pos hp.1 (hp.1.trans (ordinate_gt_abscissa hD hp))
  apply (div_lt_div_iff₀ dp dq).mpr
  have h := (mul_lt_mul_of_pos_right (show p.1+p.2 < q.1+q.2 by linarith only [hx,ys]) dq).trans_le
    (mul_le_mul_of_nonneg_left steps.le (show 0 ≤ q.1+q.2 by linarith only [sp,hx,ys]))
  have hh := mul_lt_mul_of_pos_left h (show 0 < 36*D by positivity)
  nlinarith only [hh]

/-- The negative reflected point has the smallest original ordinate. The
largest start also clears the upper endpoint of that first mark. -/
theorem reflected_secant_order {D : ℝ} (hD : 0 < D) {p q r : Point}
    (hp : positive D p) (hq : positive D q) (hr : positive D r)
    (hx : q.1 < r.1) (sec : secantPolynomial p q r = 0) :
    p.1 < q.1 ∧ r.1^2 > p.2^2+p.1*p.2+p.1^2 := by
  let t := slope q r
  have dp := sub_pos.mpr (ordinate_gt_abscissa hD hp)
  have ep : p.2^3-p.1^3=D := hp.2
  have eqc : q.2^3-q.1^3=D := hq.2
  have erc : r.2^3-r.1^3=D := hr.2
  have dr := sub_pos.mpr (ordinate_gt_abscissa hD hr)
  have top := (slope_between_tangents hD hq hr hx).2
  change t < (r.1/r.2)^2 at top
  have t1 : t < 1 := top.trans (by
    rw [div_pow]
    exact (div_lt_one (sq_pos_of_pos (hr.1.trans (ordinate_gt_abscissa hD hr)))).mpr
      (by nlinarith only [mul_pos dr (add_pos hr.1 (hr.1.trans (ordinate_gt_abscissa hD hr))) ]))
  have er : t*(r.1-q.1)=r.2-q.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hx.ne')
  have eq : t*(q.1+p.2)=q.2+p.1 := by
    dsimp [t,slope]
    rw [div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.mpr hx.ne')]
    unfold secantPolynomial at sec
    linear_combination -sec
  have e : t*(r.1+p.2)=r.2+p.1 := by linear_combination er+eq
  constructor
  · have one := mul_pos (sub_pos.mpr t1) (add_pos hq.1 (hp.1.trans (ordinate_gt_abscissa hD hp)))
    have steps : q.2-q.1 < p.2-p.1 := by nlinarith only [eq,one]
    by_contra! h
    rcases h.eq_or_lt with he|hl
    · have cc := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
      have ey := cc.injective (show q.2^3=p.2^3 by rw [he] at eqc; linarith only [eqc,ep])
      linarith only [steps,he,ey]
    · exact (step_decreases hD hq hp hl).not_gt steps
  · have denom : 0 < r.1+p.2 := add_pos hr.1 (hp.1.trans (ordinate_gt_abscissa hD hp))
    have t' : t=(r.2+p.1)/(r.1+p.2) := (eq_div_iff denom.ne').mpr e
    rw [t',div_pow] at top
    have cross := (div_lt_div_iff₀ denom (sq_pos_of_pos (hr.1.trans (ordinate_gt_abscissa hD hr)))).mp top
    have extra := mul_pos hp.1 (mul_pos dr (add_pos hr.1 (hr.1.trans (ordinate_gt_abscissa hD hr))))
    have lower : D < (p.2-p.1)*r.1^2 := by nlinarith only [cross,erc,extra]
    apply (mul_lt_mul_iff_right₀ dp).mp
    have fact : (p.2-p.1)*(p.2^2+p.1*p.2+p.1^2)=D := by
      linear_combination ep
    rw [fact]
    exact lower

theorem reflected_secant_crosses {D : ℝ} (hD : 0 < D) {p q r : Point}
    (hp : positive D p) (hq : positive D q) (hr : positive D r)
    (hx : q.1 < r.1) (sec : secantPolynomial p q r = 0) : p.2 < r.1 := by
  have order := (reflected_secant_order hD hp hq hr hx sec).2
  by_contra! h
  have prod := mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg hr.1.le (hp.1.trans (ordinate_gt_abscissa hD hp)).le)
  have pp := mul_pos hp.1 (hp.1.trans (ordinate_gt_abscissa hD hp))
  nlinarith only [order,prod,pp,sq_nonneg p.1]

variable {G : Type*} [AddCommGroup G]

/-- The collinear-triple law with the flex at infinity as origin. This input
is restricted to finite triples with pairwise distinct abscissae. -/
def ChordLaw (D : ℝ) (image : Point → G) : Prop :=
  ∀ {p q r : Point}, onCurve D p → onCurve D q → onCurve D r →
    p.1 ≠ q.1 → p.1 ≠ r.1 → q.1 ≠ r.1 →
      (image p+image q+image r=0 ↔ chord p q r=0)

theorem sum_iff_secant {D : ℝ} (hD : 0 < D) {image : Point → G}
    (law : ChordLaw D image)
    (negation : ∀ {p}, onCurve D p → image (reflect p) = -image p)
    {p q r : Point} (hp : positive D p) (hq : positive D q) (hr : positive D r)
    (hx : q.1 < r.1) : image p=image q+image r ↔ secantPolynomial p q r=0 := by
  have rp : (reflect p).1 < 0 := neg_neg_of_pos (hp.1.trans (ordinate_gt_abscissa hD hp))
  have h := law (reflect_onCurve hp.2) hq.2 hr.2 (rp.trans hq.1).ne (rp.trans hr.1).ne hx.ne
  rw [negation hp.2, reflected_chord, neg_eq_zero] at h
  rw [← h]
  constructor
  · intro equality
    rw [equality]
    abel
  · intro equality
    calc
      image p = image p+(-image p+image q+image r) := by rw [equality,add_zero]
      _ = image q+image r := by abel

theorem signed_relation_iff_secant {D : ℝ} (hD : 0 < D) {image : Point → G}
    (law : ChordLaw D image)
    (negation : ∀ {p}, onCurve D p → image (reflect p) = -image p)
    {p q r : Point} (hp : positive D p) (hq : positive D q) (hr : positive D r)
    (hx : p.1 < q.1) (hy : q.1 < r.1) :
    (image p+image q+image r=0 ∨ image p=image q+image r ∨
      image q=image p+image r ∨ image r=image p+image q) ↔ secantPolynomial p q r=0 := by
  have earliest := sum_iff_secant hD law negation hp hq hr hy
  refine ⟨?_,fun e => Or.inr (Or.inl (earliest.mpr e))⟩
  rintro (e|e|e|e)
  · exact (positive_not_collinear hD hp hq hr hx hy
      ((law hp.2 hq.2 hr.2 hx.ne (hx.trans hy).ne hy.ne).mp e)).elim
  · exact earliest.mp e
  · have sec := (sum_iff_secant hD law negation hq hp hr (hx.trans hy)).mp e
    exact ((reflected_secant_order hD hq hp hr (hx.trans hy) sec).1.not_gt hx).elim
  · have sec := (sum_iff_secant hD law negation hr hp hq hx).mp e
    exact ((reflected_secant_order hD hr hp hq hx sec).1.not_gt (hx.trans hy)).elim

/-- Pair saturation gives the secant criterion in rank two regardless of the norms. -/
theorem saturated_rank_two_secant {D : ℝ} (hD : 0 < D) {image : Point → G}
    (law : ChordLaw D image)
    (negation : ∀ {p}, onCurve D p → image (reflect p) = -image p)
    {p q r : Point} (hp : positive D p) (hq : positive D q) (hr : positive D r)
    (hx : p.1 < q.1) (hy : q.1 < r.1)
    {u v w : ℤ × ℤ} (coords : (ℤ × ℤ) →+ G)
    (ep : coords u = image p) (eq : coords v = image q) (er : coords w = image r)
    (huv : det u v = 1 ∨ det u v = -1) (hvw : det v w = 1 ∨ det v w = -1)
    (hwu : det w u = 1 ∨ det w u = -1) :
    image p = image q+image r ∧ secantPolynomial p q r=0 := by
  have rel : det v w • image p + det w u • image q + det u v • image r = 0 := by
    simpa only [map_add,map_zsmul,map_zero,ep,eq,er] using congrArg coords (cramer_relation u v w)
  have forms := signed_relation_forms hvw hwu huv rel
  have sec := (signed_relation_iff_secant hD law negation hp hq hr hx hy).mp forms
  exact ⟨(sum_iff_secant hD law negation hp hq hr hy).mpr sec, sec⟩

theorem short_rank_two_secant {D : ℝ} (hD : 0 < D) {image : Point → G}
    (law : ChordLaw D image)
    (negation : ∀ {p}, onCurve D p → image (reflect p) = -image p)
    {p q r : Point} (hp : positive D p) (hq : positive D q) (hr : positive D r)
    (hx : p.1 < q.1) (hy : q.1 < r.1) {m A B C : ℝ}
    (hm : 0 < m) (hA : m ≤ A) (hB : A ≤ B) (hC : -A ≤ 2*C ∧ 2*C ≤ A)
    {u v w : ℤ × ℤ} (coords : (ℤ × ℤ) →+ G)
    (ep : coords u = image p) (eq : coords v = image q) (er : coords w = image r)
    (huv : det u v ≠ 0) (hvw : det v w ≠ 0) (hwu : det w u ≠ 0)
    (hu : form A B C u ≤ (5/3)*m) (hv : form A B C v ≤ (5/3)*m)
    (hw : form A B C w ≤ (5/3)*m) :
    image p = image q+image r ∧ secantPolynomial p q r=0 :=
  saturated_rank_two_secant hD law negation hp hq hr hx hy coords ep eq er
    (short_pair_det hm hA hB hC huv hu hv) (short_pair_det hm hA hB hC hvw hv hw)
    (short_pair_det hm hA hB hC hwu hw hu)

theorem perpendicular_gap_exceeds_end_value {D : ℝ} (hD : 0 < D) {p q r : Point}
    (hp : positive D p) (hq : positive D q) (hr : positive D r)
    (hx : q.1 < r.1) (sec : secantPolynomial p q r = 0) : p.2^3 < r.1^3-p.1^3 := by
  have rise := reflected_secant_crosses hD hp hq hr hx sec
  have py := ordinate_gt_abscissa hD hp
  have lower := (reflected_secant_order hD hp hq hr hx sec).2
  have spread := mul_lt_mul_of_pos_left lower hr.1
  have one := mul_lt_mul_of_pos_right rise (sq_pos_of_pos (hp.1.trans py))
  have two := mul_lt_mul_of_pos_right (py.trans rise) (sq_pos_of_pos hp.1)
  have cross := mul_nonneg hr.1.le (mul_nonneg hp.1.le (hp.1.trans py).le)
  nlinarith only [spread,one,two,cross]

theorem perpendicular_gap_exceeds {D : ℝ} (hD : 0 < D) {p q r : Point}
    (hp : positive D p) (hq : positive D q) (hr : positive D r)
    (hx : q.1 < r.1) (sec : secantPolynomial p q r = 0) : D < r.1^3-p.1^3 := by
  have greater := perpendicular_gap_exceeds_end_value hD hp hq hr hx sec
  have ep : p.2^3-p.1^3=D := hp.2
  linarith only [greater,ep,pow_pos hp.1 3]

theorem opposite_outer_secants_impossible {H V : ℝ} (hH : 0 < H) (hV : 0 < V)
    {a b c d : ℝ} {q s : Point}
    (hp : positive H (a,b)) (hq : positive H q) (hr : positive H (c,d)) (hx : q.1 < c)
    (hs : positive V (a,c)) (ht : positive V s) (hu : positive V (b,d)) (hy : s.1 < b) :
    ¬ (secantPolynomial (a,b) q (c,d)=0 ∧ secantPolynomial (a,c) s (b,d)=0) := by
  rintro ⟨one,two⟩
  exact (reflected_secant_crosses hH hp hq hr hx one).not_gt
    (reflected_secant_crosses hV hs ht hu hy two)

end Geometry

#print axioms reduced_area_floor
#print axioms short_pair_det
#print axioms short_collinear_pair
#print axioms cramer_relation
#print axioms primitive_coefficients
#print axioms small_twists
#print axioms torsion_abscissae_excluded
#print axioms slope_between_tangents
#print axioms mordell_ordinate_increases
#print axioms positive_not_collinear
#print axioms reflected_secant_order
#print axioms signed_relation_iff_secant
#print axioms saturated_rank_two_secant
#print axioms short_rank_two_secant
#print axioms perpendicular_gap_exceeds_end_value
#print axioms perpendicular_gap_exceeds
#print axioms opposite_outer_secants_impossible

end OMA.SemiMagicCubes.WholeSquareAxialSecantLattice
