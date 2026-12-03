import WholeSquareAxialHeightBridge
import WholeSquareAxialSecantLattice

/-! Literal collinearity and the actual rational group law on the ordered gap marks. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialSecantActual

open WeierstrassCurve
open WholeSquareAxialHeightBridge (E Point marked markedX markedY)
open ExclusiveDiagonalReduction (addX_c addY_c negY_c eqn_c)

abbrev Pair := ℚ × ℚ

def Gap (D : ℚ) (p : Pair) : Prop := p.2^3-p.1^3=D
def Positive (D : ℚ) (p : Pair) : Prop := 0 < p.1 ∧ Gap D p
def real (p : Pair) : ℝ × ℝ := ((p.1:ℝ),(p.2:ℝ))
def flip (p : Pair) : Pair := (-p.2,-p.1)

def mark {D : ℚ} (dn : D ≠ 0) {p : Pair} (h : Gap D p) : Point D := marked dn h

private def chord (p q r : Pair) : ℚ :=
  (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)

private theorem chord_cast (p q r : Pair) :
    (chord p q r : ℝ) = WholeSquareAxialSecantLattice.chord (real p) (real q) (real r) := by
  simp [chord,WholeSquareAxialSecantLattice.chord,real]

private theorem diff_ne {D : ℚ} (dn : D ≠ 0) {p : Pair} (hp : Gap D p) : p.2-p.1 ≠ 0 := by
  intro h
  have E := sub_eq_zero.mp h
  exact dn (by simpa [Gap,E] using hp.symm)

private theorem WM_transport {D : ℚ} {p q r : Pair}
    (hp : p.2-p.1≠0) (hq : q.2-q.1≠0) (hr : r.2-r.1≠0) :
    chord (markedX D p.1 p.2, markedY D p.1 p.2)
      (markedX D q.1 q.2, markedY D q.1 q.2)
      (markedX D r.1 r.2, markedY D r.1 r.2) *
      ((p.2-p.1)*(q.2-q.1)*(r.2-r.1)) = 864*D^2*chord p q r := by
  unfold chord markedX markedY
  dsimp
  field_simp [hp,hq,hr]
  ring

private theorem affine_sum_zero_iff {D x₀ x₁ x₂ y₀ y₁ y₂ : ℚ}
    (h₀ : (E D).Nonsingular x₀ y₀) (h₁ : (E D).Nonsingular x₁ y₁)
    (h₂ : (E D).Nonsingular x₂ y₂)
    (n₀₁ : x₀ ≠ x₁) (n₀₂ : x₀ ≠ x₂) (n₁₂ : x₁ ≠ x₂) :
    (Affine.Point.some x₀ y₀ h₀ + Affine.Point.some x₁ y₁ h₁ +
      Affine.Point.some x₂ y₂ h₂ = 0) ↔ chord (x₀,y₀) (x₁,y₁) (x₂,y₂)=0 := by
  let m := (y₁-y₀)/(x₁-x₀)
  have slope : (E D).slope x₀ x₁ y₀ y₁ = m := by
    rw [Affine.slope_of_X_ne n₀₁]
    unfold m
    field_simp [sub_ne_zero.mpr n₀₁,sub_ne_zero.mpr n₀₁.symm]
    ring
  have line₁ : m*(x₁-x₀)=y₁-y₀ := div_mul_cancel₀ _ (sub_ne_zero.mpr n₀₁.symm)
  rw [← eq_neg_iff_add_eq_zero, Affine.Point.add_of_X_ne n₀₁, Affine.Point.neg_some,
    Affine.Point.some.injEq, slope, addX_c, addY_c, negY_c]
  change ((m^2-x₀-x₁=x₂) ∧ (-(m*(m^2-x₀-x₁-x₀)+y₀)= -y₂)) ↔
    (x₁-x₀)*(y₂-y₀)-(y₁-y₀)*(x₂-x₀)=0
  constructor
  · rintro ⟨eqX,eqY⟩
    rw [eqX] at eqY
    have line₂ : m*(x₂-x₀)=y₂-y₀ := by linarith only [eqY]
    rw [← line₁,← line₂]
    ring
  · intro sec
    have line₂ : m*(x₂-x₀)=y₂-y₀ := by
      rw [← line₁] at sec
      apply (mul_left_cancel₀ (sub_ne_zero.mpr n₀₁.symm))
      linear_combination -sec
    have fact {X Y : ℚ} (h : (E D).Nonsingular X Y)
        (nx : X ≠ x₀) (line : m*(X-x₀)=Y-y₀) :
        X^2+X*x₀+x₀^2 = m*(Y+y₀) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr nx)
      have A := eqn_c h.1
      have B := eqn_c h₀.1
      nlinarith only [A,B,congrArg (fun t : ℚ => t*(Y+y₀)) line]
    have f₁ := fact h₁ n₀₁.symm line₁
    have f₂ := fact h₂ n₀₂.symm line₂
    have addX : m^2-x₀-x₁=x₂ := by
      have s : m*(x₂-x₁)=y₂-y₁ := by linear_combination line₂-line₁
      have H : (x₂-x₁)*(x₂+x₁+x₀) = (x₂-x₁)*m^2 := by
        linear_combination f₂-f₁-m*s
      have H' := mul_left_cancel₀ (sub_ne_zero.mpr n₁₂.symm) H
      linarith only [H']
    refine ⟨addX, ?_⟩
    rw [addX]
    linarith only [line₂]

/-- On finite marks with distinct Weierstrass abscissae, literal plane collinearity
is equivalent to a zero sum in Mathlib's actual rational point group. -/
theorem marked_chord_iff {D : ℚ} (dn : D≠0) {p q r : Pair}
    (hp : Gap D p) (hq : Gap D q) (hr : Gap D r)
    (hpq : markedX D p.1 p.2≠markedX D q.1 q.2)
    (hpr : markedX D p.1 p.2≠markedX D r.1 r.2)
    (hqr : markedX D q.1 q.2≠markedX D r.1 r.2) :
    mark dn hp+mark dn hq+mark dn hr=0 ↔ WholeSquareAxialSecantLattice.chord (real p) (real q) (real r)=0 := by
  unfold mark marked
  rw [affine_sum_zero_iff _ _ _ hpq hpr hqr, ← chord_cast, Rat.cast_eq_zero]
  have dp := diff_ne dn hp
  have dq := diff_ne dn hq
  have dr := diff_ne dn hr
  have eq := WM_transport (D := D) dp dq dr
  constructor
  · intro h
    rw [h,zero_mul] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ dn))
  · intro h
    rw [h,mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_right (mul_ne_zero (mul_ne_zero dp dq) dr)

theorem flip_gap {D : ℚ} {p : Pair} (hp : Gap D p) : Gap D (flip p) := by
  unfold Gap flip at *
  dsimp
  linear_combination hp

private theorem flip_X (D : ℚ) (p : Pair) :
    markedX D (flip p).1 (flip p).2 = markedX D p.1 p.2 := by
  unfold markedX flip
  dsimp
  rw [show -p.1- -p.2=p.2-p.1 by ring]

/-- Literal reflection of the finite Fermat pair is actual group negation. -/
theorem flip_neg {D : ℚ} (dn : D ≠ 0) {p : Pair} (hp : Gap D p) :
    mark dn (flip_gap hp) = -mark dn hp := by
  unfold mark marked
  rw [Affine.Point.neg_some, Affine.Point.some.injEq, negY_c]
  refine ⟨flip_X D p, ?_⟩
  unfold markedY flip
  dsimp
  rw [show -p.1- -p.2=p.2-p.1 by ring]
  ring

private theorem positive_cast {D : ℚ} {p : Pair} (hp : Positive D p) :
    WholeSquareAxialSecantLattice.positive (D:ℝ) (real p) := by
  have ep : p.2^3-p.1^3=D := hp.2
  exact ⟨by change 0 < (p.1:ℝ); exact_mod_cast hp.1, by unfold WholeSquareAxialSecantLattice.onCurve real; dsimp; exact_mod_cast ep⟩

private theorem pos_X_lt {D : ℚ} (d : 0 < D) {p q : Pair}
    (hp : Positive D p) (hq : Positive D q) (lt : p.1 < q.1) :
    markedX D p.1 p.2 < markedX D q.1 q.2 := by
  have cube := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have ep : p.2^3-p.1^3=D := hp.2
  have eq : q.2^3-q.1^3=D := hq.2
  have p_lt : p.1<p.2 := cube.lt_iff_lt.mp (by linarith only [ep,d])
  have q_lt : q.1<q.2 := cube.lt_iff_lt.mp (by linarith only [eq,d])
  have yy : p.2<q.2 := cube.lt_iff_lt.mp (by linarith only [cube lt,ep,eq])
  have WX (s : Pair) (h : Gap D s) : markedX D s.1 s.2 =
      12*(s.2^2+s.1*s.2+s.1^2) := by
    unfold markedX
    rw [div_eq_iff (diff_ne d.ne' h)]
    unfold Gap at h
    linear_combination -12*h
  rw [WX _ hp.2, WX _ hq.2]
  have p1 := hp.1
  have p2 := p1.trans p_lt
  have q1 := hq.1
  have q2 := q1.trans q_lt
  nlinarith only [pow_lt_pow_left₀ lt p1.le (show (2:ℕ)≠0 by decide),
    pow_lt_pow_left₀ yy p2.le (show (2:ℕ)≠0 by decide), mul_le_mul lt.le yy.le p2.le q1.le]

private theorem pos_X_ne {D : ℚ} (d : 0 < D) {p q : Pair}
    (hp : Positive D p) (hq : Positive D q) (n : p.1≠q.1) :
    markedX D p.1 p.2 ≠ markedX D q.1 q.2 :=
  (lt_or_gt_of_ne n).elim (fun h => (pos_X_lt d hp hq h).ne)
    (fun h => (pos_X_lt d hq hp h).ne.symm)

/-- Group subtraction of the reflected point gives the physical secant polynomial. -/
theorem sum_iff_secant {D : ℚ} (d : 0 < D) {p q r : Pair}
    (hp : Positive D p) (hq : Positive D q) (hr : Positive D r)
    (npq : p.1≠q.1) (npr : p.1≠r.1) (nqr : q.1≠r.1) :
    mark d.ne' hp.2=mark d.ne' hq.2+mark d.ne' hr.2 ↔
      WholeSquareAxialSecantLattice.secantPolynomial (real p) (real q) (real r)=0 := by
  have h := marked_chord_iff d.ne' (flip_gap hp.2) hq.2 hr.2
    (by rw [flip_X]; exact pos_X_ne d hp hq npq)
    (by rw [flip_X]; exact pos_X_ne d hp hr npr)
    (pos_X_ne d hq hr nqr)
  rw [flip_neg d.ne' hp.2] at h
  have rc : real (flip p)=WholeSquareAxialSecantLattice.reflect (real p) := by simp [real,flip,WholeSquareAxialSecantLattice.reflect]
  rw [rc,WholeSquareAxialSecantLattice.reflected_chord,neg_eq_zero] at h
  rw [← h]
  constructor
  · intro e
    rw [e]
    abel
  · intro e
    calc
      mark d.ne' hp.2 = mark d.ne' hp.2 +
          (-mark d.ne' hp.2 + mark d.ne' hq.2 + mark d.ne' hr.2) := by rw [e,add_zero]
      _ = mark d.ne' hq.2+mark d.ne' hr.2 := by abel

/-- On an ordered positive triple, all equal signs and a single opposite sign
at either later mark are impossible. -/
theorem ordered_signs {D : ℚ} (d : 0 < D) {p q r : Pair}
    (hp : Positive D p) (hq : Positive D q) (hr : Positive D r)
    (hx : p.1<q.1) (hy : q.1<r.1) :
    let P := mark d.ne' hp.2
    let Q := mark d.ne' hq.2
    let R := mark d.ne' hr.2
    P+Q+R≠0 ∧ Q≠P+R ∧ R≠P+Q := by
  have dR : 0 < (D:ℝ) := by exact_mod_cast d
  have xR : (real p).1 < (real q).1 := by
    change (p.1:ℝ) < (q.1:ℝ)
    exact_mod_cast hx
  have yR : (real q).1 < (real r).1 := by
    change (q.1:ℝ) < (r.1:ℝ)
    exact_mod_cast hy
  refine ⟨?_,?_,?_⟩
  · intro e
    have c := (marked_chord_iff d.ne' hp.2 hq.2 hr.2
      (pos_X_lt d hp hq hx).ne (pos_X_lt d hp hr (hx.trans hy)).ne
      (pos_X_lt d hq hr hy).ne).mp e
    exact WholeSquareAxialSecantLattice.positive_not_collinear dR (positive_cast hp)
      (positive_cast hq) (positive_cast hr) xR yR c
  · intro e
    have sec := (sum_iff_secant d hq hp hr hx.ne.symm hy.ne (hx.trans hy).ne).mp e
    exact (WholeSquareAxialSecantLattice.reflected_secant_order dR (positive_cast hq)
      (positive_cast hp) (positive_cast hr) (xR.trans yR) sec).1.not_gt xR
  · intro e
    have sec := (sum_iff_secant d hr hp hq (hx.trans hy).ne.symm hy.ne.symm hx.ne).mp e
    exact (WholeSquareAxialSecantLattice.reflected_secant_order dR (positive_cast hr)
      (positive_cast hp) (positive_cast hq) xR sec).1.not_gt (xR.trans yR)

/-- A signed unit relation among the three ordered rational marks is equivalent
to vanishing of the first reflected secant polynomial. -/
theorem signed_relation_iff_secant {D : ℚ} (d : 0 < D) {p q r : Pair}
    (hp : Positive D p) (hq : Positive D q) (hr : Positive D r)
    (hx : p.1<q.1) (hy : q.1<r.1) :
    let P := mark d.ne' hp.2
    let Q := mark d.ne' hq.2
    let R := mark d.ne' hr.2
    (P+Q+R=0 ∨ P=Q+R ∨ Q=P+R ∨ R=P+Q) ↔
      WholeSquareAxialSecantLattice.secantPolynomial (real p) (real q) (real r)=0 := by
  have earliest := sum_iff_secant d hp hq hr hx.ne (hx.trans hy).ne hy.ne
  obtain ⟨all,middle,last⟩ := ordered_signs d hp hq hr hx hy
  refine ⟨?_,fun e => Or.inr (Or.inl (earliest.mpr e))⟩
  rintro (e|e|e|e)
  · exact (all e).elim
  · exact earliest.mp e
  · exact (middle e).elim
  · exact (last e).elim

open WholeSquareAxialSecantLattice (cramer_relation signed_relation_forms det form short_pair_det)

/-- Saturated actual point-pair coordinates give the ordered rational chord. -/
theorem saturated_rank_two_secant {D : ℚ} (d : 0<D) {p q r : Pair}
    (hp : Positive D p) (hq : Positive D q) (hr : Positive D r)
    (hx : p.1<q.1) (hy : q.1<r.1)
    {u v w : ℤ × ℤ} (coords : (ℤ × ℤ) →+ Point D)
    (ep : coords u=mark d.ne' hp.2) (eq : coords v=mark d.ne' hq.2)
    (er : coords w=mark d.ne' hr.2)
    (huv : det u v=1 ∨ det u v= -1) (hvw : det v w=1 ∨ det v w= -1)
    (hwu : det w u=1 ∨ det w u= -1) :
    mark d.ne' hp.2=mark d.ne' hq.2+mark d.ne' hr.2 ∧
      WholeSquareAxialSecantLattice.secantPolynomial (real p) (real q) (real r)=0 := by
  have rel : det v w • mark d.ne' hp.2 + det w u • mark d.ne' hq.2 +
      det u v • mark d.ne' hr.2=0 := by
    simpa only [map_add,map_zsmul,map_zero,ep,eq,er] using congrArg coords (cramer_relation u v w)
  have sec := (signed_relation_iff_secant d hp hq hr hx hy).mp (signed_relation_forms hvw hwu huv rel)
  exact ⟨(sum_iff_secant d hp hq hr hx.ne (hx.trans hy).ne hy.ne).mpr sec,sec⟩

/-- The short-lattice criterion on the same actual rational points. -/
theorem short_rank_two_secant {D : ℚ} (d : 0<D) {p q r : Pair}
    (hp : Positive D p) (hq : Positive D q) (hr : Positive D r)
    (hx : p.1<q.1) (hy : q.1<r.1) {m A B C : ℝ}
    (hm : 0 < m) (hA : m ≤ A) (hB : A ≤ B) (hC : -A ≤ 2*C ∧ 2*C ≤ A)
    {u v w : ℤ × ℤ} (coords : (ℤ × ℤ) →+ Point D)
    (ep : coords u=mark d.ne' hp.2) (eq : coords v=mark d.ne' hq.2)
    (er : coords w=mark d.ne' hr.2)
    (huv : det u v≠0) (hvw : det v w≠0) (hwu : det w u≠0)
    (hu : form A B C u≤(5/3)*m) (hv : form A B C v≤(5/3)*m)
    (hw : form A B C w≤(5/3)*m) :
    mark d.ne' hp.2=mark d.ne' hq.2+mark d.ne' hr.2 ∧
      WholeSquareAxialSecantLattice.secantPolynomial (real p) (real q) (real r)=0 :=
  saturated_rank_two_secant d hp hq hr hx hy coords ep eq er
    (short_pair_det hm hA hB hC huv hu hv) (short_pair_det hm hA hB hC hvw hv hw)
    (short_pair_det hm hA hB hC hwu hw hu)

#print axioms marked_chord_iff
#print axioms flip_neg
#print axioms sum_iff_secant
#print axioms ordered_signs
#print axioms signed_relation_iff_secant
#print axioms saturated_rank_two_secant
#print axioms short_rank_two_secant

end OMA.SemiMagicCubes.WholeSquareAxialSecantActual
