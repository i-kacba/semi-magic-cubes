import WholeSquareLineDifference
import CubeRectangle

/-! Paired perpendicular secants on one additive rectangle. -/
namespace OMA.SemiMagicCubes.WholeSquarePerpendicularLabel

/-- Raw affine coordinates of the difference from \((a,b)\) to \((c,d)\)
on the horizontal gap cubic. -/
def labelX {F : Type*} [Field F] (a b c d : F) : F :=
  d-a+3*(b+c)^2*(b*d-a*c)/((a+d)^3-(b+c)^3)

def labelY {F : Type*} [Field F] (a b c d : F) : F :=
  c-b+3*(a+d)^2*(b*d-a*c)/((a+d)^3-(b+c)^3)

/-- The horizontal and perpendicular chords have the same linear part.
Only their intercept changes when the middle two roots are swapped. -/
theorem chord_endpoints {F : Type*} [CommRing F] (a b c d : F) :
    (a+d)*c-(b+c)*d+(b*d-a*c)=0 ∧
    (a+d)*(-b)-(b+c)*(-a)+(b*d-a*c)=0 ∧
    (a+d)*b-(b+c)*d+(c*d-a*b)=0 ∧
    (a+d)*(-c)-(b+c)*(-a)+(c*d-a*b)=0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-- Vieta's two sums identify the difference, the inverse of the third
intersection of the chord. The geometric input is the chord law and
the two coefficient-sum formulas for the third intersection. -/
theorem coordinates_from_vieta {F : Type*} [Field F] {a b c d x y : F}
    (xs : c-b+x = -3*(a+d)^2*(b*d-a*c)/((a+d)^3-(b+c)^3))
    (ys : d-a+y = -3*(b+c)^2*(b*d-a*c)/((a+d)^3-(b+c)^3)) :
    -y=labelX a b c d ∧ -x=labelY a b c d := by
  constructor
  · unfold labelX
    linear_combination -ys
  · unfold labelY
    linear_combination -xs

theorem raw_label_forms {F : Type*} [Field F] {a b c d : F}
    (m : b+c ≠ 0) (r : d-a ≠ 0) (l : (a+d)^3-(b+c)^3 ≠ 0) :
    let t := (a+d)/(b+c)
    let q := (c-b)/(d-a)
    let k := 2*((a+d)^3-(b+c)^3)/((d-a)*(b+c)^3)
    k*labelX a b c d=2*t^3+1-3*t*q ∧
    k*labelY a b c d=3*t^2-(t^3+2)*q ∧
    k*labelX a c b d=2*t^3+1+3*t*q ∧
    k*labelY a c b d=3*t^2+(t^3+2)*q := by
  dsimp only [labelX,labelY]
  rw [add_comm c b]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [m,r,l] <;> ring

/-- Eliminating the antisymmetric part leaves a checkable sextic in the
ratio of the two opposite-corner sums. -/
theorem paired_sextic {F : Type*} [Field F] [CharZero F] {t q u v : F}
    (eh : u*(2*t^3+1-3*t*q)=3*t^2-(t^3+2)*q)
    (ev : v*(2*t^3+1+3*t*q)=3*t^2+(t^3+2)*q) :
    (u+v)*(t^6+7*t^3+1)-(6*t^4+3*t)*u*v-(3*t^5+6*t^2)=0 := by
  linear_combination (1/2)*(t^3+2-3*t*v)*eh-(1/2)*(3*t*u-t^3-2)*ev

theorem recover_antisymmetric {t q u : ℚ} (t1 : t ≠ 1)
    (h : u*(2*t^3+1-3*t*q)=3*t^2-(t^3+2)*q) :
    3*t*u-t^3-2 ≠ 0 ∧ q=(u*(2*t^3+1)-3*t^2)/(3*t*u-t^3-2) := by
  have eq : q*(3*t*u-t^3-2)=u*(2*t^3+1)-3*t^2 := by linear_combination -h
  have zn : 3*t*u-t^3-2 ≠ 0 := by
    intro z
    have e : u*(2*t^3+1)-3*t^2=0 := by rw [z,mul_zero] at eq; exact eq.symm
    have s : 2*(t^3-1)^2=0 := by
      linear_combination 3*t*e-(2*t^3+1)*z
    have nonzero : t^3-1 ≠ 0 := by
      intro ez
      apply t1
      apply (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).injective
      simpa only [one_pow] using sub_eq_zero.mp ez
    exact (mul_ne_zero (by decide) (pow_ne_zero _ nonzero)) s
  exact ⟨zn,(eq_div_iff zn).mpr eq⟩

theorem normalized_rectangle {a b c d : ℚ}
    (m : 0 < b+c) (r : 0 < d-a) (l : a+d < b+c)
    (cube : a^3+d^3=b^3+c^3) :
    let t := (a+d)/(b+c)
    let q := (c-b)/(d-a)
    let R := (d-a)/(b+c)
    t-q^2 > 0 ∧ R^2=(1-t^3)/(3*(t-q^2)) ∧
      2*(a/(b+c))=t-R ∧ 2*(d/(b+c))=t+R ∧
      2*(b/(b+c))=1-q*R ∧ 2*(c/(b+c))=1+q*R := by
  dsimp only
  let t := (a+d)/(b+c)
  let q := (c-b)/(d-a)
  let R := (d-a)/(b+c)
  have e : 3*(t-q^2)*R^2=1-t^3 := by
    dsimp [t,q,R]
    field_simp [m.ne',r.ne']
    linear_combination 4*cube
  have tl : t < 1 := (div_lt_one m).mpr l
  have right : 0 < 1-t^3 := by
    have lo := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)) tl
    simpa only [one_pow] using sub_pos.mpr lo
  have Rpos : 0 < R := div_pos r m
  have qp : 0 < t-q^2 := by
    have hp := pos_of_mul_pos_left (e.symm ▸ right) (sq_nonneg R)
    linarith only [hp]
  have rs : R^2=(1-t^3)/(3*(t-q^2)) :=
    (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact e)
  refine ⟨qp,rs,?_,?_,?_,?_⟩ <;> field_simp [m.ne',r.ne'] <;> ring

/-- In a positive distinct rectangle the common denominator of the two
secants and the signed diagonal difference are both nonzero. -/
theorem nondegenerate_rectangle {a b c d : ℤ} (ap : 0 < a) (ab : a < b) (ac : a < c)
    (bd : b < d) (cd : c < d) (bc : b ≠ c) (cube : a^3+d^3=b^3+c^3) :
    0 < b+c ∧ 0 < d-a ∧ a+d < b+c ∧ c-b ≠ 0 := by
  have mix := mixed_difference_pos a b c d ap ab ac cube
  exact ⟨by omega,by omega,by omega,sub_ne_zero.mpr bc.symm⟩


open Polynomial

noncomputable def ratioPolynomial (u v : ℚ) : ℚ[X] :=
  C (u+v)*X^6-C 3*X^5-C (6*u*v)*X^4+C (7*(u+v))*X^3-
    C 6*X^2-C (3*u*v)*X+C (u+v)

theorem ratioPolynomial_nonzero (u v : ℚ) : ratioPolynomial u v ≠ 0 := by
  intro h
  have c := congrArg (fun p : ℚ[X] => p.coeff 5) h
  simp only [ratioPolynomial,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at c
  norm_num at c

theorem ratioPolynomial_degree (u v : ℚ) : (ratioPolynomial u v).natDegree ≤ 6 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have c (m : ℕ) (hm : m ≤ 6) : n ≠ m := by omega
  simp only [ratioPolynomial,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,
    c 6 (by decide),c 5 (by decide),c 4 (by decide),c 3 (by decide),c 2 (by decide),
    c 1 (by decide),c 0 (by decide),if_false,sub_zero,add_zero]

/-- The projective parameters recovered from two rational label slopes. -/
def compatible (u v : ℚ) : Set (ℚ × ℚ × ℚ) := {w |
  let t := w.1
  let q := w.2.1
  let R := w.2.2
  0 < t ∧ t < 1 ∧ 0 < R ∧
  u*(2*t^3+1-3*t*q)=3*t^2-(t^3+2)*q ∧
  v*(2*t^3+1+3*t*q)=3*t^2+(t^3+2)*q ∧
  R^2=(1-t^3)/(3*(t-q^2))}

theorem compatible_six (u v : ℚ) : (compatible u v).ncard ≤ 6 := by
  apply le_trans _ (ncard_rootSet_le (ratioPolynomial u v) ℚ |>.trans
    (ratioPolynomial_degree u v))
  apply Set.ncard_le_ncard_of_injOn Prod.fst _ _ (rootSet_finite _ _)
  · rintro ⟨t,q,R⟩ ⟨_,_,_,eh,ev,_⟩
    rw [mem_rootSet_of_ne (ratioPolynomial_nonzero u v)]
    have e := paired_sextic eh ev
    change aeval t (ratioPolynomial u v)=0
    simp [ratioPolynomial]
    linear_combination e
  · rintro ⟨t,q,R⟩ ⟨_,tl,Rp,eh,_,rs⟩ ⟨t',q',R'⟩ ⟨_,_,Rp',eh',_,rs'⟩ same
    change t=t' at same
    subst t'
    have eqq := ((recover_antisymmetric tl.ne eh).2).trans ((recover_antisymmetric tl.ne eh').2).symm
    change q = q' at eqq
    subst q'
    have sq := rs.trans rs'.symm
    have rr : R=R' := (pow_left_inj₀ Rp.le Rp'.le (by decide : (2:ℕ)≠0)).mp sq
    subst R'
    rfl


/-- A rational affine difference on a gap cubic from a positive pair has
neither affine coordinate zero. -/
theorem affine_difference_nonzero {a b x y : ℚ} (ap : 0 < a) (ab : a < b)
    (curve : y^3-x^3=b^3-a^3) : x ≠ 0 ∧ y ≠ 0 := by
  have bp := ap.trans ab
  have gp := sub_pos.mpr ((Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)) ab)
  have noCube (z : ℚ) (hz : z^3=b^3-a^3) : False := by
    have nz : z ≠ 0 := by intro e; rw [e,zero_pow (by decide : 3 ≠ 0)] at hz; exact gp.ne' hz.symm
    exact fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree a z b ap.ne' nz bp.ne'
      (by linear_combination hz)
  constructor
  · intro hx
    apply noCube y
    simpa [hx] using curve
  · intro hy
    apply noCube (-x)
    rw [hy] at curve
    linear_combination curve

/-- An admissible positive rectangle furnishes one of the six possible
projective parameter triples recovered from its two perpendicular labels. -/
theorem actual_compatible {a b c d : ℚ}
    (m : 0 < b+c) (r : 0 < d-a) (l : a+d < b+c) (ln : 0 < a+d)
    (cube : a^3+d^3=b^3+c^3)
    (hx : labelX a b c d ≠ 0) (vx : labelX a c b d ≠ 0) :
    ((a+d)/(b+c),(c-b)/(d-a),(d-a)/(b+c)) ∈
      compatible (labelY a b c d/labelX a b c d) (labelY a c b d/labelX a c b d) := by
  have gap := sub_ne_zero.mpr ((Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)) l).ne
  obtain ⟨fx,fy,gx,gy⟩ := raw_label_forms m.ne' r.ne' gap
  have ⟨_,rs,_,_,_,_⟩ := normalized_rectangle m r l cube
  exact ⟨div_pos ln m,(div_lt_one m).mpr l,div_pos r m,
    by rw [← fx,← fy]; field_simp [hx],
    by rw [← gx,← gy]; field_simp [vx],
    rs⟩

#print axioms chord_endpoints
#print axioms coordinates_from_vieta
#print axioms raw_label_forms
#print axioms paired_sextic
#print axioms recover_antisymmetric
#print axioms normalized_rectangle
#print axioms nondegenerate_rectangle
#print axioms ratioPolynomial_nonzero
#print axioms ratioPolynomial_degree
#print axioms compatible_six
#print axioms affine_difference_nonzero
#print axioms actual_compatible
end OMA.SemiMagicCubes.WholeSquarePerpendicularLabel
