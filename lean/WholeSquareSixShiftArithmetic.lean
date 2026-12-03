import WholeSquareSixShiftDuplication
import ExclusiveDiagonalReduction

/-! The concrete Mordell group and the coarse-to-explicit height comparison. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftArithmetic

open WeierstrassCurve
open ExclusiveDiagonalMW (curve curve_a₁ curve_a₂ curve_a₃ curve_a₄ curve_a₆)
open ExclusiveDiagonalReduction (eqn_c equation_c negY_c addX_c addY_c)
open ExclusiveDiagonalHeight (H one_le_H)
open WholeSquareSixShiftBands
open WholeSquareSixShiftDuplication (twice twice_height F G)

abbrev E := (curve (9:ℚ)).toAffine

theorem nonsingular {x y : ℚ} (e : y^2=x^3+9) : E.Nonsingular x y := by
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero _).mp (equation_c e)
  norm_num [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]

def point (x y : ℚ) (e : y^2=x^3+9) : E.Point := .some x y (nonsingular e)
def B := point 3 6 (by norm_num)
def T := point 0 3 (by norm_num)
def X : E.Point → ℚ | .zero => 0 | .some x _ _ => x
def Y : E.Point → ℚ | .zero => 0 | .some _ y _ => y

theorem no_cube (x : ℚ) : x^3≠ -9 := by
  intro e
  have xd : x.den^3=1 := by simpa [Rat.den_pow] using congrArg Rat.den e
  have x1 : x.den=1 := by
    by_contra h
    have hg : 2≤x.den := by have := x.den_pos; omega
    have := Nat.pow_le_pow_left hg 3
    omega
  have q : x=(x.num:ℚ) := by simpa [x1] using (Rat.num_div_den x).symm
  rw [q] at e
  have z : x.num^3=(-9:ℤ) := by exact_mod_cast e
  rcases le_or_gt x.num (-3) with lo|hi
  · have := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone lo
    omega
  · have := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone (by omega : -2≤x.num)
    omega

theorem double_chart {x y : ℚ} (e : y^2=x^3+9) :
    let m := 3*x^2/(2*y)
    let u := m^2-2*x
    ∃ h : (m*(x-u)-y)^2=u^3+9, (2:ℤ) • point x y e=point u (m*(x-u)-y) h := by
  dsimp only
  have yn : y≠0 := fun h => no_cube x (by rw [h] at e; linarith)
  have ne : y≠E.negY x y := by rw [negY_c]; exact fun h => yn (by linarith)
  have opp : ¬(x=x ∧ y=E.negY x y) := fun h => ne h.2
  have sl : E.slope x x y y=3*x^2/(2*y) := by
    rw [Affine.slope_of_Y_ne rfl ne]
    simp only [negY_c,curve_a₁,curve_a₂,curve_a₄]; ring
  have eq := eqn_c (Affine.nonsingular_add (nonsingular e) (nonsingular e) opp).1
  simp only [addY_c,addX_c,sl] at eq
  have h : (3*x^2/(2*y)*(x-((3*x^2/(2*y))^2-2*x))-y)^2=
      ((3*x^2/(2*y))^2-2*x)^3+9 := by linear_combination eq
  refine ⟨h,?_⟩
  rw [show (2:ℤ) • point x y e=(2:ℕ) • point x y e from rfl,two_nsmul,point,
    Affine.Point.add_some opp]
  unfold point
  congr 1 <;> simp only [addX_c,addY_c,sl] <;> ring

set_option maxHeartbeats 900000 in
theorem chord_chart {x y a b : ℚ} (p : y^2=x^3+9) (q : b^2=a^3+9) (ne : x≠a) :
    let m := (b-y)/(a-x)
    let u := m^2-x-a
    ∃ h : (m*(x-u)-y)^2=u^3+9, point x y p + point a b q=point u (m*(x-u)-y) h := by
  dsimp only
  have opp : ¬(x=a ∧ y=E.negY a b) := fun h => ne h.1
  have sl : E.slope x a y b=(b-y)/(a-x) := by
    rw [Affine.slope_of_X_ne ne,←neg_sub b y,←neg_sub a x,neg_div_neg_eq]
  set m := (b-y)/(a-x)
  have hx : E.addX x a (E.slope x a y b)=m^2-x-a := by rw [addX_c,sl]
  have hy : E.addY x a y (E.slope x a y b)=m*(x-(m^2-x-a))-y := by
    rw [addY_c,sl]; ring
  have eq := eqn_c (Affine.nonsingular_add (nonsingular p) (nonsingular q) opp).1
  rw [hy,hx] at eq
  refine ⟨eq,?_⟩
  unfold point; rw [Affine.Point.add_some opp,Affine.Point.some.injEq]
  exact ⟨hx,hy⟩

theorem neg_chart {x y : ℚ} (e : y^2=x^3+9) :
    -point x y e=point x (-y) (by simpa using e) := by
  unfold point; rw [Affine.Point.neg_some]; congr 1; rw [negY_c]

theorem two_B : (2:ℤ) • B=point (-15/16) (183/64) (by norm_num) := by
  obtain ⟨h,e⟩ := double_chart (x:=3) (y:=6) (by norm_num)
  convert e using 1 <;> norm_num [B,point]

theorem four_B : (4:ℤ) • B=point (497145/238144) (-494391309/116214272) (by norm_num) := by
  rw [show (4:ℤ)=2*2 by decide,mul_zsmul,two_B]
  obtain ⟨h,e⟩ := double_chart (x:= -15/16) (y:=183/64) (by norm_num)
  convert e using 1; norm_num [point]

theorem three_T : (3:ℤ) • T=0 := by
  obtain ⟨h,e⟩ := double_chart (x:=0) (y:=3) (by norm_num)
  have d : (2:ℤ) • T= -T := by
    change (2:ℤ) • point 0 3 _= -point 0 3 _
    rw [neg_chart]; convert e using 1; norm_num [point]
  rw [show (3:ℤ)=2+1 by decide,add_zsmul,d,one_zsmul,neg_add_cancel]

theorem B_add_T : B+T=point (-2) (-1) (by norm_num) := by
  obtain ⟨h,e⟩ := chord_chart (x:=3) (y:=6) (a:=0) (b:=3) (by norm_num) (by norm_num) (by norm_num)
  convert e using 1 <;> norm_num [B,T,point]

theorem B_sub_T : B-T=point 6 (-15) (by norm_num) := by
  rw [sub_eq_add_neg,show -T=point 0 (-3) (by norm_num) from neg_chart _]
  obtain ⟨h,e⟩ := chord_chart (x:=3) (y:=6) (a:=0) (b:= -3) (by norm_num) (by norm_num) (by norm_num)
  convert e using 1 <;> norm_num [B,point]

theorem affine_of_nonzero {P : E.Point} (nz : P≠0) : ∃ x y e, P=point x y e := by
  rcases P with _|⟨x,y,h⟩
  · exact (nz rfl).elim
  · exact ⟨x,y,eqn_c h.1,rfl⟩

noncomputable def naive (P : E.Point) : ℝ := Real.logb 2 (H (X P))/2

theorem double_defect (P : E.Point) : |naive ((2:ℤ) • P)-4*naive P|≤7/2 := by
  by_cases zero : P=0
  · subst P; rw [zsmul_zero]; norm_num [naive,X,Affine.Point.zero_def,H]
  obtain ⟨x,y,e,rfl⟩ := affine_of_nonzero zero
  have yn : y≠0 := fun h => no_cube x (by rw [h] at e; linarith)
  obtain ⟨h,eq⟩ := double_chart e
  have form : G x.num (x.den:ℤ)≠0 := by
    intro g
    have bp : (0:ℤ)<x.den := by exact_mod_cast x.den_pos
    have sq := (mul_eq_zero.mp g).resolve_left (by positivity : 4*(x.den:ℤ)≠0)
    apply no_cube x
    conv_lhs => rw [←Rat.num_div_den x]
    field_simp
    norm_cast
    push_cast
    linarith
  obtain ⟨lower,upper⟩ := twice_height x form
  have dub : (3*x^2/(2*y))^2-2*x=twice x := by rw [double_x e yn]; unfold twice F G; ring
  rw [eq]; unfold naive
  change |Real.logb 2 (H ((3*x^2/(2*y))^2-2*x))/2-4*(Real.logb 2 (H x)/2)|≤7/2
  rw [dub]
  have pos (q : ℚ) : 0<(H q:ℝ) := by exact_mod_cast (show 0<H q from one_le_H q)
  have lo : (H x:ℝ)^4≤2^7*(H (twice x):ℝ) := by
    exact_mod_cast (lower.trans (Nat.mul_le_mul_right _ (by decide : 90≤2^7)))
  have hi : (H (twice x):ℝ)≤2^7*(H x:ℝ)^4 := by
    exact_mod_cast (upper.trans (Nat.mul_le_mul_right _ (by decide : 73≤2^7)))
  have a := Real.logb_le_logb_of_le (b:=2) (by norm_num) (pow_pos (pos x) 4) lo
  have b := Real.logb_le_logb_of_le (b:=2) (by norm_num) (pos (twice x)) hi
  rw [Real.logb_mul (by norm_num) (pos (twice x)).ne',Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at a
  rw [Real.logb_mul (by norm_num) (pow_pos (pos x) 4).ne',Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at b
  norm_num at a b
  rw [abs_le]; constructor <;> linarith only [a,b]

/-- Only the coarse bounded-error characterization of the normalized quadratic
height on the actual group is used. It carries no curve-specific constant. -/
structure HeightLaw where
  value : E.Point → ℝ
  scale : ∀ (n : ℤ) (P : E.Point), value (n • P)=(n:ℝ)^2*value P
  bounded : BddAbove (Set.range fun P => |naive P-value P|)

theorem HeightLaw.precise (h : HeightLaw) (P : E.Point) : |naive P-h.value P|≤7/6 := by
  let S := Set.range fun Q => |naive Q-h.value Q|
  have sn : S.Nonempty := ⟨_,⟨P,rfl⟩⟩
  have bd (Q : E.Point) : |naive Q-h.value Q| ≤ sSup S := le_csSup h.bounded ⟨Q,rfl⟩
  have all (Q : E.Point) : |naive Q-h.value Q|≤(sSup S+7/2)/4 := by
    have tr := abs_add_le (naive ((2:ℤ) • Q)-h.value ((2:ℤ) • Q))
      (4*naive Q-naive ((2:ℤ) • Q))
    have form : naive ((2:ℤ) • Q)-h.value ((2:ℤ) • Q)+(4*naive Q-naive ((2:ℤ) • Q))=
        4*(naive Q-h.value Q) := by rw [h.scale]; push_cast; ring
    rw [form,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_sub_comm (4*naive Q)] at tr
    linarith [double_defect Q,bd ((2:ℤ) • Q)]
  have sup := csSup_le sn (fun z hz => by obtain ⟨Q,rfl⟩ := hz; exact all Q)
  linarith [bd P]

theorem HeightLaw.base (h : HeightLaw) : 1/3<h.value B ∧ h.value B<2/3 := by
  have acc := h.precise ((4:ℤ) • B)
  rw [abs_le,h.scale] at acc
  have M : H (X ((4:ℤ) • B))=497145 := by rw [four_B]; decide +kernel
  have low := Real.logb_le_logb_of_le (b:=(2:ℝ)) (by norm_num) (by positivity : (0:ℝ)<2^18)
    (by norm_num : (2:ℝ)^18≤497145)
  have high := (Real.logb_lt_logb_iff (b:=(2:ℝ)) (by norm_num) (by norm_num : (0:ℝ)<497145)
    (by positivity : (0:ℝ)<2^19)).mpr (by norm_num)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at low high
  unfold naive at acc; rw [M] at acc; norm_num at acc low high ⊢; constructor <;> linarith

#print axioms nonsingular
#print axioms no_cube
#print axioms double_chart
#print axioms chord_chart
#print axioms neg_chart
#print axioms two_B
#print axioms four_B
#print axioms three_T
#print axioms B_add_T
#print axioms B_sub_T
#print axioms affine_of_nonzero
#print axioms double_defect
#print axioms HeightLaw.precise
#print axioms HeightLaw.base

end OMA.SemiMagicCubes.WholeSquareSixShiftArithmetic
