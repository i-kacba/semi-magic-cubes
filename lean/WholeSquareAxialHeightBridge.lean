import WholeSquareAxialSecantHeight
import ExclusiveDiagonalReduction
import ThreeRationalTranslates
import AxialGapSearch

/-! The ratio height on the actual rational Mordell model of a cube gap. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialHeightBridge

open WeierstrassCurve
open ExclusiveDiagonalMW (curve curve_a₁ curve_a₂ curve_a₄)
open ExclusiveDiagonalReduction (negY_c addX_c addY_c eqn_c equation_c)
open WholeSquareAxialSecantHeight (form height duplication_height canonical_comparison)
open ThreeRationalTranslates (CubeFree)
open Filter Topology

abbrev E (D : ℚ) := (curve (-(432*D^2))).toAffine
abbrev Point (D : ℚ) := (E D).Point

/-- Ratio of the two cube roots, with the point at infinity represented by [1:1]. -/
def raw {D : ℚ} : Point D → ℚ × ℚ
  | .zero => (1,1)
  | .some _ Y _ => (Y-36*D,Y+36*D)

def Rep {D : ℚ} (P : Point D) (a b : ℚ) : Prop :=
  ∃ t : ℚ, t ≠ 0 ∧ raw P = (t*a,t*b)

theorem raw_nonzero {D : ℚ} (dn : D ≠ 0) (P : Point D) :
    (raw P).1 ≠ 0 ∨ (raw P).2 ≠ 0 := by
  cases P with
  | zero => simp [raw]
  | some X Y h =>
      change Y-36*D ≠ 0 ∨ Y+36*D ≠ 0
      by_contra! hz
      exact dn (by linarith [hz.1,hz.2])

theorem affine_decode {D X Y : ℚ} (dn : D ≠ 0) (h : (E D).Nonsingular X Y) :
    X ≠ 0 ∧ ((Y+36*D)/(6*X))^3 - ((Y-36*D)/(6*X))^3 = D := by
  have e : Y^2 = X^3-432*D^2 := by simpa [sub_eq_add_neg] using eqn_c h.1
  have xn : X ≠ 0 := by
    intro hz
    rw [hz] at e
    nlinarith [sq_nonneg Y, sq_pos_of_ne_zero dn]
  refine ⟨xn,?_⟩
  rw [div_pow, div_pow, ← sub_div, div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) xn))]
  linear_combination 216*D*e

theorem decoded_pair {D a b : ℚ} (dn : D ≠ 0) {P : Point D} (nonzero : P ≠ 0)
    (r : Rep P a b) : ∃ t : ℚ, t ≠ 0 ∧ t^3*(b^3-a^3)=D := by
  cases P with
  | zero => exact (nonzero rfl).elim
  | some X Y h =>
      obtain ⟨tn,tne,eq⟩ := r
      change (Y-36*D,Y+36*D) = (tn*a,tn*b) at eq
      obtain ⟨ea,eb⟩ := Prod.mk.inj eq
      obtain ⟨xn, xeq⟩ := affine_decode dn h
      refine ⟨tn/(6*X), div_ne_zero tne (by positivity),?_⟩
      rw [ea,eb] at xeq
      calc
        _ = ((tn*b)/(6*X))^3 - ((tn*a)/(6*X))^3 := by
          rw [←div_mul_eq_mul_div, ←div_mul_eq_mul_div]
          ring
        _ = D := xeq

private theorem nonsingular {D X Y : ℚ} (dn : D ≠ 0)
    (e : Y^2 = X^3-432*D^2) : (E D).Nonsingular X Y := by
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero _).mp
  · apply equation_c
    simpa [sub_eq_add_neg] using e
  · simp [curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈,dn]

def markedX (D x y : ℚ) : ℚ := 12*D/(y-x)
def markedY (D x y : ℚ) : ℚ := 36*D*(x+y)/(y-x)

theorem marked_equation {D x y : ℚ} (dn : D ≠ 0) (h : y^3-x^3=D) :
    markedY D x y ^ 2 = markedX D x y ^ 3-432*D^2 := by
  have hn : y-x ≠ 0 := by
    intro hz
    have eq := sub_eq_zero.mp hz
    exact dn (by simpa [eq] using h.symm)
  unfold markedY markedX
  field_simp [hn]
  linear_combination 1728*h

def marked {D x y : ℚ} (dn : D ≠ 0) (h : y^3-x^3=D) : Point D :=
  .some _ _ (nonsingular dn (marked_equation dn h))

theorem marked_rep {D x y : ℚ} (dn : D ≠ 0) (h : y^3-x^3=D) :
    Rep (marked dn h) x y := by
  have hn : y-x ≠ 0 := by
    intro hz
    have eq := sub_eq_zero.mp hz
    exact dn (by simpa [eq] using h.symm)
  refine ⟨72*D/(y-x), div_ne_zero (mul_ne_zero (by norm_num) dn) hn,?_⟩
  change (markedY D x y-36*D,markedY D x y+36*D) = _
  apply Prod.ext <;> dsimp [markedY] <;> field_simp [hn] <;> ring

private theorem doubleY_identity {D X Y : ℚ} (yn : Y ≠ 0)
    (e : Y^2=X^3-432*D^2) :
    let m := 3*X^2/(2*Y)
    let T := m*(X-(m^2-X-X))-Y
    form (Y+36*D) (Y-36*D) = (-8*Y^3)*(T-36*D) ∧
    form (Y-36*D) (Y+36*D) = (-8*Y^3)*(T+36*D) := by
  let m := 3*X^2/(2*Y)
  let T := m*(X-(m^2-X-X))-Y
  change form (Y+36*D) (Y-36*D) = (-8*Y^3)*(T-36*D) ∧
    form (Y-36*D) (Y+36*D) = (-8*Y^3)*(T+36*D)
  have h : (-8*Y^3)*T = -Y^4+6*Y^2*(36*D)^2+3*(36*D)^4 := calc
    _ = -36*X^3*Y^2+27*(X^3)^2+8*Y^4 := by dsimp [T,m]; field_simp [yn]; ring
    _ = _ := by rw [show X^3=Y^2+432*D^2 by linarith]; ring
  constructor
  · rw [mul_sub,h]; unfold form; ring
  · rw [mul_add,h]; unfold form; ring

theorem raw_double {D : ℚ} (dn : D ≠ 0) (P : Point D) :
    Rep (P+P) (form (raw P).2 (raw P).1) (form (raw P).1 (raw P).2) := by
  cases P with
  | zero =>
      refine ⟨-1, by norm_num,?_⟩
      change (1,1) = ((-1:ℚ)*form 1 1,(-1:ℚ)*form 1 1)
      norm_num [form]
  | some X Y h =>
      have e : Y^2=X^3-432*D^2 := by simpa [sub_eq_add_neg] using eqn_c h.1
      by_cases yz : Y = 0
      · subst Y
        rw [Affine.Point.add_self_of_Y_eq (by simp : (0:ℚ) = (E D).negY X 0)]
        let K := 3*(36*D)^4
        have kp : K ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) dn))
        refine ⟨K⁻¹, inv_ne_zero kp,?_⟩
        change (1,1)= (K⁻¹*form (0+36*D) (0-36*D),K⁻¹*form (0-36*D) (0+36*D))
        have a : form (0+36*D) (0-36*D) = K := by dsimp [form,K]; ring
        have b : form (0-36*D) (0+36*D) = K := by dsimp [form,K]; ring
        rw [a,b,inv_mul_cancel₀ kp]
      · have opp : Y ≠ (E D).negY X Y := by rw [negY_c]; exact fun hz => yz (by linarith)
        rw [Affine.Point.add_self_of_Y_ne opp]
        have slope : (E D).slope X X Y Y = 3*X^2/(2*Y) := by
          rw [Affine.slope_of_Y_ne rfl opp]
          simp only [negY_c,curve_a₁,curve_a₂,curve_a₄]
          ring
        let m := 3*X^2/(2*Y)
        let T := m*(X-(m^2-X-X))-Y
        have addY : (E D).addY X X Y ((E D).slope X X Y Y) = T := by
          rw [addY_c,slope]
          dsimp [T,m]
          ring
        have k : (-8*Y^3) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ yz)
        refine ⟨(-8*Y^3)⁻¹,inv_ne_zero k,?_⟩
        change ((E D).addY X X Y ((E D).slope X X Y Y)-36*D,
          (E D).addY X X Y ((E D).slope X X Y Y)+36*D) =
          ((-8*Y^3)⁻¹*form (Y+36*D) (Y-36*D),(-8*Y^3)⁻¹*form (Y-36*D) (Y+36*D))
        rw [addY]
        obtain ⟨h₁,h₂⟩ := doubleY_identity yz e
        change form (Y+36*D) (Y-36*D) = (-8*Y^3)*(T-36*D) at h₁
        change form (Y-36*D) (Y+36*D) = (-8*Y^3)*(T+36*D) at h₂
        rw [h₁,h₂,←mul_assoc,inv_mul_cancel₀ k,one_mul,←mul_assoc,inv_mul_cancel₀ k,one_mul]

def primitive {D : ℚ} (P : Point D) : ℤ × ℤ :=
  if (raw P).2 = 0 then (1,0)
  else let q := (raw P).1/(raw P).2; (q.num,q.den)

theorem primitive_coprime {D : ℚ} (P : Point D) :
    IsCoprime (primitive P).1 (primitive P).2 := by
  unfold primitive
  split_ifs
  · exact isCoprime_one_left
  · exact Rat.isCoprime_num_den _

theorem primitive_rep {D : ℚ} (dn : D ≠ 0) (P : Point D) :
    Rep P (primitive P).1 (primitive P).2 := by
  unfold primitive
  split_ifs with b
  · refine ⟨(raw P).1, (raw_nonzero dn P).resolve_right (not_not_intro b),?_⟩
    exact Prod.ext (by simp) (by simp [b])
  · let q := (raw P).1/(raw P).2
    have qd : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    refine ⟨(raw P).2/q.den,div_ne_zero b qd,?_⟩
    apply Prod.ext
    · change (raw P).1=(raw P).2/q.den * q.num
      calc
        _ = (raw P).2*q := by dsimp [q]; field_simp [b]
        _ = (raw P).2*((q.num:ℚ)/q.den) := congrArg _ q.num_div_den.symm
        _ = _ := by ring
    · change (raw P).2=(raw P).2/q.den * q.den
      field_simp [qd]

private theorem form_scale (t a b : ℚ) :
    form (t*a) (t*b) = t^4*form a b := by unfold form; ring

private theorem cast_form (a b : ℤ) :
    ((form a b : ℤ) : ℚ) = form (a:ℚ) (b:ℚ) := by unfold form; push_cast; ring

theorem primitive_double_rep {D : ℚ} (dn : D ≠ 0) (P : Point D) :
    Rep (P+P)
      (form (primitive P).2 (primitive P).1 : ℤ)
      (form (primitive P).1 (primitive P).2 : ℤ) := by
  obtain ⟨t,tn,tr⟩ := primitive_rep dn P
  obtain ⟨s,sn,sr⟩ := raw_double dn P
  refine ⟨s*t^4, mul_ne_zero sn (pow_ne_zero _ tn),?_⟩
  rw [tr] at sr
  simpa only [Prod.fst,Prod.snd,form_scale,mul_assoc,cast_form] using sr

/-- Every integral representative is an integral multiple of the primitive one. -/
theorem integral_rep {D : ℚ} (dn : D ≠ 0) {P : Point D} {a b : ℤ}
    (h : Rep P a b) :
    ∃ k : ℤ, k ≠ 0 ∧ a=k*(primitive P).1 ∧ b=k*(primitive P).2 := by
  obtain ⟨t,tn,tr⟩ := primitive_rep dn P
  obtain ⟨s,sn,sr⟩ := h
  obtain ⟨p,q,pq⟩ := primitive_coprime P
  let k := p*a+q*b
  have ea : s*(a:ℚ)=t*(primitive P).1 := congrArg Prod.fst (sr.symm.trans tr)
  have eb : s*(b:ℚ)=t*(primitive P).2 := congrArg Prod.snd (sr.symm.trans tr)
  have pq' : (p:ℚ)*(primitive P).1+(q:ℚ)*(primitive P).2=1 := by exact_mod_cast pq
  have kt : s*(k:ℚ)=t := by
    dsimp [k]; push_cast
    linear_combination (p:ℚ)*ea+(q:ℚ)*eb+t*pq'
  have nz : k ≠ 0 := by intro z; rw [z,Int.cast_zero,mul_zero] at kt; exact tn kt.symm
  refine ⟨k,nz,?_,?_⟩
  · have eq : (a:ℚ)=(k:ℚ)*(primitive P).1 := by
      apply mul_left_cancel₀ sn
      rw [←mul_assoc,kt,ea]
    exact_mod_cast eq
  · have eq : (b:ℚ)=(k:ℚ)*(primitive P).2 := by
      apply mul_left_cancel₀ sn
      rw [←mul_assoc,kt,eb]
    exact_mod_cast eq

def H {D : ℚ} (P : Point D) : ℝ := height (primitive P).1 (primitive P).2

private theorem abs_int_ge_one {a : ℤ} (ha : a ≠ 0) : (1:ℝ) ≤ |(a:ℝ)| := by
  have h : (0:ℤ) < |a| := abs_pos.mpr ha
  have h' : (1:ℤ) ≤ |a| := by omega
  exact_mod_cast h'

theorem H_ge_one {D : ℚ} (P : Point D) : 1 ≤ H P := by
  by_cases a : (primitive P).1 = 0
  · have b : (primitive P).2 ≠ 0 := by
      obtain ⟨u,v,e⟩ := primitive_coprime P
      intro b
      norm_num [a,b] at e
    unfold H height
    exact (abs_int_ge_one b).trans (le_max_right _ _)
  · unfold H height
    exact (abs_int_ge_one a).trans (le_max_left _ _)

theorem H_double {D : ℚ} (dn : D ≠ 0) (P : Point D) :
    H P ^ 4 ≤ 6*H (P+P) ∧ H (P+P) ≤ 3*H P ^ 4 := by
  obtain ⟨k,kn,hu,hv⟩ := integral_rep dn (primitive_double_rep dn P)
  rcases lt_or_gt_of_ne kn with neg | pos
  · have hu' : form (primitive P).2 (primitive P).1 = -k * (-(primitive (P+P)).1) := by
      simpa only [neg_mul_neg] using hu
    have hv' : form (primitive P).1 (primitive P).2 = -k * (-(primitive (P+P)).2) := by
      simpa only [neg_mul_neg] using hv
    simpa [H,height] using duplication_height (primitive_coprime P) (neg_pos.mpr neg) hu' hv'
  · exact duplication_height (primitive_coprime P) pos hu hv

/-- A rational cube times a positive cube-free integer is integral only if the
rational base of the cube is integral. Its sign is unrestricted. -/
theorem cube_scale_integral {d : ℕ} (dp : 0 < d) (df : CubeFree d) {z : ℤ} {q : ℚ}
    (eq : (z:ℚ) = (d:ℚ)*q^3) : ∃ k : ℤ, q = k ∧ z = (d:ℤ)*k^3 := by
  have dvd := Rat.den_dvd z (d:ℤ)
  rw [Rat.divInt_eq_div] at dvd
  push_cast at dvd
  rw [eq,mul_comm (d:ℚ),mul_div_cancel_right₀ _ (by positivity : (d:ℚ)≠0),
    Rat.den_pow] at dvd
  have d' : q.den^3 ∣ d := by exact_mod_cast dvd
  have qd : q.den=1 := by by_contra hn; exact df q.den (by have := q.den_pos; omega) d'
  have e : q=(q.num:ℚ) := (Rat.coe_int_num_of_den_eq_one qd).symm
  refine ⟨q.num,e,?_⟩
  rw [e] at eq
  exact_mod_cast eq

/-- This lower bound applies on the original twist as well as on its reduced
model. No integrality of its affine coordinates is used. -/
theorem cube_free_divisor {D : ℚ} {d m : ℕ} (dp : 0 < d) (mp : 0 < m) (df : CubeFree d)
    (scale : D=(d:ℚ)*(m:ℚ)^3) {P : Point D} (nonzero : P ≠ 0) :
    (d:ℤ) ∣ (primitive P).2^3-(primitive P).1^3 := by
  have dn : D≠0 := by rw [scale]; positivity
  obtain ⟨t,tn,eq⟩ := decoded_pair dn nonzero (primitive_rep dn P)
  let z := (primitive P).2^3-(primitive P).1^3
  have e : (z:ℚ) = (d:ℚ)*((m:ℚ)/t)^3 := by
    push_cast [z]
    rw [div_pow, ←mul_div_assoc, eq_div_iff (pow_ne_zero _ tn)]
    rw [mul_comm]
    exact eq.trans scale
  obtain ⟨k,_,zk⟩ := cube_scale_integral dp df e
  exact ⟨k^3,zk⟩

theorem cube_free_H {D : ℚ} {d m : ℕ} (dp : 0 < d) (mp : 0 < m) (df : CubeFree d)
    (scale : D=(d:ℚ)*(m:ℚ)^3) {P : Point D} (nonzero : P ≠ 0) :
    (d:ℝ) ≤ 2*(H P)^3 := by
  let z := (primitive P).2^3-(primitive P).1^3
  have dn : D≠0 := by rw [scale]; positivity
  obtain ⟨t,_,e⟩ := decoded_pair dn nonzero (primitive_rep dn P)
  have zne : z ≠ 0 := by
    intro z0
    have hz : ((primitive P).2:ℚ)^3-((primitive P).1:ℚ)^3=0 := by exact_mod_cast z0
    rw [hz,mul_zero] at e
    exact dn e.symm
  obtain ⟨k,zk⟩ := cube_free_divisor dp mp df scale nonzero
  have zcap : (d:ℝ) ≤ |(z:ℝ)| := by
    have k0 : k ≠ 0 := by intro h; exact zne (by simpa [h] using zk)
    have mul : (z:ℝ) = (d:ℝ)*(k:ℝ) := by exact_mod_cast zk
    rw [mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤d)]
    simpa using mul_le_mul_of_nonneg_left (abs_int_ge_one k0) (show (0:ℝ)≤d by positivity)
  have pa := pow_le_pow_left₀ (abs_nonneg ((primitive P).1:ℝ))
    (le_max_left |((primitive P).1:ℝ)| |((primitive P).2:ℝ)|) 3
  have pb := pow_le_pow_left₀ (abs_nonneg ((primitive P).2:ℝ))
    (le_max_right |((primitive P).1:ℝ)| |((primitive P).2:ℝ)|) 3
  apply zcap.trans
  dsimp only [z,H,height]
  push_cast
  calc
    _ ≤ |((primitive P).2:ℝ)|^3 + |((primitive P).1:ℝ)|^3 := by
      rw [←abs_pow,←abs_pow]
      simpa only [sub_zero,zero_sub,abs_neg] using
        abs_sub_le (((primitive P).2:ℝ)^3) (0:ℝ) (((primitive P).1:ℝ)^3)
    _ ≤ _ := by linarith only [pa,pb]

theorem H_of_integral_pair {D : ℚ} (dn : D ≠ 0) {P : Point D} {x y : ℤ}
    (xp : 0<x) (xy : x<y) (h : Rep P x y) :
    (H P)^2 < (y^3-x^3:ℤ) := by
  obtain ⟨k,kn,ha,hb⟩ := integral_rep dn h
  have bound {a b : ℤ} (e : a=k*b) : |(b:ℝ)| ≤ |(a:ℝ)| := by
    have h' : (a:ℝ)=(k:ℝ)*(b:ℝ) := by exact_mod_cast e
    rw [h',abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_int_ge_one kn) (abs_nonneg (b:ℝ))
  have xmax : |(x:ℝ)| ≤ y := by rw [abs_of_pos (by exact_mod_cast xp)]; exact_mod_cast xy.le
  have ymax : |(y:ℝ)| = y := abs_of_pos (by exact_mod_cast xp.trans xy)
  have hp : H P ≤ y := max_le ((bound ha).trans xmax) ((bound hb).trans_eq ymax)
  exact (pow_le_pow_left₀ (zero_le_one.trans (H_ge_one P)) hp 2).trans_lt
    (by exact_mod_cast AxialSearch.square_lt_cube_gap xp xy)

theorem scaled_mark_gap {d m : ℕ} {x y : ℤ} (mp : 0 < m)
    (gap : y^3-x^3=(d:ℤ)*(m:ℤ)^3) :
    ((y:ℚ)/m)^3-((x:ℚ)/m)^3=(d:ℚ) := by
  rw [div_pow,div_pow,←sub_div]
  apply (div_eq_iff (pow_ne_zero _ (by positivity))).mpr
  exact_mod_cast gap

def scaledMark {d m : ℕ} {x y : ℤ} (dp : 0 < d) (mp : 0 < m)
    (gap : y^3-x^3=(d:ℤ)*(m:ℤ)^3) : Point d :=
  marked (by positivity) (scaled_mark_gap mp gap)

theorem scaled_mark_rep {d m : ℕ} {x y : ℤ} (dp : 0 < d) (mp : 0 < m)
    (gap : y^3-x^3=(d:ℤ)*(m:ℤ)^3) : Rep (scaledMark dp mp gap) x y := by
  obtain ⟨s,sn,sr⟩ := marked_rep (by positivity : (d:ℚ)≠0) (scaled_mark_gap mp gap)
  refine ⟨s/(m:ℚ),div_ne_zero sn (by positivity),?_⟩
  change raw (scaledMark dp mp gap) = _ at sr
  rw [sr]
  apply Prod.ext <;> dsimp <;> rw [div_mul_eq_mul_div, mul_div_assoc]

theorem scaled_mark_height {d m : ℕ} {x y : ℤ} (dp : 0 < d) (mp : 0 < m)
    (gap : y^3-x^3=(d:ℤ)*(m:ℤ)^3) (xp : 0<x) (xy : x<y) :
    H (scaledMark dp mp gap)^2 < (y^3-x^3:ℤ) :=
  H_of_integral_pair (by positivity) xp xy (scaled_mark_rep dp mp gap)

noncomputable def logH {D : ℚ} (P : Point D) : ℝ := Real.log (H P)

theorem logH_double {D : ℚ} (dn : D ≠ 0) (P : Point D) :
    4*logH P-Real.log 6 ≤ logH (P+P) ∧ logH (P+P) ≤ 4*logH P+Real.log 3 := by
  obtain ⟨lo,hi⟩ := H_double dn P
  have p := zero_lt_one.trans_le (H_ge_one P)
  have pd := zero_lt_one.trans_le (H_ge_one (P+P))
  have a := Real.log_le_log (pow_pos p 4) lo
  have b := Real.log_le_log pd hi
  rw [Real.log_pow,Real.log_mul (by norm_num) pd.ne'] at a
  rw [Real.log_mul (by norm_num) (pow_pos p 4).ne',Real.log_pow] at b
  constructor <;> unfold logH <;> norm_num at a b ⊢ <;> linarith

def orbit {D : ℚ} (P : Point D) (n : ℕ) : Point D := ((2:ℕ)^n) • P

theorem orbit_succ {D : ℚ} (P : Point D) (n : ℕ) :
    orbit P (n+1) = orbit P n + orbit P n := by
  unfold orbit
  rw [pow_succ,mul_nsmul,two_nsmul]

noncomputable def sample {D : ℚ} (P : Point D) (n : ℕ) : ℝ :=
  (1/4:ℝ)^n*logH (orbit P n)

theorem sample_step {D : ℚ} (dn : D ≠ 0) (P : Point D) (n : ℕ) :
    dist (sample P n) (sample P (n+1)) ≤ (Real.log 6/4)*(1/4)^n := by
  let Q := orbit P n
  have defect : |4*logH Q-logH (Q+Q)| ≤ Real.log 6 := by
    have e := logH_double dn Q
    have le : Real.log 3 ≤ Real.log 6 := Real.log_le_log (by norm_num) (by norm_num)
    exact abs_le.mpr ⟨by linarith [e.2],by linarith [e.1]⟩
  rw [Real.dist_eq,sample,sample,orbit_succ,pow_succ]
  change |(1/4:ℝ)^n*logH Q-((1/4:ℝ)^n*(1/4))*logH (Q+Q)|≤_
  have eq : (1/4:ℝ)^n*logH Q-((1/4:ℝ)^n*(1/4))*logH (Q+Q) =
      ((1/4:ℝ)^n/4)*(4*logH Q-logH (Q+Q)) := by ring
  rw [eq,abs_mul,abs_of_nonneg (by positivity : 0≤(1/4:ℝ)^n/4)]
  linarith only [mul_le_mul_of_nonneg_left defect (by positivity : 0≤(1/4:ℝ)^n/4)]

theorem sample_limit {D : ℚ} (dn : D ≠ 0) (P : Point D) :
    ∃ t : ℝ, Tendsto (sample P) atTop (𝓝 t) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/4) (Real.log 6/4) (by norm_num) (sample_step dn P))

/-- The normalized height exists on the actual group and uses the ratio divisor
of degree three. Its quadratic polarization is a separate statement. -/
noncomputable def ratioCanonical {D : ℚ} (dn : D ≠ 0) (P : Point D) : ℝ :=
  (sample_limit dn P).choose

theorem ratioCanonical_limit {D : ℚ} (dn : D ≠ 0) (P : Point D) :
    Tendsto (fun n : ℕ => logH (orbit P n)/(4:ℝ)^n) atTop (𝓝 (ratioCanonical dn P)) := by
  apply ((sample_limit dn P).choose_spec).congr'
  filter_upwards with n
  unfold sample
  rw [div_pow,one_pow,one_div,div_eq_mul_inv,mul_comm]

theorem ratioCanonical_comparison {D : ℚ} (dn : D ≠ 0) (P : Point D) :
    logH P-Real.log 6/3 ≤ ratioCanonical dn P ∧
      ratioCanonical dn P ≤ logH P+Real.log 3/3 := by
  have cmp := canonical_comparison (fun n => logH (orbit P n))
    (Real.log 6) (Real.log 3) (ratioCanonical dn P)
    (fun n => by rw [orbit_succ]; exact logH_double dn (orbit P n))
    (ratioCanonical_limit dn P)
  simpa [orbit] using cmp

theorem ratioCanonical_double {D : ℚ} (dn : D ≠ 0) (P : Point D) :
    ratioCanonical dn (P+P) = 4*ratioCanonical dn P := by
  have sh := (ratioCanonical_limit dn P).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique (ratioCanonical_limit dn (P+P))
  apply (sh.const_mul 4).congr'
  filter_upwards with n
  have orbits : orbit (P+P) n = orbit P (n+1) := by
    rw [orbit_succ,orbit,orbit,nsmul_add]
  change 4*(logH (orbit P (n+1))/(4:ℝ)^(n+1)) = logH (orbit (P+P) n)/(4:ℝ)^n
  rw [orbits,pow_succ]
  field_simp

/-- The remaining height-theoretic input is an upper parallelogram defect
bounded by a constant on the fixed twist. The limit then gives equality. -/
theorem ratioCanonical_parallelogram_of_bound {D : ℚ} (dn : D ≠ 0) {C : ℝ}
    (approx : ∀ P Q : Point D,
      logH (P+Q)+logH (P-Q) ≤ 2*(logH P+logH Q)+C)
    (P Q : Point D) :
    ratioCanonical dn (P+Q)+ratioCanonical dn (P-Q) =
      2*(ratioCanonical dn P+ratioCanonical dn Q) := by
  have zero : Tendsto (fun n : ℕ => C/(4:ℝ)^n) atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => (1/4:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_pow,div_eq_mul_inv] using t.const_mul C
  have upper (P Q : Point D) :
      ratioCanonical dn (P+Q)+ratioCanonical dn (P-Q) ≤
        2*(ratioCanonical dn P+ratioCanonical dn Q) := by
    have left := (ratioCanonical_limit dn (P+Q)).add (ratioCanonical_limit dn (P-Q))
    have right := (((ratioCanonical_limit dn P).add (ratioCanonical_limit dn Q)).const_mul 2).add zero
    rw [add_zero] at right
    apply le_of_tendsto_of_tendsto' left right
    intro n
    change logH (orbit (P+Q) n)/(4:ℝ)^n+logH (orbit (P-Q) n)/(4:ℝ)^n ≤
      2*(logH (orbit P n)/(4:ℝ)^n+logH (orbit Q n)/(4:ℝ)^n)+C/(4:ℝ)^n
    simp only [orbit,nsmul_add,nsmul_sub]
    simpa only [orbit,add_div,mul_div_assoc] using
      div_le_div_of_nonneg_right (approx (orbit P n) (orbit Q n))
        (show (0:ℝ) ≤ 4^n by positivity)
  refine le_antisymm (upper P Q) ?_
  have rev := upper (P+Q) (P-Q)
  rw [show P+Q+(P-Q)=P+P by abel,show P+Q-(P-Q)=Q+Q by abel,
    ratioCanonical_double,ratioCanonical_double] at rev
  linarith

theorem ratioCanonical_lower {D : ℚ} {d m : ℕ} (dp : 0 < d) (mp : 0 < m) (df : CubeFree d)
    (scale : D=(d:ℚ)*(m:ℚ)^3) (dn : D≠0) {P : Point D} (nonzero : P≠0) :
    (Real.log d-(2*Real.log 2+Real.log 3))/3 ≤ ratioCanonical dn P := by
  have cap := cube_free_H dp mp df scale nonzero
  have lp := Real.log_le_log (by positivity : (0:ℝ)<d) cap
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (zero_lt_one.trans_le (H_ge_one P)).ne'),
    Real.log_pow] at lp
  have log6 : Real.log 6 = Real.log 2+Real.log 3 := by
    rw [show (6:ℝ)=2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have low := (ratioCanonical_comparison dn P).1
  unfold logH at low
  push_cast at lp
  linarith only [lp,low,log6]

theorem ratioCanonical_mark_upper {d m : ℕ} {x y : ℤ} (dp : 0 < d) (mp : 0 < m)
    (gap : y^3-x^3=(d:ℤ)*(m:ℤ)^3) (xp : 0<x) (xy : x<y) :
    ratioCanonical (by positivity) (scaledMark dp mp gap) ≤
      Real.log (y^3-x^3:ℤ)/2+Real.log 3/3 := by
  let mark := scaledMark dp mp gap
  have p := zero_lt_one.trans_le (H_ge_one mark)
  have z : 2*Real.log (H mark) ≤ Real.log ((y^3-x^3:ℤ):ℝ) := by
    change (↑(2:ℕ):ℝ)*Real.log (H mark) ≤ _
    rw [←Real.log_pow]
    exact Real.log_le_log (pow_pos p 2) (scaled_mark_height dp mp gap xp xy).le
  have upper := (ratioCanonical_comparison (by positivity : (d:ℚ)≠0) mark).2
  change _ ≤ Real.log (H mark)+Real.log 3/3 at upper
  change ratioCanonical _ mark ≤ _
  linarith only [upper,z]

/-- Every nonidentity point on the reduced twist satisfies the comparison
used by the narrow regulator window for an arbitrary positive integral edge. -/
theorem narrow_all_points {d m : ℕ} {x y : ℤ} (dp : 0 < d) (mp : 0 < m) (df : CubeFree d)
    (gap : y^3-x^3=(d:ℤ)*(m:ℤ)^3) (xp : 0<x) (xy : x<y)
    (window : 9*Real.log (y^3-x^3:ℤ)+6*Real.log 3+10*(2*Real.log 2+Real.log 3) ≤
      10*Real.log d)
    {P : Point d} (nonzero : P ≠ 0) :
    ratioCanonical (by positivity) (scaledMark dp mp gap) ≤ (5/3)*ratioCanonical (by positivity) P := by
  apply WholeSquareAxialSecantHeight.narrow_band window
    (ratioCanonical_lower dp (m:=1) (by decide) df (by norm_num) (by positivity) nonzero)
  exact ratioCanonical_mark_upper dp mp gap xp xy

theorem narrow_all_points_by_H {d m : ℕ} {x y : ℤ} (dp : 0 < d) (mp : 0 < m)
    (df : CubeFree d) (gap : y^3-x^3=(d:ℤ)*(m:ℤ)^3)
    (window : 9*logH (scaledMark dp mp gap)+3*Real.log 3+5*(2*Real.log 2+Real.log 3) ≤
      5*Real.log d) {P : Point d} (nonzero : P ≠ 0) :
    ratioCanonical (by positivity) (scaledMark dp mp gap) ≤ (5/3)*ratioCanonical (by positivity) P :=
  WholeSquareAxialSecantHeight.narrow_by_coordinates window
    (ratioCanonical_lower dp (m:=1) (by decide) df (by norm_num) (by positivity) nonzero)
    (ratioCanonical_comparison (by positivity) (scaledMark dp mp gap)).2

end OMA.SemiMagicCubes.WholeSquareAxialHeightBridge

open OMA.SemiMagicCubes.WholeSquareAxialHeightBridge
#print axioms affine_decode
#print axioms decoded_pair
#print axioms marked_rep
#print axioms raw_double
#print axioms primitive_coprime
#print axioms primitive_rep
#print axioms primitive_double_rep
#print axioms integral_rep
#print axioms H_double
#print axioms cube_scale_integral
#print axioms cube_free_divisor
#print axioms cube_free_H
#print axioms scaled_mark_height
#print axioms logH_double
#print axioms sample_limit
#print axioms ratioCanonical_limit
#print axioms ratioCanonical_comparison
#print axioms ratioCanonical_double
#print axioms ratioCanonical_parallelogram_of_bound
#print axioms ratioCanonical_lower
#print axioms ratioCanonical_mark_upper
#print axioms narrow_all_points
#print axioms narrow_all_points_by_H
