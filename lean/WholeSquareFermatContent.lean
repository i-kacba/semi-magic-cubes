import WholeSquareTwistMenuDescent
import WholeSquareScoreFermatDefects

/-! Exact cell content and absolute size of the nine Fermat defects. -/
namespace OMA.SemiMagicCubes.WholeSquareFermatContent

open ResearchClaims
open WholeSquareTwistMenuDescent (evenP oddP commonRow commonCol)
open Filter Topology

abbrev I := Fin 3

def arms {R : Type} [CommRing R] (g : Grid R) (i j : I) :=
  g i (j+1)*g i (j+2)*g (i+1) j*g (i+2) j

def diag {R : Type} [CommRing R] (g : Grid R) (i j : I) :=
  g (i+1) (j+1)*g (i+2) (j+2)

def anti {R : Type} [CommRing R] (g : Grid R) (i j : I) :=
  g (i+1) (j+2)*g (i+2) (j+1)

def defect {R : Type*} [CommRing R] (w d e t : R) :=
  (d+e)*t-2*w^2*d*e

def cellDefect {R : Type} [CommRing R] (g : Grid R) (i j : I) :=
  defect (g i j) (diag g i j) (anti g i j) (arms g i j)

/-- The three physical root monomials at the unique common cell. -/
theorem match_layout {R : Type} [CommRing R] (g : Grid R) (r s : I) :
    let i := commonRow r s
    let j := commonCol r s
    (evenP g (r+1)*evenP g (r+2) = anti g i j*arms g i j) ∧
    (oddP g (s+1)*oddP g (s+2) = diag g i j*arms g i j) ∧
    (evenP g r*oddP g s = (g i j)^2*diag g i j*anti g i j) := by
  fin_cases r <;> fin_cases s <;> dsimp only <;> refine ⟨?_,?_,?_⟩ <;>
    dsimp [evenP,oddP,commonRow,commonCol,diag,anti,arms] <;> ring

theorem physical_defect {R : Type} [CommRing R] (g : Grid R) (r s : I) :
    (evenP g (r+1)*evenP g (r+2))^3 +
        (oddP g (s+1)*oddP g (s+2))^3 - 2*(evenP g r*oddP g s)^3 =
      cellDefect (fun i j => g i j^3) (commonRow r s) (commonCol r s) := by
  obtain ⟨a,b,c⟩ := match_layout g r s
  rw [a,b,c]
  unfold cellDefect defect diag anti arms
  ring

theorem normalized_defect {F : Type*} [Field F] {w e o t : F}
    (wn : w ≠ 0) (en : e ≠ 0) (on : o ≠ 0) :
    ((o*t)^3+(e*t)^3-2*(w^2*e*o)^3)/(w^2*e*o)^3 =
      (t/(w^2*e))^3+(t/(w^2*o))^3-2 := by
  field_simp [wn,en,on]

theorem score_laurent {F : Type*} [Field F] {P X Y : F} (xn : X ≠ 0) (yn : Y ≠ 0) :
    (P/X+P/Y-2*X*Y)/(X*Y) = P*((X⁻¹)^2*Y⁻¹+X⁻¹*(Y⁻¹)^2)-2 := by
  field_simp [xn,yn]

def content (w e o t : ℤ) : ℕ := Int.gcd (Int.gcd (o*t) (e*t) : ℤ) (w^2*e*o)

theorem content_cube_dvd (w e o t : ℤ) :
    (content w e o t : ℤ)^3 ∣ (o*t)^3+(e*t)^3-2*(w^2*e*o)^3 := by
  have ha : (content w e o t : ℤ) ∣ o*t :=
    (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)
  have hb : (content w e o t : ℤ) ∣ e*t :=
    (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _)
  have hc : (content w e o t : ℤ) ∣ w^2*e*o := Int.gcd_dvd_right _ _
  exact dvd_sub (dvd_add (pow_dvd_pow_of_dvd ha 3) (pow_dvd_pow_of_dvd hb 3))
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hc 3) _)

theorem content_formula (w e o t : ℤ) :
    content w e o t = Int.gcd ((t.natAbs * Int.gcd o e : ℕ):ℤ) (w^2*e*o) := by
  have h : Int.gcd (o*t) (e*t) = t.natAbs*Int.gcd o e := by
    change (o*t).natAbs.gcd (e*t).natAbs = t.natAbs*(o.natAbs.gcd e.natAbs)
    rw [Int.natAbs_mul,Int.natAbs_mul,mul_comm o.natAbs,mul_comm e.natAbs,Nat.gcd_mul_left]
  simp [content,h]

private theorem valuation_gcd {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt p (Int.gcd a b : ℤ) = min (padicValInt p a) (padicValInt p b) := by
  have hg : (Int.gcd a b : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left b ha).ne'
  have depth {z : ℤ} (hz : z ≠ 0) {n : ℕ} (h : (p : ℤ)^n ∣ z) :
      n ≤ padicValInt p z :=
    ((padicValInt_dvd_iff _ _).mp h).resolve_left hz
  have d : (p : ℤ)^padicValInt p (Int.gcd a b : ℤ) ∣ (Int.gcd a b : ℤ) :=
    padicValInt_dvd _
  apply le_antisymm
  · exact le_min (depth ha (d.trans (Int.gcd_dvd_left _ _)))
      (depth hb (d.trans (Int.gcd_dvd_right _ _)))
  · exact depth hg (Int.dvd_coe_gcd
      ((pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd a))
      ((pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd b)))

/-- At each prime the primitive content is the minimum of the three
monomial orders, including the double contribution of the common cell. -/
theorem content_digit {p : ℕ} [Fact p.Prime] {w e o t : ℤ}
    (wn : w ≠ 0) (en : e ≠ 0) (on : o ≠ 0) (tn : t ≠ 0) :
    padicValInt p (content w e o t : ℤ) =
      min (padicValInt p t + min (padicValInt p e) (padicValInt p o))
        (2*padicValInt p w + padicValInt p e + padicValInt p o) := by
  have hg : (Int.gcd (o*t) (e*t) : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left _ (mul_ne_zero on tn)).ne'
  unfold content
  rw [valuation_gcd hg
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ wn) en) on)]
  rw [valuation_gcd (mul_ne_zero on tn) (mul_ne_zero en tn)]
  rw [padicValInt.mul on tn,padicValInt.mul en tn,
    padicValInt.mul (mul_ne_zero (pow_ne_zero _ wn) en) on,
    padicValInt.mul (pow_ne_zero _ wn) en,pow_two,padicValInt.mul wn wn]
  omega

def corner {R : Type*} [CommRing R] (w u v : R) := w+u+v

def offsetDefect {R : Type*} [CommRing R] (w u₁ u₂ v₁ v₂ : R) :=
  defect w (corner w u₁ v₁*corner w u₂ v₂) (corner w u₂ v₁*corner w u₁ v₂)
    ((w+u₁)*(w+u₂)*(w+v₁)*(w+v₂))

theorem arm_expansion {R : Type*} [CommRing R] (w u₁ u₂ v₁ v₂ : R) :
    let a := corner w u₁ v₁
    let b := corner w u₂ v₁
    let c := corner w u₁ v₂
    let d := corner w u₂ v₂
    offsetDefect w u₁ u₂ v₁ v₂ =
      w*(a*d)*b*u₁*v₂+w*(a*d)*c*u₂*v₁+
      w*(b*c)*a*u₂*v₂+w*(b*c)*d*u₁*v₁+
      (a*d+b*c)*u₁*u₂*v₁*v₂ := by
  dsimp [offsetDefect,corner,defect]
  ring

theorem additive_layout {g : Grid ℤ}
    (hg : ∀ i j, g i j+g 0 0=g i 0+g 0 j) (i j : I) :
    cellDefect g i j = offsetDefect (g i j)
      (g i (j+1)-g i j) (g i (j+2)-g i j)
      (g (i+1) j-g i j) (g (i+2) j-g i j) := by
  have rect (r s : I) : corner (g i j) (g i s-g i j) (g r j-g i j)=g r s := by
    dsimp [corner]
    linarith only [hg i j,hg r s,hg i s,hg r j]
  unfold cellDefect offsetDefect diag anti arms
  simp only [rect]
  ring

theorem axial_content_dvd {w u₁ u₂ v₁ v₂ U V : ℤ}
    (u1 : U ∣ u₁) (u2 : U ∣ u₂) (v1 : V ∣ v₁) (v2 : V ∣ v₂) :
    U*V ∣ offsetDefect w u₁ u₂ v₁ v₂ := by
  let a := corner w u₁ v₁
  let b := corner w u₂ v₁
  let c := corner w u₁ v₂
  let d := corner w u₂ v₂
  rw [arm_expansion]
  change U*V ∣ w*(a*d)*b*u₁*v₂+w*(a*d)*c*u₂*v₁+
      w*(b*c)*a*u₂*v₂+w*(b*c)*d*u₁*v₁+(a*d+b*c)*u₁*u₂*v₁*v₂
  obtain ⟨p,hp⟩ := u1
  obtain ⟨q,hq⟩ := u2
  obtain ⟨r,hr⟩ := v1
  obtain ⟨s,hs⟩ := v2
  refine ⟨w*(a*d)*b*p*s+w*(a*d)*c*q*r+
      w*(b*c)*a*q*s+w*(b*c)*d*p*r+(a*d+b*c)*p*u₂*r*v₂,?_⟩
  linear_combination w*(a*d)*b*(v₂*hp+U*p*hs) +
    w*(a*d)*c*(v₁*hq+U*q*hr) +
    w*(b*c)*a*(v₂*hq+U*q*hs) +
    w*(b*c)*d*(v₁*hp+U*p*hr) +
    (a*d+b*c)*u₂*v₂*(v₁*hp+U*p*hr)

private theorem abs_add_five (a b c d e : ℤ) :
    |a+b+c+d+e| ≤ |a|+|b|+|c|+|d|+|e| := by
  linarith only [abs_add_le a b, abs_add_le (a+b) c, abs_add_le (a+b+c) d,
    abs_add_le (a+b+c+d) e]

set_option maxHeartbeats 600000 in
theorem arm_budget {w u₁ u₂ v₁ v₂ B U V : ℤ}
    (b0 : 0 ≤ B) (u0 : 0 ≤ U) (v0 : 0 ≤ V)
    (ub : U ≤ B) (vb : V ≤ B) (wb : |w| ≤ B)
    (u1 : |u₁| ≤ U) (u2 : |u₂| ≤ U) (v1 : |v₁| ≤ V) (v2 : |v₂| ≤ V)
    (ba : |corner w u₁ v₁| ≤ B) (bb : |corner w u₂ v₁| ≤ B)
    (bc : |corner w u₁ v₂| ≤ B) (bd : |corner w u₂ v₂| ≤ B) :
    |offsetDefect w u₁ u₂ v₁ v₂| ≤ 6*B^4*U*V := by
  let a := corner w u₁ v₁
  let b := corner w u₂ v₁
  let c := corner w u₁ v₂
  let d := corner w u₂ v₂
  have ed : |a*d| ≤ B^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul ba bd (abs_nonneg _) b0
  have od : |b*c| ≤ B^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul bb bc (abs_nonneg _) b0
  have part (e q u v : ℤ) (he : |e| ≤ B^2) (hq : |q| ≤ B)
      (hu : |u| ≤ U) (hv : |v| ≤ V) :
      |w*e*q*u*v| ≤ B^4*U*V := by
    simp only [abs_mul]
    calc
      _ ≤ B*B^2*B*U*V := by gcongr
      _ = _ := by ring
  have total : |a*d+b*c| ≤ 2*B^2 := (abs_add_le _ _).trans (by linarith)
  have uv : U*V ≤ B^2 := by rw [pow_two]; exact mul_le_mul ub vb v0 b0
  have last : |(a*d+b*c)*u₁*u₂*v₁*v₂| ≤ 2*B^4*U*V := by
    rw [abs_mul,abs_mul,abs_mul,abs_mul]
    calc
      _ ≤ (2*B^2)*U*U*V*V := by gcongr
      _ = ((2*B^2)*U*V)*(U*V) := by ring
      _ ≤ ((2*B^2)*U*V)*(B^2) := mul_le_mul_of_nonneg_left uv (by positivity)
      _ = _ := by ring
  rw [arm_expansion]
  change |w*(a*d)*b*u₁*v₂+w*(a*d)*c*u₂*v₁+
      w*(b*c)*a*u₂*v₂+w*(b*c)*d*u₁*v₁+(a*d+b*c)*u₁*u₂*v₁*v₂| ≤ _
  calc
    _ ≤ |w*(a*d)*b*u₁*v₂| + |w*(a*d)*c*u₂*v₁| +
        |w*(b*c)*a*u₂*v₂| + |w*(b*c)*d*u₁*v₁| +
        |(a*d+b*c)*u₁*u₂*v₁*v₂| := abs_add_five _ _ _ _ _
    _ ≤ B^4*U*V+B^4*U*V+B^4*U*V+B^4*U*V+2*B^4*U*V :=
      add_le_add (add_le_add (add_le_add (add_le_add
        (part _ _ _ _ ed bb u1 v2) (part _ _ _ _ ed bc u2 v1))
        (part _ _ _ _ od ba u2 v2)) (part _ _ _ _ od bd u1 v1)) last
    _ = _ := by ring

/-- Even with the complementary rectangle fixed, its two diagonal products
do not determine the defect or the four-arm to pivot-square quotient. -/
theorem same_corners (w : ℚ) :
    corner w (1:ℚ) (4-w)=5 ∧ corner w 3 (4-w)=7 ∧
    corner w 1 (9-w)=10 ∧ corner w 3 (9-w)=12 ∧
    offsetDefect w 1 3 (4-w) (9-w) = -3720*w^2+18720*w+14040 := by
  simp only [offsetDefect,corner,defect]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem rectangle_coordinates {R : Type*} [CommRing R] (a b c w u : R) :
    offsetDefect w u (u+b-a) (a-w-u) (c-w-u) =
      (a*(b+c-a)+b*c)*(w+u)*(w+u+b-a)*(a-u)*(c-u) -
        2*w^2*a*b*c*(b+c-a) := by
  unfold offsetDefect corner defect
  ring

private def movingPivot (w : ℤ) : Grid ℤ :=
  ![![w,w+10,w+30],![40,50,70],![90,100,120]]

set_option maxRecDepth 8192 in
/-- Even the product of all nine defects varies with one fixed rectangle. -/
theorem fixed_rectangle_product_changes :
    (∏ i : I, ∏ j : I, cellDefect (movingPivot 1) i j) ≠
      ∏ i : I, ∏ j : I, cellDefect (movingPivot 2) i j := by
  simp only [Fin.prod_univ_three]
  decide +kernel

/-- The three kinds of cells are represented by pivot, arm, and complementary
corner. Vanishing of a single cell does not force the defect to vanish. -/
theorem zero_cell_controls :
    offsetDefect (0:ℤ) 1 1 1 1 = 8 ∧
    offsetDefect (1:ℤ) (-1) 1 1 1 = -18 ∧
    offsetDefect (2:ℤ) (-1) 1 (-1) 1 = 36 := by decide

private def slope (i j : I) : ℤ := (![(0:ℤ),5,13] : I → ℤ) i + (![1,2,4] : I → ℤ) j

def controlValue {R : Type} [Ring R] (t : R) (i j : I) := 1+t*(slope i j:R)

theorem control_additive {R : Type} [CommRing R] (t : R) (i j : I) :
    controlValue t i j+controlValue t 0 0=controlValue t i 0+controlValue t 0 j := by
  simp only [controlValue,slope,Int.cast_add]
  ring

private theorem slope_dvd :
    ∀ i j k l : I, (i,j) ≠ (k,l) → slope i j-slope k l ∣ ((Nat.factorial 16:ℕ):ℤ) := by decide

theorem control_coprime {t : ℤ} (ht : ((Nat.factorial 16:ℕ):ℤ) ∣ t)
    {i j k l : I} (ne : (i,j) ≠ (k,l)) :
    IsCoprime (controlValue t i j) (controlValue t k l) := by
  let A := controlValue t i j
  let B := controlValue t k l
  let d : ℤ := Int.gcd A B
  have da : d ∣ A := Int.gcd_dvd_left A B
  have db : d ∣ B := Int.gcd_dvd_right A B
  have df : d ∣ slope i j-slope k l := by
    have e : slope i j*B-slope k l*A = slope i j-slope k l := by
      dsimp [A,B,controlValue]
      ring
    rw [←e]
    exact dvd_sub (dvd_mul_of_dvd_right db _) (dvd_mul_of_dvd_right da _)
  have dt := df.trans ((slope_dvd _ _ _ _ ne).trans ht)
  have one : d ∣ (1:ℤ) := by
    have e : A-t*slope i j=1 := by simp [A,controlValue]
    rw [←e]
    exact dvd_sub da (dvd_mul_of_dvd_left dt _)
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp one)

theorem unit_content_of_cells {g : Grid ℤ}
    (hc : ∀ i j k l : I, (i,j) ≠ (k,l) → IsCoprime (g i j) (g k l)) (i j : I) :
    content (g i j) (diag g i j) (anti g i j) (arms g i j) = 1 := by
  rw [content_formula]
  have eo : IsCoprime (anti g i j) (diag g i j) := by
    unfold diag anti
    repeat' first | apply IsCoprime.mul_left | apply IsCoprime.mul_right
    all_goals
      apply hc
      fin_cases i <;> fin_cases j <;> decide
  rw [Int.isCoprime_iff_gcd_eq_one.mp eo,mul_one]
  have cp : IsCoprime (arms g i j) ((g i j)^2*diag g i j*anti g i j) := by
    unfold arms diag anti
    rw [pow_two]
    repeat' first | apply IsCoprime.mul_left | apply IsCoprime.mul_right
    all_goals
      apply hc
      fin_cases i <;> fin_cases j <;> decide
  simpa only [Int.gcd,Int.natAbs_natCast] using Int.isCoprime_iff_gcd_eq_one.mp cp

theorem control_content {t : ℤ} (ht : ((Nat.factorial 16:ℕ):ℤ)∣t) (i j : I) :
    content (controlValue t i j) (diag (controlValue t) i j)
      (anti (controlValue t) i j) (arms (controlValue t) i j) = 1 :=
  unit_content_of_cells (fun _ _ _ _ ne => control_coprime ht ne) i j

theorem control_leading_nonzero : ∀ i j : I, cellDefect slope i j ≠ 0 := by decide

private theorem defect_scale {R : Type} [CommRing R] (t : R) (g : Grid R) (i j : I) :
    cellDefect (fun r s => t*g r s) i j = t^6*cellDefect g i j := by
  unfold cellDefect defect diag anti arms
  ring

/-- All nine leading coefficients survive on one additive value family. -/
theorem control_limit (i j : I) :
    Tendsto (fun t : ℝ => cellDefect (controlValue t) i j / t^6) atTop
      (𝓝 ((cellDefect slope i j:ℤ):ℝ)) := by
  let near (t : ℝ) (r s : I) : ℝ := (slope r s:ℝ)+t
  have cont : Continuous (fun t : ℝ => cellDefect (near t) i j) := by
    dsimp [cellDefect,defect,diag,anti,arms,near]
    fun_prop
  have h := (cont.tendsto 0).comp (tendsto_inv_atTop_zero :
    Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  have hv : cellDefect (near 0) i j = ((cellDefect slope i j:ℤ):ℝ) := by
    simp [near,cellDefect,defect,diag,anti,arms]
  rw [hv] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have e : controlValue x = fun r s => x*near x⁻¹ r s := by
    funext r s
    dsimp [controlValue,near]
    field_simp [hx.ne']
    ring
  change cellDefect (near x⁻¹) i j = cellDefect (controlValue x) i j / x^6
  rw [e,defect_scale,mul_comm]
  exact (mul_div_cancel_right₀ _ (pow_ne_zero 6 hx.ne')).symm

/-- Clearing a known factor of the carrier leaves the exact residual division. -/
theorem residual_divides {A B F : ℕ} (h : A ∣ B*F) (bn : B ≠ 0) :
    A / A.gcd B ∣ F := by
  have hd : 0 < A.gcd B := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero bn)
  have cop : (A / A.gcd B).Coprime (B / A.gcd B) := Nat.coprime_div_gcd_div_gcd hd
  have left : A.gcd B * (A / A.gcd B) = A := by
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have right : A.gcd B * (B / A.gcd B) = B := by
    rw [mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  have h' : A.gcd B * (A / A.gcd B) ∣ A.gcd B * ((B / A.gcd B)*F) := by
    rwa [← mul_assoc, left, right]
  exact cop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hd).mp h')

theorem primitive_triple_budget {a b c L : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (aL : a ≤ L) (bL : b ≤ L) (cL : c ≤ L) :
    |a^3+b^3-2*c^3| ≤ 2*L^3 := by
  have mono := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).monotone
  exact abs_le.mpr ⟨by linarith only [pow_nonneg ha 3,pow_nonneg hb 3,mono cL],
    by linarith only [mono aL,mono bL,pow_nonneg hc 3]⟩

/-- On two nonsingular sides the support of both twist classes is the union
of the support of the adjusted common part and the two quotient supports. -/
theorem digit_support (a b c : ℕ) :
    (c+a)%3 ≠ 0 ∨ (c+b)%3 ≠ 0 ↔
      (c+min a b)%3 ≠ 0 ∨ (a-min a b)%3 ≠ 0 ∨ (b-min a b)%3 ≠ 0 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

/-- If the three edge orders satisfy the valuation triangle inequalities,
two incident orders are at least two thirds of the order of the edge product. -/
theorem two_large_incident (a b c : ℕ)
    (ha : min b c ≤ a) (hb : min c a ≤ b) (hc : min a b ≤ c) :
    let s := 2*(a+b+c)
    (s ≤ 3*(b+c) ∧ s ≤ 3*(c+a)) ∨
      (s ≤ 3*(b+c) ∧ s ≤ 3*(a+b)) ∨
      (s ≤ 3*(c+a) ∧ s ≤ 3*(a+b)) := by
  dsimp only
  omega

/-- Positivity, disjoint parities and Fermat at exponent three rule out every
nonempty proper vanishing subsum of the signed six-score trace. -/
theorem trace_subsum {a b : I → ℤ} (ap : ∀ i, 0 < a i) (bp : ∀ i, 0 < b i)
    (cross : ∀ i j, a i ≠ b j) (trace : (∑ i, a i^3) = ∑ j, b j^3)
    {s t : Finset I} (h : (∑ i ∈ s, a i^3) = ∑ j ∈ t, b j^3) :
    (s=∅ ∧ t=∅) ∨ (s=Finset.univ ∧ t=Finset.univ) := by
  have pos (f : I → ℤ) (fp : ∀ i, 0 < f i) (u : Finset I) :
      0 < (∑ i ∈ u, f i^3) ↔ u.Nonempty := by
    constructor
    · intro p
      by_contra hn
      simp [Finset.not_nonempty_iff_eq_empty.mp hn] at p
    · exact Finset.sum_pos (fun i _ => pow_pos (fp i) 3)
  have nonempty {u v : Finset I} (e : (∑ i ∈ u, a i^3) = ∑ j ∈ v, b j^3) :
      u.Nonempty ↔ v.Nonempty := by
    rw [← pos a ap u, ← pos b bp v, e]
  have small {u v : Finset I} (e : (∑ i ∈ u, a i^3) = ∑ j ∈ v, b j^3)
      (uc : u.card=1) (vc : v.card≤2) : False := by
    have vn := (nonempty e).mp (Finset.card_pos.mp (by omega : 0 < u.card))
    have vp := Finset.card_pos.mpr vn
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp uc
    rcases (show v.card=1 ∨ v.card=2 by omega) with one | two
    · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp one
      exact cross i j ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective
        (by simpa using e))
    · obtain ⟨j,k,jk,rfl⟩ := Finset.card_eq_two.mp two
      have eq : (b j)^3+(b k)^3=(a i)^3 := by simpa [jk] using e.symm
      exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) (b j:ℚ) (b k:ℚ) (a i:ℚ)
        (by exact_mod_cast (bp j).ne') (by exact_mod_cast (bp k).ne')
        (by exact_mod_cast (ap i).ne') (by exact_mod_cast eq)
  have c : (∑ i ∈ sᶜ, a i^3) = ∑ j ∈ tᶜ, b j^3 := by
    linarith only [Finset.sum_add_sum_compl s (fun i => a i^3),
      Finset.sum_add_sum_compl t (fun j => b j^3),trace,h]
  by_cases sn : s.Nonempty
  · by_cases sc : sᶜ.Nonempty
    · have tn := (nonempty h).mp sn
      have tc := (nonempty c).mp sc
      have cards (u : Finset I) : u.card+(uᶜ).card=3 := by
        simp
      have sp := Finset.card_pos.mpr sn
      have scp := Finset.card_pos.mpr sc
      have tp := Finset.card_pos.mpr tn
      have tcp := Finset.card_pos.mpr tc
      have sCard := cards s
      have tCard := cards t
      by_cases so : s.card=1
      · exact (small h so (by omega)).elim
      · exact (small c (by omega) (by omega)).elim
    · right
      exact ⟨(Finset.compl_eq_empty_iff s).mp (Finset.not_nonempty_iff_eq_empty.mp sc),
        (Finset.compl_eq_empty_iff t).mp
          (Finset.not_nonempty_iff_eq_empty.mp (mt (nonempty c).mpr sc))⟩
  · exact Or.inl ⟨Finset.not_nonempty_iff_eq_empty.mp sn,
      Finset.not_nonempty_iff_eq_empty.mp (mt (nonempty h).mpr sn)⟩

open WholeSquareScoreFermatDefects (evenScores oddScores physical_data physical_order traceC)

theorem physical_trace_subsum {g : Grid ℤ} (hg : g ∈ WholeSquarePrimitiveFiniteness.candidates)
    {s t : Finset I}
    (h : (∑ i ∈ s, evenScores g i^3) = ∑ j ∈ t, oddScores g j^3) :
    (s=∅ ∧ t=∅) ∨ (s=Finset.univ ∧ t=Finset.univ) := by
  refine trace_subsum (fun i => (physical_order hg i 0).1)
    (fun j => (physical_order hg 0 j).2.1) (fun i j => (physical_order hg i j).2.2) ?_ h
  simpa only [Fin.sum_univ_three,traceC] using (physical_data hg).2.1

#print axioms match_layout
#print axioms physical_defect
#print axioms normalized_defect
#print axioms score_laurent
#print axioms content_cube_dvd
#print axioms content_formula
#print axioms content_digit
#print axioms additive_layout
#print axioms axial_content_dvd
#print axioms arm_budget
#print axioms same_corners
#print axioms rectangle_coordinates
#print axioms fixed_rectangle_product_changes
#print axioms zero_cell_controls
#print axioms control_additive
#print axioms control_content
#print axioms control_leading_nonzero
#print axioms control_limit
#print axioms residual_divides
#print axioms primitive_triple_budget
#print axioms digit_support
#print axioms two_large_incident
#print axioms trace_subsum
#print axioms physical_trace_subsum
end OMA.SemiMagicCubes.WholeSquareFermatContent
