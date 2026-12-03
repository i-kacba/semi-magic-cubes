import WholeSquareRectangleDefectShape
import WholeSquareCanonicalFibres

/-! Eliminating the common translation and recovering the scale of defect ratios. -/
namespace OMA.SemiMagicCubes.WholeSquareDefectRatioElimination

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (lo hi ratio ratio_range ratio_mul)
open scoped Matrix

/-- Coefficients in decreasing order, with the translation homogenized. -/
def quadratic {R : Type*} [CommRing R] (a b c n d : R) := a*n^2+b*n*d+c*d^2

/-- All three coefficient minors are constrained by the same translation.
In particular the resultant vanishes. -/
theorem resultant_equations {R : Type*} [CommRing R] {a b c e f h t : R}
    (p : quadratic a b c t 1=0) (q : quadratic e f h t 1=0) :
    (a*f-b*e)*t=c*e-a*h ∧
    (a*f-b*e)*t^2=b*h-c*f ∧
    (a*h-c*e)^2=(a*f-b*e)*(b*h-c*f) := by
  unfold quadratic at p q
  have x : (a*f-b*e)*t=c*e-a*h := by linear_combination a*q-e*p
  have y : (a*f-b*e)*t^2=b*h-c*f := by linear_combination f*p-b*q
  refine ⟨x,y,?_⟩
  rw [←y]
  linear_combination (a*h-c*e-(a*f-b*e)*t)*x

/-- Primitive homogeneous translation gives two powers of its denominator
in the leading coefficient minor. -/
theorem denominator_square {a b c e f h n d : ℤ}
    (cop : IsCoprime n d)
    (p : quadratic a b c n d=0) (q : quadratic e f h n d=0) :
    d^2∣a*f-b*e := by
  unfold quadratic at p q
  have id : (a*f-b*e)*n^2=(b*h-c*f)*d^2 := by linear_combination f*p-b*q
  have cop' : IsCoprime (d^2) (n^2) := (cop.symm.pow)
  exact cop'.dvd_of_dvd_mul_right (by rw [id]; exact dvd_mul_left _ _)

/-- The three minors have one common integer multiplier. For a nonzero
leading minor the middle and constant minors divide out the same multiplier. -/
theorem minor_factorization {a b c e f h n d : ℤ} (dn : d≠0)
    (cop : IsCoprime n d)
    (p : quadratic a b c n d=0) (q : quadratic e f h n d=0) :
    ∃ k : ℤ, a*f-b*e=d^2*k ∧ a*h-c*e=-(n*d*k) ∧ b*h-c*f=n^2*k := by
  obtain ⟨k,dk⟩ := denominator_square cop p q
  unfold quadratic at p q
  have E : (a*f-b*e)*n*d+(a*h-c*e)*d^2=0 := by
    linear_combination a*q-e*p
  have F : (a*f-b*e)*n^2=(b*h-c*f)*d^2 := by
    linear_combination f*p-b*q
  rw [dk] at E F
  refine ⟨k,dk,?_,?_⟩ <;> apply mul_right_cancel₀ (pow_ne_zero 2 dn)
  · linear_combination E
  · linear_combination -F

/-- Coefficient rows of three quadratic relations with one common root
have rank at most two. -/
theorem three_rows_rank {a b c d e f g h i t : ℚ}
    (r₁ : quadratic a b c t 1=0) (r₂ : quadratic d e f t 1=0)
    (r₃ : quadratic g h i t 1=0) :
    (!![a,b,c;d,e,f;g,h,i] : Matrix (Fin 3) (Fin 3) ℚ).det=0 := by
  unfold quadratic at r₁ r₂ r₃
  have p : c=-(a*t^2+b*t) := by linarith only [r₁]
  have q : f=-(d*t^2+e*t) := by linarith only [r₂]
  have r : i=-(g*t^2+h*t) := by linarith only [r₃]
  rw [Matrix.det_fin_three]
  simp [p,q,r]
  ring

def defect (g : Grid ℤ) (i j : Fin 3) : ℚ := 1-(ratio g i j)^3

private theorem positive_defect {g : Grid ℤ} (hg : g∈candidates) (i j : Fin 3) :
    0<defect g i j ∧ defect g i j<1 := by
  obtain ⟨p,h⟩ := ratio_range hg i j
  have hp := pow_pos p 3
  have hlt : ratio g i j^3<1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ h p.le (by decide : 3≠0)
  unfold defect
  constructor <;> linarith only [hp,hlt]

private theorem column_mul {g : Grid ℤ} (hg : g∈candidates) (j : Fin 3) :
    ratio g 2 j*ratio g 0 j=ratio g 1 j := by
  let a := lo j
  let b := hi j
  have pos (i j : Fin 3) : (g i j:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i j).ne'
  change ((g 0 a:ℚ)*g 1 b/((g 0 b:ℚ)*g 1 a))*
    ((g 1 a:ℚ)*g 2 b/((g 1 b:ℚ)*g 2 a))=
    (g 0 a:ℚ)*g 2 b/((g 0 b:ℚ)*g 2 a)
  field_simp [pos 0 b,pos 1 a,pos 1 b,pos 2 a]

private theorem anchored_factor {g : Grid ℤ} (hg : g∈candidates) (i j : Fin 3) :
    1-(((g 0 0:ℚ)*g i j)/((g 0 j:ℚ)*g i 0))^3 =
      (1-((g 0 0:ℚ)/(g i 0))^3)*(1-((g 0 0:ℚ)/(g 0 j))^3) := by
  have ni : (g i 0:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 i 0).ne'
  have nj : (g 0 j:ℚ)≠0 := by exact_mod_cast (hg.1.2.1 0 j).ne'
  have add : (g i j:ℚ)^3+(g 0 0:ℚ)^3=(g i 0:ℚ)^3+(g 0 j:ℚ)^3 := by
    exact_mod_cast hg.1.2.2.2.2 i j
  field_simp [ni,nj]
  linear_combination -(g 0 0:ℚ)^3*add

theorem anchor_rank_one {g : Grid ℤ} (hg : g∈candidates) :
    defect g 2 2*defect g 1 1=defect g 2 1*defect g 1 2 := by
  have h₁ : defect g 2 2=_ := anchored_factor hg 1 1
  have h₂ : defect g 2 1=_ := anchored_factor hg 1 2
  have h₃ : defect g 1 2=_ := anchored_factor hg 2 1
  have h₄ : defect g 1 1=_ := anchored_factor hg 2 2
  rw [h₁,h₂,h₃,h₄]
  ring

theorem adjacent_relation {g : Grid ℤ} (hg : g∈candidates) :
    defect g 2 2*defect g 0 0*(1-defect g 2 0)*(1-defect g 0 2)=
      defect g 2 0*defect g 0 2 := by
  let x := ratio g 2 2^3
  let y := ratio g 2 0^3
  let z := ratio g 0 2^3
  let w := ratio g 0 0^3
  have h₁ : ratio g 2 1^3=x*y := by
    rw [←ratio_mul hg 2,mul_pow]
  have h₂ : ratio g 1 2^3=x*z := by
    rw [←column_mul hg 2,mul_pow]
  have h₃ : ratio g 1 1^3=x*y*z*w := by
    rw [←column_mul hg 1,mul_pow,h₁,←ratio_mul hg 0,mul_pow]
    dsimp [z,w]
    ring
  have h := anchor_rank_one hg
  unfold defect at h
  rw [h₁,h₂,h₃] at h
  change (1-x)*(1-x*y*z*w)=(1-x*y)*(1-x*z) at h
  change (1-x)*(1-w)*(1-(1-y))*(1-(1-z))=(1-y)*(1-z)
  have nx := pow_ne_zero 3 (ratio_range hg 2 2).1.ne'
  apply mul_left_cancel₀ nx
  linear_combination h

/-- Three ratios of the four adjacent defects determine their common scale
uniquely on the positive ordered chamber. -/
theorem scale_unique {u v w a b : ℚ} (up : 0<u) (vp : 0<v) (wp : 0<w)
    (au : 0<1-u*a) (av : 0<1-v*a) (bu : 0<1-u*b) (bv : 0<1-v*b)
    (qa : w*(1-u*a)*(1-v*a)=u*v) (qb : w*(1-u*b)*(1-v*b)=u*v) :
    a=b := by
  have mono {x y : ℚ} (h : x<y) (ux : 0<1-u*x) (uy : 0<1-u*y) (vy : 0<1-v*y) :
      w*(1-u*y)*(1-v*y)<w*(1-u*x)*(1-v*x) := by
    have H := mul_lt_mul_of_pos_left h up
    have K := mul_le_mul_of_nonneg_left h.le vp.le
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_left H 1) wp) vy).trans_le
      (mul_le_mul_of_nonneg_left (sub_le_sub_left K 1) (mul_pos wp ux).le)
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim ((mono h au bu bv).ne (qb.trans qa.symm))
  · exact h
  · exact False.elim ((mono h bu au av).ne (qa.trans qb.symm))

theorem adjacent_scale {g : Grid ℤ} (hg : g∈candidates) :
    let a := defect g 2 2
    let u := defect g 2 0/a
    let v := defect g 0 2/a
    let w := defect g 0 0/a
    w*(1-u*a)*(1-v*a)=u*v := by
  dsimp only
  let a := defect g 2 2
  let b := defect g 2 0
  let c := defect g 0 2
  let d := defect g 0 0
  have ap : 0<a := (positive_defect hg 2 2).1
  change (d/a)*(1-(b/a)*a)*(1-(c/a)*a)=(b/a)*(c/a)
  field_simp [ap.ne']
  nlinarith only [adjacent_relation hg]

/-- Three relative defects in one complete band already determine an
absolute scale by telescoping the rectangle products. -/
theorem band_scale {g : Grid ℤ} (hg : g∈candidates) (i : Fin 3) :
    defect g i 2 =
      (1+defect g i 0/defect g i 2-defect g i 1/defect g i 2)/
        (defect g i 0/defect g i 2) := by
  have b := congrArg (fun x : ℚ => x^3) (ratio_mul hg i)
  rw [mul_pow] at b
  have ap := (positive_defect hg i 2).1
  have bp := (positive_defect hg i 0).1
  unfold defect at ap bp ⊢
  field_simp [ap.ne',bp.ne']
  linear_combination b


open WholeSquareRectangleDefectShape (Box Shape gapGcd)

/-- Expanding any supplied proportion using its integral gap coordinates. -/
theorem shape_quadratic {g : Grid ℤ} {e f : Box} (K : Shape g e f)
    {a b : ℤ} (ha : 0<a) (hb : 0<b)
    (h : (b:ℚ)*defect g e.1 e.2=(a:ℚ)*defect g f.1 f.2) :
    quadratic (b*K.r-a*K.s) (a*K.s*(K.u+K.v)-b*K.r*(K.w+K.x))
      (b*K.r*K.w*K.x-a*K.s*K.u*K.v) (g 2 2^3) (gapGcd g)=0 := by
  rw [←K.G_eq]
  unfold quadratic
  linear_combination K.cross a b ha hb h

/-- Two arbitrary proportions on the same grid use the same gap gcd. -/
theorem shape_denominator_square {g : Grid ℤ} {e f i j : Box}
    (K : Shape g e f) (L : Shape g i j) {a b c d : ℤ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : (b:ℚ)*defect g e.1 e.2=(a:ℚ)*defect g f.1 f.2)
    (k : (d:ℚ)*defect g i.1 i.2=(c:ℚ)*defect g j.1 j.2) :
    gapGcd g^2 ∣
      (b*K.r-a*K.s)*(c*L.s*(L.u+L.v)-d*L.r*(L.w+L.x)) -
      (a*K.s*(K.u+K.v)-b*K.r*(K.w+K.x))*(d*L.r-c*L.s) :=
  denominator_square (K.G_eq ▸ K.coprime)
    (shape_quadratic K ha hb h) (shape_quadratic L hc hd k)

/-- One row (or column) of the cube defects inherits the telescoping of the ratios. -/
private theorem band_defect {x y z : ℚ} (h : x*y=z) :
    1-z^3=(1-x^3)+(1-y^3)-(1-x^3)*(1-y^3) := by
  rw [←h,mul_pow]
  ring

/-- All nine relative defects in terms of two relative anchored defects and
one absolute anchor. The index order is 12, 02, 01 in each axis. -/
def chart (U V S : ℚ) : Fin 3 → Fin 3 → ℚ :=
  !![(U-1)*(V-1)/((1-S*U)*(1-S*V)), V*(U-1)/(1-S*V), (U-1)/(1-S);
     U*(V-1)/(1-S*U), U*V, U;
     (V-1)/(1-S), V, 1]

theorem grid_chart {g : Grid ℤ} (hg : g∈candidates) :
    let S := defect g 2 2
    let U := defect g 1 2/S
    let V := defect g 2 1/S
    ∀ i j, defect g i j/S=chart U V S i j := by
  dsimp only
  let d := defect g
  let S := d 2 2
  let U := d 1 2/S
  let V := d 2 1/S
  change ∀ i j, d i j/S=chart U V S i j
  have n (i j) : 1-d i j≠0 := (sub_pos.mpr (positive_defect hg i j).2).ne'
  have sn : S≠0 := (positive_defect hg 2 2).1.ne'
  have hU : S*U=d 1 2 := by dsimp [U]; field_simp [sn]
  have hV : S*V=d 2 1 := by dsimp [V]; field_simp [sn]
  have hUV : d 1 1=S*(U*V) := by
    dsimp [U,V]
    field_simp [sn]
    linarith only [anchor_rank_one hg]
  have row (i) : d i 1=d i 2+(1-d i 2)*d i 0 := by
    have := band_defect (ratio_mul hg i)
    unfold d defect
    linear_combination this
  have col (j) : d 1 j=d 2 j+(1-d 2 j)*d 0 j := by
    have := band_defect (column_mul hg j)
    unfold d defect
    linear_combination this
  have br : d 2 0=S*(V-1)/(1-S) := by
    have h := row 2
    change d 2 1=S+(1-S)*d 2 0 at h
    apply (eq_div_iff (n 2 2)).mpr
    linear_combination -hV - h
  have tr : d 0 2=S*(U-1)/(1-S) := by
    have h := col 2
    change d 1 2=S+(1-S)*d 0 2 at h
    apply (eq_div_iff (n 2 2)).mpr
    linear_combination -hU - h
  have ml : d 1 0=S*(U*(V-1))/(1-S*U) := by
    rw [hU]
    apply (eq_div_iff (n 1 2)).mpr
    linear_combination hUV + hU - row 1
  have tm : d 0 1=S*(V*(U-1))/(1-S*V) := by
    rw [hV]
    apply (eq_div_iff (n 2 1)).mpr
    linear_combination hUV + hV - col 1
  have tl : d 0 0=S*((U-1)*(V-1))/((1-S*U)*(1-S*V)) := by
    have h := row 0
    rw [tm,tr] at h
    have nv : 1-S*V≠0 := hV ▸ n 2 1
    have ns : 1-S≠0 := n 2 2
    field_simp [nv,ns] at h
    apply (eq_div_iff (mul_ne_zero (show 1-S*U≠0 by rw [hU]; exact n 1 2) nv)).mpr
    linear_combination -h
  have normalize {x y : ℚ} (h : x=S*y) : x/S=y := by
    rw [h,mul_div_cancel_left₀ _ sn]
  intro i j
  fin_cases i <;> fin_cases j
  · exact normalize (tl.trans (mul_div_assoc _ _ _))
  · exact normalize (tm.trans (mul_div_assoc _ _ _))
  · exact normalize (tr.trans (mul_div_assoc _ _ _))
  · exact normalize (ml.trans (mul_div_assoc _ _ _))
  · exact normalize hUV
  · rfl
  · exact normalize (br.trans (mul_div_assoc _ _ _))
  · rfl
  · exact div_self sn

/-- The two anchored comparisons and one adjacent comparison recover the
absolute anchor by a linear equation. -/
theorem corner_scale {g : Grid ℤ} (hg : g∈candidates) :
    let S := defect g 2 2
    let U := defect g 1 2/S
    let W := defect g 0 2/S
    S=1-(U-1)/W := by
  dsimp only
  let S := defect g 2 2
  let U := defect g 1 2/S
  let W := defect g 0 2/S
  change S=1-(U-1)/W
  have H : W=(U-1)/(1-S) := grid_chart hg 0 2
  have hs : 1-S≠0 := (sub_pos.mpr (positive_defect hg 2 2).2).ne'
  have hw : W≠0 := (div_pos (positive_defect hg 0 2).1 (positive_defect hg 2 2).1).ne'
  have h : (U-1)/W=1-S := (div_eq_iff hw).2 (by rw [mul_comm]; exact ((eq_div_iff hs).mp H).symm)
  rw [h]
  ring

/-- Logarithmic gradients of the nine relative defects at (2,3,1/10),
multiplied by 504 to give integer vectors. The seven columns of the
exponent array are U,V,U-1,V-1,1-S,1-US,1-VS. -/
def logGradientNumerator (e : Fin 9) (i : Fin 3) : ℤ :=
  let exp : Fin 9 → Fin 7 → ℤ :=
    ![![0,0,1,1,0,-1,-1], ![0,1,1,0,0,0,-1], ![0,0,1,0,-1,0,0],
      ![1,0,0,1,0,-1,0], ![1,1,0,0,0,0,0], ![1,0,0,0,0,0,0],
      ![0,0,0,1,-1,0,0], ![0,1,0,0,0,0,0], ![0,0,0,0,0,0,0]]
  let grad : Fin 7 → Fin 3 → ℤ :=
    ![![252,0,0],![0,168,0],![504,0,0],![0,252,0],![0,0,-560],
      ![-63,0,-1260],![0,-72,-2160]]
  ∑ k, exp e k * grad k i

private def gradTable : Fin 9 → Fin 3 → ℤ :=
  ![![567,324,3420],![504,240,2160],![504,0,560],
    ![315,252,1260],![252,168,0],![252,0,0],
    ![0,252,560],![0,168,0],![0,0,0]]

private theorem grad_table : ∀ e i, logGradientNumerator e i=gradTable e i := by
  decide +kernel

abbrev Comparison := Fin 9 × Fin 9

private def exceptionalPairs : List (Comparison × Comparison) :=
  [((0,1),(3,4)),((0,3),(1,4)),((1,2),(6,7)),((2,5),(3,6)),
    ((4,5),(7,8)),((4,7),(5,8))]

def exceptional (p q : Comparison) : Prop :=
  (p,q)∈exceptionalPairs ∨ (q,p)∈exceptionalPairs
deriving Decidable

def rankTwo (v w : Fin 3 → ℤ) : Prop :=
  v 0*w 1≠v 1*w 0 ∨ v 0*w 2≠v 2*w 0 ∨ v 1*w 2≠v 2*w 1
deriving Decidable

private theorem certificate :
    ∀ a b c d : Fin 9, a<b → c<d → (a,b)≠(c,d) →
      (rankTwo (fun i => gradTable a i-gradTable b i) (fun i => gradTable c i-gradTable d i)
        ↔ ¬exceptional (a,b) (c,d)) := by
  decide +kernel

theorem gradient_classification (a b c d : Fin 9) (ab : a<b) (cd : c<d)
    (ne : (a,b)≠(c,d)) :
    rankTwo (fun i => logGradientNumerator a i-logGradientNumerator b i)
      (fun i => logGradientNumerator c i-logGradientNumerator d i)
      ↔ ¬exceptional (a,b) (c,d) := by
  simp only [grad_table]
  exact certificate a b c d ab cd ne


private def read (U V S : ℚ) (e : Fin 9) : ℚ :=
  chart U V S ⟨(e.val/3)%3, Nat.mod_lt _ (by decide)⟩ ⟨e.val%3, Nat.mod_lt _ (by decide)⟩

private def compare (U V S : ℚ) (a b : Fin 9) : ℚ := read U V S a / read U V S b

/-- The six exceptional pairs have four equalities and two fractional
linear relations throughout the chart. -/
theorem exceptional_relations {U V S : ℚ}
    (un : U≠0) (vn : V≠0) (u₁ : U-1≠0) (v₁ : V-1≠0)
    (sn : 1-S≠0) (su : 1-S*U≠0) (sv : 1-S*V≠0) :
    let R := compare U V S
    R 0 1=R 3 4 ∧ R 0 3=R 1 4 ∧ R 1 2*(1-R 6 7)=1 ∧
    R 3 6*(1-R 2 5)=1 ∧ R 4 5=R 7 8 ∧ R 4 7=R 5 8 := by
  dsimp only
  have su' : 1-U*S≠0 := by rwa [mul_comm U S]
  have sv' : 1-V*S≠0 := by rwa [mul_comm V S]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change ((U-1)*(V-1)/((1-S*U)*(1-S*V)))/(V*(U-1)/(1-S*V))=
      (U*(V-1)/(1-S*U))/(U*V)
    field_simp [un,vn,u₁,su,sv,su',sv']
  · change ((U-1)*(V-1)/((1-S*U)*(1-S*V)))/(U*(V-1)/(1-S*U))=
      (V*(U-1)/(1-S*V))/(U*V)
    field_simp [un,vn,v₁,su,sv,su',sv']
  · change ((V*(U-1)/(1-S*V))/((U-1)/(1-S)))*(1-((V-1)/(1-S))/V)=1
    field_simp [vn,u₁,sn,sv,sv']
    ring
  · change ((U*(V-1)/(1-S*U))/((V-1)/(1-S)))*(1-((U-1)/(1-S))/U)=1
    field_simp [un,v₁,sn,su,su']
    ring
  · change U*V/U=V/1
    field_simp [un]
  · change U*V/V=U/1
    field_simp [vn]

/-- Three comparisons can be generically independent but have a
positive-dimensional special fibre, even on the ordered chart. -/
theorem special_level (U S : ℚ) : read U U S 1=read U U S 3 ∧
    read U U S 2=read U U S 6 ∧ read U U S 5=read U U S 7 := by
  exact ⟨rfl,rfl,rfl⟩

theorem special_level_rank :
    let a : Fin 3 → Fin 9 := ![1,2,5]
    let b : Fin 3 → Fin 9 := ![3,6,7]
    Matrix.det (fun i j => logGradientNumerator (a i) j-logGradientNumerator (b i) j :
      Matrix (Fin 3) (Fin 3) ℤ) = -19051200 := by
  simp only [grad_table]
  decide +kernel

/-- Three comparisons with one anchor, taken among the four adjacent
rectangles. -/
def adjacentKey (g : Grid ℤ) : ℚ × ℚ × ℚ :=
  (defect g 2 0/defect g 2 2, defect g 0 2/defect g 2 2, defect g 0 0/defect g 2 2)

private def anchoredKey (g : Grid ℤ) : ℚ × ℚ :=
  (WholeSquareCanonicalFibres.ratio g 1, WholeSquareCanonicalFibres.ratio g 2)

/-- The adjacent comparisons determine the full defect chart. -/
theorem adjacent_determines_chart {g h : Grid ℤ} (hg : g∈candidates) (hh : h∈candidates)
    (e : adjacentKey g=adjacentKey h) :
    ∀ i j, defect g i j=defect h i j := by
  let d := defect g
  let f := defect h
  have eu : d 2 0/d 2 2=f 2 0/f 2 2 := congrArg Prod.fst e
  have ev : d 0 2/d 2 2=f 0 2/f 2 2 := congrArg (fun x => x.2.1) e
  have ew : d 0 0/d 2 2=f 0 0/f 2 2 := congrArg (fun x => x.2.2) e
  have ng : d 2 2≠0 := (positive_defect hg 2 2).1.ne'
  have nh : f 2 2≠0 := (positive_defect hh 2 2).1.ne'
  have es : d 2 2=f 2 2 := by
    apply scale_unique (u:=d 2 0/d 2 2) (v:=d 0 2/d 2 2) (w:=d 0 0/d 2 2)
    · exact div_pos (positive_defect hg 2 0).1 (positive_defect hg 2 2).1
    · exact div_pos (positive_defect hg 0 2).1 (positive_defect hg 2 2).1
    · exact div_pos (positive_defect hg 0 0).1 (positive_defect hg 2 2).1
    · rw [div_mul_cancel₀ _ ng]; exact sub_pos.mpr (positive_defect hg 2 0).2
    · rw [div_mul_cancel₀ _ ng]; exact sub_pos.mpr (positive_defect hg 0 2).2
    · rw [eu,div_mul_cancel₀ _ nh]; exact sub_pos.mpr (positive_defect hh 2 0).2
    · rw [ev,div_mul_cancel₀ _ nh]; exact sub_pos.mpr (positive_defect hh 0 2).2
    · exact adjacent_scale hg
    · rw [eu,ev,ew]; exact adjacent_scale hh
  have e20 : d 2 0=f 2 0 := by
    rw [←es] at eu
    exact (div_left_inj' ng).mp eu
  have e02 : d 0 2=f 0 2 := by
    rw [←es] at ev
    exact (div_left_inj' ng).mp ev
  have ey : d 2 1=f 2 1 := by
    have H := band_defect (ratio_mul hg 2)
    have K := band_defect (ratio_mul hh 2)
    change d 2 1=d 2 2+d 2 0-d 2 2*d 2 0 at H
    change f 2 1=f 2 2+f 2 0-f 2 2*f 2 0 at K
    rw [H,K,es,e20]
  have ex : d 1 2=f 1 2 := by
    have H := band_defect (column_mul hg 2)
    have K := band_defect (column_mul hh 2)
    change d 1 2=d 2 2+d 0 2-d 2 2*d 0 2 at H
    change f 1 2=f 2 2+f 0 2-f 2 2*f 0 2 at K
    rw [H,K,es,e02]
  intro i j
  have H := grid_chart hg i j
  change d i j/d 2 2=chart (d 1 2/d 2 2) (d 2 1/d 2 2) (d 2 2) i j at H
  have K : f i j/f 2 2=chart (f 1 2/f 2 2) (f 2 1/f 2 2) (f 2 2) i j := grid_chart hh i j
  rw [ex,ey,es,←K] at H
  exact (div_left_inj' nh).mp H

private theorem anchored_key_of_adjacent {g h : Grid ℤ} (hg : g∈candidates)
    (hh : h∈candidates) (e : adjacentKey g=adjacentKey h) : anchoredKey g=anchoredKey h := by
  have d := adjacent_determines_chart hg hh e
  have key (i j) : ratio g i j=ratio h i j := by
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    have h := d i j
    unfold defect at h
    linarith only [h]
  exact Prod.ext (key 2 2) (key 1 1)

/-- Full primitive grids in a finite menu of adjacent comparisons are finite.
The fixed-ratio curve finiteness is the existing external input. -/
theorem finite_adjacent (faltings : WholeSquareCanonicalFibres.FibreFinite)
    {T : Set (ℚ × ℚ × ℚ)} (ft : T.Finite) :
    {g ∈ candidates | adjacentKey g∈T}.Finite := by
  let F (t : ℚ × ℚ × ℚ) := anchoredKey '' {g∈candidates | adjacentKey g=t}
  have hf (t) : (F t).Finite := by
    apply Set.Subsingleton.finite
    rintro a ⟨g,⟨hg,eg⟩,rfl⟩ b ⟨h,⟨hh,eh⟩,rfl⟩
    exact anchored_key_of_adjacent hg hh (eg.trans eh.symm)
  let A := ⋃ t∈T,F t
  have ha : A.Finite := ft.biUnion (fun t _ => hf t)
  let B := (Prod.fst '' A) ∪ (Prod.snd '' A)
  have hb : B.Finite := (ha.image _).union (ha.image _)
  apply (WholeSquareCanonicalFibres.finite_two_ratios faltings hb).subset
  rintro g ⟨hg,hT⟩
  have mem : anchoredKey g∈A := Set.mem_iUnion₂.mpr ⟨adjacentKey g,hT,g,⟨hg,rfl⟩,rfl⟩
  exact ⟨hg,Or.inl ⟨anchoredKey g,mem,rfl⟩,Or.inr ⟨anchoredKey g,mem,rfl⟩⟩

/-- The resulting bound on the normalized integral width is qualitative. -/
theorem adjacent_M_bounded (faltings : WholeSquareCanonicalFibres.FibreFinite)
    {T : Set (ℚ × ℚ × ℚ)} (ft : T.Finite) :
    ∃ B : ℤ, ∀ g∈candidates, adjacentKey g∈T →
      (g 2 2^3-g 0 0^3)/gapGcd g≤B := by
  let M (g : Grid ℤ) := (g 2 2^3-g 0 0^3)/gapGcd g
  obtain ⟨B,hB⟩ := ((finite_adjacent faltings ft).image M).bddAbove
  exact ⟨B,fun g hg hT => hB ⟨g,⟨hg,hT⟩,rfl⟩⟩

/-- The adjacent menu bounds the denominator of the absolute anchor by
the product of the three ratio numerators. -/
theorem adjacent_denominator {a : ℚ} {u v w x y z : ℤ}
    (xn : x≠0) (yn : y≠0) (zn : z≠0)
    (h : ((w:ℚ)/z)*(1-((u:ℚ)/x)*a)*(1-((v:ℚ)/y)*a)=((u:ℚ)/x)*((v:ℚ)/y)) :
    (a.den:ℤ) ∣ w*u*v := by
  rw [←Rat.num_div_den a] at h
  have dn : (a.den:ℚ)≠0 := by exact_mod_cast a.den_ne_zero
  have xn' : (x:ℚ)≠0 := by exact_mod_cast xn
  have yn' : (y:ℚ)≠0 := by exact_mod_cast yn
  have zn' : (z:ℚ)≠0 := by exact_mod_cast zn
  field_simp [dn,xn',yn',zn'] at h
  have eq : w*u*v*a.num^2=((u*v*z-w*x*y)*(a.den:ℤ)+w*(x*v+y*u)*a.num)*(a.den:ℤ) := by
    exact_mod_cast (show (w:ℚ)*u*v*a.num^2=
      (((u:ℚ)*v*z-w*x*y)*(a.den:ℚ)+w*((x:ℚ)*v+y*u)*a.num)*(a.den:ℚ) by
        linear_combination h)
  have cop : IsCoprime (a.num:ℤ) (a.den:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, Int.natAbs_natCast] using a.reduced
  exact (cop.symm.pow_right (n:=2)).dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_left _ _)

/-- A projective change of the six marks multiplies every value by
separate row and column factors, and leaves each rectangle ratio fixed. -/
theorem mobius_value {p q s : ℚ} (hp : 1+s*p≠0) (hq : 1+s*q≠0) :
    p/(1+s*p)-q/(1+s*q)=(p-q)/((1+s*p)*(1+s*q)) := by
  have hp' : 1+p*s≠0 := by rwa [mul_comm p s]
  have hq' : 1+q*s≠0 := by rwa [mul_comm q s]
  field_simp [hp,hq,hp',hq']
  field_simp [hp',hq']
  ring

/-- The factor on each row and column cancels from the cross-ratio of
any rectangle, including rectangles through the ninth cell. -/
theorem cross_ratio_scaling {a b c d r s p q : ℚ}
    (bn : b≠0) (cn : c≠0) (rn : r≠0) (sn : s≠0) (pn : p≠0) (qn : q≠0) :
    (r*p*a)*(s*q*d)/((r*q*b)*(s*p*c))=a*d/(b*c) := by
  field_simp [bn,cn,rn,sn,pn,qn]

/-- Fixed ratios alone do not bound primitive affine gaps on value
tables. This is the lower bound for two successive vertical gaps for
the marks 3, 7, 11 under the transform with s=1/n. -/
theorem mobius_gap_growth {n x y M : ℤ} (yp : 0<y) (ym : y≤M)
    (h : (n+3)*x=(n+11)*y) : n+3≤8*M := by
  have he : 8*y=(n+3)*(x-y) := by linear_combination -h
  have dvd : n+3 ∣ 8*y := ⟨x-y,he⟩
  exact (Int.le_of_dvd (by positivity) dvd).trans (by omega)

#print axioms resultant_equations
#print axioms denominator_square
#print axioms minor_factorization
#print axioms three_rows_rank
#print axioms anchor_rank_one
#print axioms adjacent_relation
#print axioms scale_unique
#print axioms adjacent_scale
#print axioms band_scale
#print axioms shape_quadratic
#print axioms shape_denominator_square
#print axioms grid_chart
#print axioms corner_scale
#print axioms gradient_classification
#print axioms exceptional_relations
#print axioms special_level
#print axioms special_level_rank
#print axioms adjacent_determines_chart
#print axioms finite_adjacent
#print axioms adjacent_M_bounded
#print axioms adjacent_denominator
#print axioms mobius_value
#print axioms cross_ratio_scaling
#print axioms mobius_gap_growth

end OMA.SemiMagicCubes.WholeSquareDefectRatioElimination
