import WholeSquareHigherShiftReadings
import WholeSquareQuinticDescent
import WholeSquareGenusTenCharacters

/-! Four marks on a diagonal cubic from the low, middle and high roots.
The middle column scales recover the earlier four cube tests on a fixed
quotient fibre. The fourth mark is the projection of the point at infinity
on the three-translate curve. -/
namespace OMA.SemiMagicCubes.WholeSquareFourthDiagonalPoint

open ResearchClaims (Grid SortedRootGrid)
open CubeProgressions (CubeValue)
open ThreeRationalTranslates (positivePoints starts)
abbrev I := Fin 3
def marked {K : Type*} [CommRing K] (l S a b : K) := a^3+l*b^3=S
def grid (a b c : I → ℚ) (u v : ℚ) : Grid ℚ :=
  ![fun j => a j/u*c j,c,fun j => b j/v*c j]
def gaps (g : Grid ℚ) := ∃ H L : ℚ, ∀ j, g 1 j^3-g 0 j^3=H ∧ g 2 j^3-g 1 j^3=L

theorem normalized_scales {u₀ u₁ u₂ c a b : ℚ} (h₀ : u₀≠0) (h₁ : u₁≠0) (h₂ : u₂≠0) :
    a/(u₁/u₀)*(u₁*c)=u₀*c*a ∧ b/(u₁/u₂)*(u₁*c)=u₂*c*b := by
  constructor <;> field_simp

/-- This calculation permits either sign for both differences. A constant
middle row would lose the cancellation that forces the fourth mark. -/
theorem signed_fourth {a b c : I → ℚ} {u v l S : ℚ} (ln : l≠0)
    (marks : ∀ j, marked l S (a j) (b j)) (ne : c 0≠c 1) :
    (∃ d e : ℚ, ∀ j, c j^3*(u^3-a j^3)=d ∧ c j^3*(b j^3-v^3)=e) ↔
    marked l S u v ∧ ∃ d : ℚ, ∀ j, c j^3*(u^3-a j^3)=d := by
  constructor
  · rintro ⟨d,e,h⟩
    unfold marked at marks
    have eq (j : I) : c j^3*(u^3+l*v^3-S)=d-l*e := by
      linear_combination (h j).1-l*(h j).2+c j^3*(marks j)
    have z : (c 0^3-c 1^3)*(u^3+l*v^3-S)=0 := by linear_combination eq 0-eq 1
    have cp := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (cp.ne ne))),
      d,fun j => (h j).1⟩
  · rintro ⟨m,d,h⟩
    unfold marked at m marks
    refine ⟨d,d/l,fun j => ⟨h j,(eq_div_iff ln).2 ?_⟩⟩
    linear_combination h j+c j^3*(marks j)-c j^3*m

theorem grid_gaps_iff {a b c : I → ℚ} {u v : ℚ} (un : u≠0) (vn : v≠0) :
    gaps (grid a b c u v) ↔
    ∃ d e : ℚ, ∀ j, c j^3*(u^3-a j^3)=d ∧ c j^3*(b j^3-v^3)=e := by
  have lower (j : I) : (grid a b c u v 1 j^3-grid a b c u v 0 j^3)*u^3 =
      c j^3*(u^3-a j^3) := by change (c j^3-(a j/u*c j)^3)*u^3=_; field_simp
  have upper (j : I) : (grid a b c u v 2 j^3-grid a b c u v 1 j^3)*v^3 =
      c j^3*(b j^3-v^3) := by change ((b j/v*c j)^3-c j^3)*v^3=_; field_simp
  constructor
  · rintro ⟨H,L,h⟩
    exact ⟨H*u^3,L*v^3,fun j => ⟨by rw [←lower,(h j).1],by rw [←upper,(h j).2]⟩⟩
  · rintro ⟨d,e,h⟩
    exact ⟨d/u^3,e/v^3,fun j => ⟨(eq_div_iff (pow_ne_zero _ un)).2 ((lower j).trans (h j).1),
      (eq_div_iff (pow_ne_zero _ vn)).2 ((upper j).trans (h j).2)⟩⟩

theorem sorted_gaps {g : Grid ℚ} (hg : SortedRootGrid g) :
    ∀ j, g 1 j^3-g 0 j^3=g 1 0^3-g 0 0^3 ∧ g 2 j^3-g 1 j^3=g 2 0^3-g 1 0^3 := by
  intro j
  have h := hg.2.2.2.2
  constructor <;> linarith only [h 1 j,h 2 j]

/-- Ordering the middle row orders every row. The three-cube progression
result proves distinctness even across different rows and columns. -/
theorem sorted_of_gaps {g : Grid ℚ} (gp : ∀ i j, 0<g i j) (mid : StrictMono (g 1))
    (col : StrictMono (fun i => g i 0)) (h : gaps g) : SortedRootGrid g := by
  obtain ⟨H,L,h⟩ := h
  let cp := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  let f (i : I) := g i 0^3 - g 1 0^3
  let t (j : I) := g 1 j^3
  have eq (i j : I) : g i j^3=f i+t j := by
    dsimp [f,t]; fin_cases i
    · change g 0 j^3=g 0 0^3-g 1 0^3+g 1 j^3; linear_combination (h 0).1-(h j).1
    · change g 1 j^3=g 1 0^3-g 1 0^3+g 1 j^3; ring
    · change g 2 j^3=g 2 0^3-g 1 0^3+g 1 j^3; linear_combination (h j).2-(h 0).2
  have fm : StrictMono f := fun _ _ e => sub_lt_sub_right (cp (col e)) _
  have tm : StrictMono t := cp.comp mid
  have inj := CubeProgressions.translated_cells_injective f t fm.injective tm.injective
    (fun i j => ⟨g i j,eq i j⟩) (fun i j => by rw [←eq]; exact pow_ne_zero _ (gp i j).ne')
  refine ⟨?_,gp,?_,?_,?_⟩
  · intro i k j l e
    exact Prod.mk_inj.mp (@inj (i,j) (k,l) ((eq i j).symm.trans ((congrArg (·^3) e).trans (eq k l))))
  · intro i j k e; apply cp.lt_iff_lt.mp; rw [eq,eq]; exact add_lt_add_right (tm e) _
  · intro j i k e; apply cp.lt_iff_lt.mp; rw [eq,eq]; exact add_lt_add_left (fm e) _
  · intro i j; rw [eq,eq,eq,eq]; ring

/-- Positive ordered chamber. The class uses the positive negatives of
the three signed differences, and its ratios are independent of that choice. -/
theorem sorted_lift_iff {a b : I → ℚ} {u v l S : ℚ} (ap : ∀ j, 0<a j)
    (bp : ∀ j, 0<b j) (am : StrictMono a) (up : 0<u) (vp : 0<v) (lp : 0<l)
    (marks : ∀ j, marked l S (a j) (b j)) :
    (∃ c : I → ℚ, SortedRootGrid (grid a b c u v)) ↔
      marked l S u v ∧ (∀ j, a j<u) ∧ ∀ j, CubeValue ((u^3-a 0^3)/(u^3-a j^3)) := by
  let cp := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  constructor
  · rintro ⟨c,h⟩
    have cm : StrictMono c := h.2.2.1 1
    have pos (j : I) : 0<c j := h.2.1 1 j
    have ac (j : I) : a j<u := by
      have e : a j/u*c j<1*c j := by simpa [grid] using h.2.2.2.1 j (show (0:I)<1 by decide)
      exact (div_lt_one up).mp ((mul_lt_mul_iff_left₀ (pos j)).mp e)
    have G := (grid_gaps_iff up.ne' vp.ne').1 ⟨_,_,sorted_gaps h⟩
    obtain ⟨mv,d,D⟩ := (signed_fourth lp.ne' marks (cm (show (0:I)<1 by decide)).ne).1 G
    refine ⟨mv,ac,fun j => ⟨c j/c 0,?_⟩⟩
    rw [div_pow,div_eq_div_iff (pow_pos (pos 0) 3).ne' (sub_pos.mpr (cp (ac j))).ne']
    linear_combination D j-D 0
  · rintro ⟨mv,au,cls⟩
    choose c hc using cls
    have dt (j : I) : 0<u^3-a j^3 := sub_pos.mpr (cp (au j))
    have pos (j : I) : 0<c j := cp.lt_iff_lt.mp (by rw [hc]; simpa using div_pos (dt 0) (dt j))
    have cm : StrictMono c := by
      intro j k jk; apply cp.lt_iff_lt.mp; rw [hc,hc]
      exact div_lt_div_of_pos_left (dt 0) (dt k) (sub_lt_sub_left (cp (am jk)) _)
    have vb (j : I) : v<b j := by
      apply cp.lt_iff_lt.mp
      apply (mul_lt_mul_iff_right₀ lp).mp
      have mj := marks j
      unfold marked at mj mv
      linarith only [mj,mv,cp (au j)]
    have gp (i j : I) : 0<grid a b c u v i j := by
      fin_cases i
      exacts [mul_pos (div_pos (ap j) up) (pos j),pos j,mul_pos (div_pos (bp j) vp) (pos j)]
    have col : StrictMono (fun i => grid a b c u v i 0) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i; fin_cases i
      · change a 0/u*c 0<c 0
        simpa using mul_lt_mul_of_pos_right ((div_lt_one up).2 (au 0)) (pos 0)
      · change c 0<b 0/v*c 0
        simpa using mul_lt_mul_of_pos_right ((one_lt_div vp).2 (vb 0)) (pos 0)
    refine ⟨c,sorted_of_gaps gp cm col ((grid_gaps_iff up.ne' vp.ne').2 ?_)⟩
    apply (signed_fourth lp.ne' marks (cm (show (0:I)<1 by decide)).ne).2
    exact ⟨mv,_,fun j => (eq_div_iff (dt j).ne').1 (hc j)⟩

/-- Arbitrary nonzero row scales, with signs retained. The ascending
middle row and the three inequalities are the entire ordered real chamber. -/
theorem signed_sorted_iff {a b c : I → ℚ} {u v l S : ℚ} (un : u≠0) (vn : v≠0) (ln : l≠0)
    (P : ∀ j, marked l S (a j) (b j)) :
    SortedRootGrid (grid a b c u v) ↔ StrictMono c ∧
      (∀ j, 0<c j ∧ 0<a j/u ∧ a j/u<1 ∧ 1<b j/v) ∧
      marked l S u v ∧ ∃ d : ℚ, ∀ j, c j^3*(u^3-a j^3)=d := by
  constructor
  · intro h
    have cm : StrictMono c := h.2.2.1 1
    have markedClass := (signed_fourth ln P (cm (show (0:I)<1 by decide)).ne).1
      ((grid_gaps_iff un vn).1 ⟨_,_,sorted_gaps h⟩)
    refine ⟨cm,fun j => ?_,markedClass⟩
    have pos : 0<c j := h.2.1 1 j
    have top : 0<a j/u*c j := h.2.1 0 j
    have less : a j/u*c j<1*c j := by simpa [grid] using h.2.2.2.1 j (show (0:I)<1 by decide)
    have more : 1*c j<b j/v*c j := by simpa [grid] using h.2.2.2.1 j (show (1:I)<2 by decide)
    exact ⟨pos,pos_of_mul_pos_left top pos.le,(mul_lt_mul_iff_left₀ pos).1 less,(mul_lt_mul_iff_left₀ pos).1 more⟩
  · rintro ⟨cm,ord,m,cls⟩
    have pos (i j : I) : 0<grid a b c u v i j := by
      obtain ⟨cp,ap,_,bp⟩ := ord j
      fin_cases i
      exacts [mul_pos ap cp,cp,mul_pos (zero_lt_one.trans bp) cp]
    have vert : StrictMono (fun i => grid a b c u v i 0) := by
      obtain ⟨cp,_,ap,bp⟩ := ord 0
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i; fin_cases i
      · change a 0/u*c 0<c 0; simpa using mul_lt_mul_of_pos_right ap cp
      · change c 0<b 0/v*c 0; simpa using mul_lt_mul_of_pos_right bp cp
    exact sorted_of_gaps pos cm vert ((grid_gaps_iff un vn).2
      ((signed_fourth ln P (cm (show (0:I)<1 by decide)).ne).2 ⟨m,cls⟩))

/-- The diagonal relation in any row order. The new middle row supplies
the denominator. This includes interchanging the two outer rows. -/
theorem permuted_equation (w x : I → ℚ) (σ : Equiv.Perm I)
    (eq : ∑ i, w i*x i^3=0) (wn : w (σ 0)≠0) (xn : x (σ 1)≠0) :
    marked (w (σ 2)/w (σ 0)) (-w (σ 1)/w (σ 0)) (x (σ 0)/x (σ 1)) (x (σ 2)/x (σ 1)) := by
  have E := (Equiv.sum_comp σ (fun i => w i*x i^3)).trans eq
  rw [Fin.sum_univ_three] at E
  unfold marked; field_simp [wn,xn]; linear_combination E

theorem median_permutations (σ : Equiv.Perm I) {l S : ℚ} (lp : 0<l) (sp : 0<S) :
    let w : I → ℚ := ![1,-S,l]
    (0<w (σ 2)/w (σ 0) ↔ σ 1=1) ∧ (σ 1=1 → 0< -w (σ 1)/w (σ 0)) := by
  have perm (i j k : I) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
      let w : I → ℚ := ![1,-S,l]
      (0<w k/w i ↔ j=1) ∧ (j=1 → 0< -w j/w i) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at * <;> simp_all <;> first | positivity | exact div_nonpos_of_nonneg_of_nonpos lp.le (neg_nonpos.mpr sp.le) | exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr sp.le) lp.le
  exact perm _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))

theorem column_order {a : I → ℚ} (inj : Function.Injective a) :
    ∃ σ : Equiv.Perm I, StrictMono (a ∘ σ) :=
  ⟨Tuple.sort a,(Tuple.monotone_sort a).strictMono_iff_injective.mpr (inj.comp (Tuple.sort a).injective)⟩

/-- On the three-translate curve, projection forgets its homogenizing
coordinate. This identity recovers exactly the lost cube condition. -/
theorem translate_projection {x y z H L : ℚ} (yn : y≠0) (hn : H≠0) (ln : L≠0) :
    y^3-x^3=H ∧ z^3-y^3=L ↔
      marked (H/L) (1+H/L) (x/y) (z/y) ∧ y^3*(1-(x/y)^3)=H := by
  have curve : marked (H/L) (1+H/L) (x/y) (z/y) ↔
      L*(x^3-y^3)+H*(z^3-y^3)=0 := by
    unfold marked; field_simp [yn,ln]
    constructor <;> intro e <;> linear_combination e
  have diff : y^3*(1-(x/y)^3)=y^3-x^3 := by field_simp [yn]
  rw [curve,diff]
  constructor
  · rintro ⟨h,k⟩; exact ⟨by linear_combination -L*h+H*k,h⟩
  · rintro ⟨e,h⟩
    refine ⟨h,(mul_left_cancel₀ hn ?_)⟩
    linear_combination e+L*h

theorem physical_marks {g : Grid ℚ} (hg : SortedRootGrid g) :
    let H := g 1 0^3-g 0 0^3
    let L := g 2 0^3-g 1 0^3
    0<H ∧ 0<L ∧ marked (H/L) (1+H/L) 1 1 ∧ ∀ j,
      marked (H/L) (1+H/L) (g 0 j/g 1 j) (g 2 j/g 1 j) ∧
      g 1 j^3*(1-(g 0 j/g 1 j)^3)=H := by
  dsimp only
  let cp := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have hp := sub_pos.mpr (cp (hg.2.2.2.1 0 (show (0:I)<1 by decide)))
  have lp := sub_pos.mpr (cp (hg.2.2.2.1 0 (show (1:I)<2 by decide)))
  exact ⟨hp,lp,by simp [marked],fun j => (translate_projection (hg.2.1 1 j).ne' hp.ne' lp.ne').1
    (sorted_gaps hg j)⟩

theorem infinity_mark {x y z u v : ℚ} (yn : y≠0)
    (xy : y^3-x^3=0) (zy : z^3-x^3=0) : (u*(x/y), v*(z/y))=(u,v) := by
  have cp := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  obtain rfl := cp (sub_eq_zero.mp xy)
  obtain rfl := cp (sub_eq_zero.mp zy)
  simp [yn]

def readable (H L : ℚ) : Set (ℚ×ℚ) :=
  {P | 0<P.1 ∧ P.1<1 ∧ marked (H/L) (1+H/L) P.1 P.2 ∧ CubeValue (H/(1-P.1^3))}

/-- The rational positive affine chart of the genus-ten fibre maps
bijectively to the marked points passing the single middle-root test. -/
theorem projected_bijection {H L : ℚ} (hp : 0<H) (lp : 0<L) :
    Set.BijOn (fun p : ℚ×ℚ×ℚ => (p.1/p.2.1,p.2.2/p.2.1)) (positivePoints H (H+L))
      (readable H L) := by
  let cp := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have data {x y z : ℚ} (h : (x,y,z)∈positivePoints H (H+L)) :
      0<x ∧ x<y ∧ marked (H/L) (1+H/L) (x/y) (z/y) ∧ y^3=H/(1-(x/y)^3) := by
    obtain ⟨hx,hy,hz⟩ := h
    change y^3-x^3=H at hy; change z^3-x^3=H+L at hz
    have low : x<y := cp.lt_iff_lt.mp (by linarith)
    have yp := hx.trans low
    have q := (translate_projection (z:=z) yp.ne' hp.ne' lp.ne').1 ⟨hy,by linarith only [hy,hz]⟩
    have lt : (x/y)^3<1 := by exact (pow_lt_one₀ (div_pos hx yp).le ((div_lt_one yp).2 low) (by decide))
    exact ⟨hx,low,q.1,(eq_div_iff (sub_ne_zero.mpr lt.ne')).2 q.2⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y,z⟩ h
    obtain ⟨hx,lt,eq,w⟩ := data h
    exact ⟨div_pos hx (hx.trans lt),(div_lt_one (hx.trans lt)).2 lt,eq,y,w⟩
  · rintro ⟨x,y,z⟩ h ⟨a,b,c⟩ k e
    obtain ⟨hx,lt,_,hy⟩ := data h
    obtain ⟨ha,lt',_,hb⟩ := data k
    change (x/y,z/y)=(a/b,c/b) at e
    obtain ⟨ea,ec⟩ := Prod.mk_inj.mp e
    have yb : y=b := cp.injective (hy.trans (by rw [ea,←hb]))
    subst b
    have nz := (hx.trans lt).ne'
    exact Prod.ext ((div_left_inj' nz).1 ea) (Prod.ext rfl ((div_left_inj' nz).1 ec))
  · rintro ⟨a,b⟩ ⟨ap,al,m,⟨y,hy⟩⟩
    have small : a^3<1 := pow_lt_one₀ ap.le al (by decide)
    have den := sub_pos.mpr small
    have yp : 0<y := cp.lt_iff_lt.mp (by rw [hy]; simpa using div_pos hp den)
    have canc (x : ℚ) : x*y/y=x := mul_div_cancel_right₀ _ yp.ne'
    have h := (translate_projection (x:=a*y) (z:=b*y) yp.ne' hp.ne' lp.ne').2
      ⟨by simpa only [canc] using m,by rw [canc]; exact (eq_div_iff den.ne').1 hy⟩
    exact ⟨(a*y,y,b*y),⟨mul_pos ap yp,h.1,by dsimp; linarith only [h.1,h.2]⟩,
      Prod.ext (canc a) (canc b)⟩

theorem official_iff_three_projected :
    type_of% @MagicSquares.exists_semi_magic_square_cubes ↔
      ∃ H L : ℚ, 0<H ∧ 0<L ∧ 3≤(readable H L).encard := by
  have count {H L : ℚ} (hp : 0<H) (lp : 0<L) : (readable H L).encard=(starts H (H+L)).encard :=
    (Set.encard_congr (Equiv.ofBijective _ (projected_bijection hp lp).bijective)).symm.trans
      (Set.encard_congr (Equiv.ofBijective _ (ThreeRationalTranslates.first_cube_bijOn H (H+L)).bijective))
  rw [ThreeRationalTranslates.official_iff_three_le_encard]
  constructor
  · rintro ⟨H,K,hp,hk,sz⟩
    refine ⟨H,K-H,hp,sub_pos.mpr hk,?_⟩
    simpa [count hp (sub_pos.mpr hk)] using sz
  · rintro ⟨H,L,hp,lp,sz⟩
    exact ⟨H,H+L,hp,by linarith,(count hp lp) ▸ sz⟩

theorem canonical_reconstruction {g : Grid ℚ} (hg : SortedRootGrid g) :
    grid (fun j => g 0 j/g 1 j) (fun j => g 2 j/g 1 j) (g 1) 1 1=g := by
  funext i j; fin_cases i <;> simp [grid,(hg.2.1 1 j).ne']

theorem coefficient_gauge {l S u v : ℚ} (un : u≠0) (m : marked l S u v) :
    1+l*(v/u)^3=S*(u⁻¹)^3 ∧ (l*(v/u)^3)*(S*(u⁻¹)^3)=(l*S)*(v/u^2)^3 := by
  unfold marked at m
  constructor <;> field_simp [un]
  linear_combination m

theorem canonical_noncube {H L : ℚ} (hp : 0<H) (lp : 0<L) :
    ¬CubeValue ((H/L)*(1+H/L)) := by
  rintro ⟨r,h⟩
  apply WholeSquareGenusTen.gap_triple_product_noncube hp (by linarith : H<H+L)
  refine ⟨r*L,?_⟩
  rw [mul_pow,h]; field_simp [lp.ne']; ring

def parameter (A p : ℚ) := 1-A/p

theorem reciprocal_ratio (x y : ℚ) : CubeValue (x/y) ↔ CubeValue (y/x) := by
  constructor <;> rintro ⟨w,h⟩ <;> exact ⟨w⁻¹,by rw [inv_pow,h,inv_div]⟩

/-- Eliminate both row scales from the ordered problem. The parameter p
is the cube of the first coordinate of the fourth mark. -/
theorem admissible_parameter {a b : I → ℚ} {p l S : ℚ} (ap : ∀ j, 0<a j)
    (bp : ∀ j, 0<b j) (am : StrictMono a) (lp : 0<l)
    (P : ∀ j, marked l S (a j) (b j)) :
    (∃ (u v : ℚ) (c : I → ℚ), u^3=p ∧ 0<u ∧ 0<v ∧ SortedRootGrid (grid a b c u v)) ↔
      a 2^3<p ∧ p<S ∧ CubeValue p ∧ CubeValue ((S-p)/l) ∧
        ∀ j, CubeValue ((p-a j^3)/(p-a 0^3)) := by
  let cp := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  constructor
  · rintro ⟨u,v,c,rfl,up,vp,good⟩
    obtain ⟨m,au,eq⟩ := (sorted_lift_iff ap bp am up vp lp P).1 ⟨c,good⟩
    unfold marked at m
    exact ⟨cp (au 2),by linarith only [m,mul_pos lp (pow_pos vp 3)],⟨u,rfl⟩,
      ⟨v,(eq_div_iff lp.ne').2 (by linear_combination m)⟩,fun j => (reciprocal_ratio ..).1 (eq j)⟩
  · rintro ⟨lo,hi,⟨u,rfl⟩,⟨v,hv⟩,c⟩
    have top := cp.lt_iff_lt.mp lo
    have up := (ap 2).trans top
    have vp : 0<v := cp.lt_iff_lt.mp (by simpa [hv] using div_pos (sub_pos.mpr hi) lp)
    have m : marked l S u v := by
      unfold marked; linear_combination (eq_div_iff lp.ne').1 hv
    have au (j : I) := (am.monotone (show j≤2 from Fin.le_last j)).trans_lt top
    obtain ⟨k,hk⟩ := (sorted_lift_iff ap bp am up vp lp P).2 ⟨m,au,fun j => (reciprocal_ratio ..).1 (c j)⟩
    exact ⟨u,v,k,rfl,up,vp,hk⟩

/-- The factor k and the two horizontal coefficients below are the
actual quotient-complement coefficients of the given root matrix. -/
theorem anchored_coefficients {a b : I → ℚ} {l S : ℚ}
    (ap : ∀ j, a j≠0) (bn : b 0≠0) (ln : l≠0) (P : ∀ j, marked l S (a j) (b j)) (j : I) :
    let B : Grid ℚ := ![a,fun _ => 1,b]
    let r := WholeSquareHigherShiftReadings.anchor B
    r 1 j=a 0/a j ∧ r 2 j=a 0*b j/(a j*b 0) ∧
      1-r 2 j^3=S/(S-a 0^3)*(1-r 1 j^3) := by
  dsimp only
  have E : S-a 0^3=l*b 0^3 := by have Q := P 0; unfold marked at Q; linarith only [Q]
  change a 0*1/(a j*1)=a 0/a j ∧ a 0*b j/(a j*b 0)=_ ∧
    1-(a 0*b j/(a j*b 0))^3=S/(S-a 0^3)*(1-(a 0*1/(a j*1))^3)
  refine ⟨by ring,rfl,?_⟩
  simp only [mul_one]
  rw [E]
  have eq := P j
  unfold marked at eq
  field_simp [ap j,bn,ln]
  linear_combination -a j^3*E-a 0^3*eq

/-- Coordinate rescalings change the two raw coefficients by cube
factors and preserve the reconstructed grid entry by entry. -/
theorem rescale_marks {a b c : I → ℚ} {u v l S m n : ℚ} (mn : m≠0) (nn : n≠0)
    (P : ∀ j, marked l S (a j) (b j)) (Q : marked l S u v) :
    (∀ j, marked (l*(m/n)^3) (m^3*S) (m*a j) (n*b j)) ∧
    marked (l*(m/n)^3) (m^3*S) (m*u) (n*v) ∧
    grid (fun j => m*a j) (fun j => n*b j) c (m*u) (n*v)=grid a b c u v := by
  have move {x y : ℚ} (q : marked l S x y) : marked (l*(m/n)^3) (m^3*S) (m*x) (n*y) := by
    unfold marked at *
    rw [←q]; field_simp [nn]
  refine ⟨fun j => move (P j),move Q,?_⟩
  funext i j; fin_cases i <;> simp [grid,mul_div_mul_left _ _ mn,mul_div_mul_left _ _ nn]

theorem pole_parameters {a b u v l S : ℚ} (P : marked l S a b) (Q : marked l S u v)
    (vn : v≠0) (sn : S≠0) :
    (1-u^3/S)*(b/v)^3=1-a^3/S ∧
    (1-a^3/S)-(1-u^3/S)=(u^3-a^3)/S := by
  unfold marked at P Q
  constructor <;> field_simp [sn,vn]
  · linear_combination -b^3*Q+v^3*P
  · ring

/-- These are the four arms of the existing pole test at the affine
coordinate t=1-p/S. Both differences use the same Möbius parameter. -/
theorem old_pole_arms (A : I → ℚ) (S p : ℚ) (sn : S≠0) :
    let r (j : I) := 1-A j/S
    let t := 1-p/S
    WholeSquareQuinticDescent.arms (r 0) (r 1) (r 2) t =
      ![(p-A 1)/(p-A 0),(p-A 1)/(p-A 2),A 1/p,(S-A 1)/(S-p)] := by
  have diff (x y : ℚ) : (1-x/S)-(1-y/S)=(y-x)/S := by ring
  have one (x : ℚ) : 1-x/S=(S-x)/S := by field_simp
  dsimp only [WholeSquareQuinticDescent.arms]
  rw [diff,diff,diff,sub_sub_cancel,sub_sub_cancel,one (A 1),one p]
  simp [div_div_div_cancel_right₀ sn]

theorem cube_factor {x s : ℚ} (sn : s≠0) : CubeValue (s^3*x) ↔ CubeValue x := by
  constructor
  · rintro ⟨w,h⟩; exact ⟨w/s,by rw [div_pow,h]; field_simp⟩
  · rintro ⟨w,h⟩; exact ⟨s*w,by rw [mul_pow,h]⟩

/-- At p=u³ the four old fibre radicands use T=1-a₀³/p, k=S/(S-a₀³)
and Lⱼ=1-a₀³/aⱼ³. The displayed change is invertible on the open chart. -/
theorem fibre_coordinates {a b : I → ℚ} {p l S : ℚ} (ap : ∀ i, a i≠0)
    (bn : b 0≠0) (ln : l≠0) (pn : p≠0) (dn : p-a 0^3≠0)
    (mark : marked l S (a 0) (b 0)) :
    let T := parameter (a 0^3) p
    let k := S/(S-a 0^3)
    let L j := 1-a 0^3/a j^3
    p=a 0^3/(1-T) ∧
    (CubeValue p ∧ CubeValue ((S-p)/l) ∧ (∀ j, CubeValue ((p-a j^3)/(p-a 0^3))) ↔
      CubeValue (1-T) ∧ CubeValue (1-k*T) ∧ (∀ j, CubeValue (1-L j/T))) := by
  dsimp only
  let A := a 0^3
  have An : A≠0 := pow_ne_zero _ (ap 0)
  have Ssub : S-A=l*b 0^3 := by unfold marked at mark; dsimp [A]; linarith
  have kn : S-A≠0 := Ssub ▸ mul_ne_zero ln (pow_ne_zero _ bn)
  have pnA : p-A≠0 := dn
  have t : parameter A p=(p-A)/p := by unfold parameter; field_simp
  have first : 1-parameter A p=A/p := by unfold parameter; ring
  have first_cube : CubeValue (1-parameter A p) ↔ CubeValue p := by
    rw [first,div_eq_mul_inv]
    refine (cube_factor (ap 0)).trans ?_
    constructor <;> rintro ⟨w,h⟩ <;> exact ⟨w⁻¹,by simp [inv_pow,h]⟩
  have mid (x : ℚ) (hx : x^3=p) : CubeValue (1-S/(S-A)*parameter A p) ↔ CubeValue ((S-p)/l) := by
    have xn : x≠0 := fun h => pn (by rw [←hx,h]; norm_num)
    have E : 1-S/(S-A)*parameter A p=(a 0/(b 0*x))^3*((S-p)/l) := by
      rw [t,←hx,div_pow,mul_pow]
      change _=A/(b 0^3*x^3)*_
      field_simp [kn,bn,ln,xn]
      linear_combination A*(x^3-S)*Ssub
    rw [E]; exact cube_factor (div_ne_zero (ap 0) (mul_ne_zero bn xn))
  have side (j : I) : CubeValue (1-(1-A/a j^3)/parameter A p) ↔ CubeValue ((p-a j^3)/(p-A)) := by
    have E : 1-(1-A/a j^3)/parameter A p=(a 0/a j)^3*((p-a j^3)/(p-A)) := by
      rw [t,div_pow]
      change _=A/a j^3*_
      field_simp [pn,pnA,ap j]; ring
    rw [E]; exact cube_factor (div_ne_zero (ap 0) (ap j))
  refine ⟨by change p=A/(1-parameter A p); rw [first]; field_simp,?_⟩
  constructor
  · rintro ⟨h,v,c⟩
    obtain ⟨x,hx⟩ := h
    exact ⟨first_cube.2 ⟨x,hx⟩,(mid x hx).2 v,fun j => (side j).2 (c j)⟩
  · rintro ⟨h,v,c⟩
    obtain ⟨x,hx⟩ := first_cube.1 h
    exact ⟨⟨x,hx⟩,(mid x hx).1 v,fun j => (side j).1 (c j)⟩

theorem inverse_parameter {A T : ℚ} (an : A≠0) :
    parameter A (A/(1-T))=T := by
  unfold parameter; field_simp [an]; ring

theorem fibre_interval {A B p S : ℚ} (ap : 0<A) (bp : 0<B) (pp : 0<p) (sp : 0<S) :
    B<p ∧ p<S ↔ 1-A/B<parameter A p ∧ parameter A p<1-A/S := by
  unfold parameter
  simp only [sub_lt_sub_iff_left]
  constructor
  · rintro ⟨h,k⟩; exact ⟨div_lt_div_of_pos_left ap bp h,div_lt_div_of_pos_left ap pp k⟩
  · rintro ⟨h,k⟩
    constructor
    · by_contra! e; exact h.not_ge (div_le_div_of_nonneg_left ap.le pp e)
    · by_contra! e; exact k.not_ge (div_le_div_of_nonneg_left ap.le sp e)

/-- Over an algebraically closed field, any independently chosen marked
points away from the pole satisfy both gap conditions after column scaling.
Over Q the existence of these cube roots is the arithmetic condition. -/
theorem geometric_lift {K : Type*} [Field K] [IsAlgClosed K] {l S u v : K}
    {a b : I → K} (ln : l≠0) (m : marked l S u v) (P : ∀ j, marked l S (a j) (b j))
    (nz : ∀ j, u^3-a j^3≠0) :
    ∃ c : I → K, c 0=1 ∧ ∀ j, c j≠0 ∧ c j^3*(u^3-a j^3)=u^3-a 0^3 ∧
      c j^3*(b j^3-v^3)=(u^3-a 0^3)/l := by
  unfold marked at m P
  choose r hr using fun j => IsAlgClosed.exists_pow_nat_eq ((u^3-a 0^3)/(u^3-a j^3)) (by decide : 0<3)
  let c (j : I) := if j=0 then 1 else r j
  have d (j : I) : c j^3*(u^3-a j^3)=u^3-a 0^3 := by
    by_cases h : j=0
    · subst j; simp [c]
    · simp [c,h,hr, nz j]
  refine ⟨c,by simp [c],fun j => ⟨?_,d j,(eq_div_iff ln).2 ?_⟩⟩
  · rintro z; exact nz 0 (by rw [←d j,z]; simp)
  · linear_combination d j+c j^3*(P j)-c j^3*m

/-- The swapped versions of all three taxicab points are in the required
ordered real chamber. Each fails the same two-column rational cube test. -/
theorem taxicab_swaps :
    let a : I → ℚ := ![167,228,255]
    let b : I → ℚ := ![436,423,414]
    ∀ i, marked 1 87539319 (b i) (a i) ∧ (∀ j, a j<b i ∧ a i<b j) ∧
      ¬CubeValue ((b i^3-a 0^3)/(b i^3-a 1^3)) := by
  dsimp only
  let a : I → ℚ := ![167,228,255]
  let b : I → ℚ := ![436,423,414]
  let f (i : I) := (b i^3-a 0^3)/(b i^3-a 1^3)
  let k : I → ℕ := ![176,169,165]
  have pass : ∀ i, b i^3+1*a i^3=87539319 ∧ (∀ j, a j<b i ∧ a i<b j) ∧
      k i^3<(f i).den ∧ (f i).den<(k i+1)^3 := by decide +kernel
  intro i
  obtain ⟨e,o,lo,hi⟩ := pass i
  refine ⟨e,o,?_⟩
  rintro ⟨r,hr⟩
  change r^3=f i at hr
  rw [←hr,Rat.den_pow] at lo hi
  by_cases le : r.den≤k i
  · exact lo.not_ge (Nat.pow_le_pow_left le 3)
  · exact hi.not_ge (Nat.pow_le_pow_left (by omega : k i+1≤r.den) 3)

#print axioms normalized_scales
#print axioms signed_fourth
#print axioms grid_gaps_iff
#print axioms sorted_gaps
#print axioms sorted_of_gaps
#print axioms sorted_lift_iff
#print axioms signed_sorted_iff
#print axioms permuted_equation
#print axioms median_permutations
#print axioms column_order
#print axioms translate_projection
#print axioms physical_marks
#print axioms infinity_mark
#print axioms projected_bijection
#print axioms official_iff_three_projected
#print axioms canonical_reconstruction
#print axioms coefficient_gauge
#print axioms canonical_noncube
#print axioms reciprocal_ratio
#print axioms admissible_parameter
#print axioms anchored_coefficients
#print axioms rescale_marks
#print axioms pole_parameters
#print axioms old_pole_arms
#print axioms cube_factor
#print axioms fibre_coordinates
#print axioms inverse_parameter
#print axioms fibre_interval
#print axioms geometric_lift
#print axioms taxicab_swaps
end OMA.SemiMagicCubes.WholeSquareFourthDiagonalPoint

