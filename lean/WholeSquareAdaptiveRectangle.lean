import WholeSquareRectangleWidth
import WholeSquareParallelStepHeight
import WholeSquareOuterSlopeChartDefect
import WholeSquareOuterSlopeAllCharts

/-! A common adjacent-gap ratio retained by width and the opposite-edge weight. -/
namespace OMA.SemiMagicCubes.WholeSquareAdaptiveRectangle

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareLocalGapContent (Corners)
open WholeSquareRectangleWidth (width differences rectangle Ordered grid_rectangle)
open WholeSquareParallelStepHeight (weight stepGcd numerator)
open WholeSquareNineCornerCharts (scale P Q R rowBand colBand overlap)

def ratioBox (B : ℤ) : Set ℚ :=
  (fun p : ℤ × ℤ => (p.1:ℚ)/p.2) '' (Set.Icc 1 B ×ˢ Set.Icc 1 B)

def gapRatio (r : Corners) : ℚ := ((r.b-r.a:ℤ):ℚ)/(r.c-r.a:ℤ)

def chartWeight (r : Corners) : ℤ := weight r.a r.b r.c r.d

theorem finite_ratio_box (B : ℤ) : (ratioBox B).Finite :=
  ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _

theorem inverse_ratio_box {B : ℤ} {q : ℚ} (h : q∈ratioBox B) : q⁻¹∈ratioBox B := by
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := h
  exact ⟨(v,u),⟨hv,hu⟩,(inv_div _ _).symm⟩

/-- Bounded height of the gap ratio bounds the intrinsic denominator when
one of the two gap coordinates is an integral affine function of the other. -/
theorem affine_den_cap {B a d : ℤ} {q x : ℚ} (h : q∈ratioBox B)
    (e : x=a+d*q) : (x.den:ℤ)≤B := by
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,hq⟩ := h
  have vp : 0<v := lt_of_lt_of_le (by decide : (0:ℤ)<1) hv.1
  have vn : (v:ℚ)≠0 := by exact_mod_cast vp.ne'
  have ex : x=((a*v+d*u:ℤ):ℚ)/v := by
    rw [e,←hq]
    push_cast
    field_simp [vn]
  have dvd : (x.den:ℤ)∣v := by
    rw [ex,←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  exact (Int.le_of_dvd vp dvd).trans hv.2

private theorem ratio_eq {r : Corners} {s m n : ℤ} (sn : s≠0)
    (h : r.b-r.a=s*m) (k : r.c-r.a=s*n) :
    gapRatio r=(m:ℚ)/n := by
  unfold gapRatio
  rw [h,k]
  push_cast
  exact mul_div_mul_left _ _ (by exact_mod_cast sn)

theorem width_retains_ratio {r : Corners} (ord : Ordered r) :
    gapRatio r∈ratioBox (width r) := by
  let G := differences r
  let u := (r.b-r.a)/G
  let v := (r.c-r.a)/G
  have gp : 0<G := by
    unfold G differences
    exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (sub_ne_zero.mpr ord.2.1.ne')
  have db : G∣r.b-r.a := Int.gcd_dvd_left .. 
  have dc : G∣r.c-r.a := (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_left ..)
  have dd : G∣r.d-r.a := (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_right ..)
  have hu : G*u=r.b-r.a := Int.mul_ediv_cancel' db
  have hv : G*v=r.c-r.a := Int.mul_ediv_cancel' dc
  have hw : G*width r=r.d-r.a := Int.mul_ediv_cancel' dd
  have a {t : ℤ} (pos : 0<t-r.a) (top : t≤r.d) {n : ℤ} (e : G*n=t-r.a) :
      n∈Set.Icc 1 (width r) := by
    have p : 0<n := pos_of_mul_pos_right (e ▸ pos) gp.le
    have le : n≤width r := (mul_le_mul_iff_right₀ gp).mp (by rw [e,hw]; exact sub_le_sub_right top _)
    exact ⟨by omega,le⟩
  exact ⟨(u,v),⟨a (sub_pos.mpr ord.2.1) ord.2.2.2.1.le hu,
    a (sub_pos.mpr ord.2.2.1) ord.2.2.2.2.1.le hv⟩,
    (ratio_eq gp.ne' hu.symm hv.symm).symm⟩

/-- The positive mixed difference sees the same ratio using only the two
parallel reduced numerators. This lemma needs no cube equation. -/
theorem weight_retains_ratio {r : Corners} (ord : Ordered r) (mp : 0<r.mixed) :
    gapRatio r∈ratioBox (chartWeight r) := by
  let A := stepGcd (r.b-r.a) (r.d-r.c)
  let B := stepGcd (r.c-r.a) (r.d-r.b)
  let x := numerator (r.b-r.a) (r.d-r.c)
  let y := numerator (r.c-r.a) (r.d-r.b)
  let x' := (r.d-r.c)/A
  let y' := (r.d-r.b)/B
  have ha : 0<A := by
    unfold A stepGcd
    exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (sub_ne_zero.mpr ord.2.1.ne')
  have hb : 0<B := by
    unfold B stepGcd
    exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (sub_ne_zero.mpr ord.2.2.1.ne')
  have h : A*x=r.b-r.a := Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)
  have h' : A*x'=r.d-r.c := Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)
  have k : B*y=r.c-r.a := Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)
  have k' : B*y'=r.d-r.b := Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)
  have dx : A*(x-x')=r.mixed := by unfold Corners.mixed; linarith only [h,h']
  have dy : B*(y-y')=r.mixed := by unfold Corners.mixed; linarith only [k,k']
  have xp := pos_of_mul_pos_right (h ▸ sub_pos.mpr ord.2.1) ha.le
  have yp := pos_of_mul_pos_right (k ▸ sub_pos.mpr ord.2.2.1) hb.le
  have x'p := pos_of_mul_pos_right (h' ▸ sub_pos.mpr ord.2.2.2.2.1) ha.le
  have y'p := pos_of_mul_pos_right (k' ▸ sub_pos.mpr ord.2.2.2.1) hb.le
  have sx := pos_of_mul_pos_right (dx ▸ mp) ha.le
  have sy := pos_of_mul_pos_right (dy ▸ mp) hb.le
  have e : gapRatio r=((x*(y-y'):ℤ):ℚ)/(y*(x-x'):ℤ) := by
    unfold gapRatio
    apply (div_eq_div_iff (by exact_mod_cast sub_ne_zero.mpr ord.2.2.1.ne')
      (by exact_mod_cast (mul_pos yp sx).ne')).mpr
    exact_mod_cast (show (r.b-r.a)*(y*(x-x'))=(x*(y-y'))*(r.c-r.a) by
      rw [←h,←k]
      linear_combination (x*y)*dx - (x*y)*dy)
  change gapRatio r∈ratioBox (x*y)
  refine ⟨(x*(y-y'),y*(x-x')),⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,e.symm⟩
  · have := mul_pos xp sy; omega
  · exact mul_le_mul_of_nonneg_left (sub_le_self _ y'p.le) xp.le
  · have := mul_pos yp sx; omega
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (sub_le_self _ x'p.le) yp.le

/-- Positive bounded width or positive bounded weight each force the same
finite menu, on either side of the exact ninth-root constraint. -/
theorem ratio_escape {r : Corners} {B : ℤ} (o : Ordered r) (mix : 0<r.mixed)
    (escape : gapRatio r∉ratioBox B) : B<width r ∧ B<chartWeight r := by
  have down {b : ℤ} (h : b≤B) : ratioBox b⊆ratioBox B := by
    rintro q ⟨p,⟨hp,hq⟩,eq⟩
    exact ⟨p,⟨⟨hp.1,hp.2.trans h⟩,⟨hq.1,hq.2.trans h⟩⟩,eq⟩
  exact ⟨lt_of_not_ge (fun h => escape (down h (width_retains_ratio o))),
    lt_of_not_ge (fun h => escape (down h (weight_retains_ratio o mix)))⟩

/-- The two band factors transport the two side denominators to all nine charts. -/
theorem side_factorization {g : Grid ℤ} (hg : g∈candidates) (i j : Fin 3) :
    P g i j=rowBand g i*overlap g i j ∧ Q g i j=colBand g j*overlap g i j := by
  obtain ⟨p,q⟩ := WholeSquareNineCornerCharts.side_denominators hg.1 i j
  have e := (WholeSquareNineCornerCharts.scale_overlap hg.1 hg.2 i j).2
  have sp := WholeSquareNineCornerCharts.scale_pos hg.1 i j
  have rp : 0<rowBand g i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul,zero_mul] at e
    omega
  have cp : 0<colBand g j := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero,zero_mul] at e
    omega
  have a : colBand g j*(rowBand g i*overlap g i j)=scale g i j := by rw [←e]; ring
  have b : rowBand g i*(colBand g j*overlap g i j)=scale g i j := by rw [←e]; ring
  constructor
  · rw [p,←a]
    exact Nat.mul_div_cancel_left _ cp
  · rw [q,←b]
    exact Nat.mul_div_cancel_left _ rp

theorem same_band_denominator {g : Grid ℤ} (hg : g∈candidates) (i j k : Fin 3) (ne : j≠k) :
    (P g i j).gcd (P g i k)=rowBand g i ∧ (Q g j i).gcd (Q g k i)=colBand g i := by
  rw [(side_factorization hg i j).1,(side_factorization hg i k).1,
    (side_factorization hg j i).2,(side_factorization hg k i).2,Nat.gcd_mul_left,Nat.gcd_mul_left]
  rw [(WholeSquareNineCornerCharts.overlaps_coprime hg.1 hg.2 (Or.inr ne)).gcd_eq_one,
    (WholeSquareNineCornerCharts.overlaps_coprime hg.1 hg.2 (Or.inl ne)).gcd_eq_one,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

theorem crossing_denominators {g : Grid ℤ} (hg : g∈candidates)
    {i j k l : Fin 3} (ik : i≠k) (jl : j≠l) {s t : ℕ}
    (hs : s∣scale g i j) (ht : t∣scale g k l) : Nat.Coprime s t :=
  ((WholeSquareNineCornerCharts.crossing hg.1 hg.2 ik jl).coprime_dvd_left hs).coprime_dvd_right ht

open WholeSquareOuterSlopeChartDefect (Additive ExactAway)

/-- All four rectangles meeting the southeast unknown have exactly the
same cubic defect, expressed here in terms of their common mixed gap. -/
theorem ninth_residual {F g : Grid ℤ} (a : Additive F) (e : ExactAway F g (2,2))
    {i j : Fin 3} (hi : i≠2) (hj : j≠2) :
    let x := g i j
    let h := g i 2-x
    let k := g 2 j-x
    let z := g 2 2
    let m := x+h+k-z
    g 2 2^3-F 2 2 = 3*h*k*(2*x+h+k) -
      m*((x+h+k)^2+(x+h+k)*z+z^2) := by
  have f := a i 2 j 2
  have A := e i j (fun h => hi (congrArg Prod.fst h))
  have B := e i 2 (fun h => hi (congrArg Prod.fst h))
  have C := e 2 j (fun h => hj (congrArg Prod.snd h))
  rw [←A,←B,←C] at f
  dsimp only
  linear_combination -f

theorem min_side_scale {g : Grid ℤ} (hg : g∈candidates) (i j : Fin 3) :
    max (rowBand g i) (colBand g j)*min (P g i j) (Q g i j)=scale g i j := by
  obtain ⟨p,q⟩ := side_factorization hg i j
  have e := (WholeSquareNineCornerCharts.scale_overlap hg.1 hg.2 i j).2
  rw [p,q,←e]
  rcases le_total (rowBand g i) (colBand g j) with h|h
  · rw [max_eq_right h,min_eq_left (Nat.mul_le_mul_right _ h)]
    ring
  · rw [max_eq_left h,min_eq_right (Nat.mul_le_mul_right _ h)]
    ring

private theorem scale_content (g : Grid ℤ) (i j : Fin 3) :
    (scale g i j:ℤ)=(rectangle g i j).content := by
  simp [scale,rectangle,WholeSquareLocalGapContent.box,Corners.content,Int.gcd,Nat.gcd_assoc]

private theorem raw_weight_bound {r : Corners} (ord : Ordered r) (add : r.additive) :
    r.d<2*r.content*chartWeight r := by
  let L := WholeSquareParallelStepHeight.content r.a r.b r.c r.d
  have div : L∣r.content := by
    obtain ⟨a,b,c,d⟩ := WholeSquareParallelStepHeight.dvd_content_iff.mp
      (show L ∣ WholeSquareParallelStepHeight.content r.a r.b r.c r.d from dvd_refl _)
    exact Int.dvd_coe_gcd (Int.dvd_coe_gcd a b) (Int.dvd_coe_gcd c d)
  have f := WholeSquareParallelStepHeight.rectangle_bound ord.1 ord.2.1 ord.2.2.1 ord.2.2.2.1 add
  have pos := mixed_difference_pos _ _ _ _ ord.1 ord.2.1 ord.2.2.1 add
  obtain ⟨⟨a,b⟩,⟨h,_⟩,_⟩ := weight_retains_ratio ord pos
  have wp : 0≤chartWeight r := (show (0:ℤ)≤1 by decide).trans (h.1.trans h.2)
  have cmp := Int.le_of_dvd (Corners.content_pos ord.1) div
  exact f.trans_le (mul_le_mul_of_nonneg_right (by linarith only [cmp]) wp)

open WholeSquareOuterSlopeAllCharts (peak coverFactor cover)

private theorem eq_peak (g : Grid ℤ) (i j : Fin 3) : (rectangle g i j).d=peak g i j := by
  have h (k : Fin 3) :
      WholeSquareNineCornerCharts.right k=WholeSquareOuterSlopeSignedGrid.lastIndex k := by
    fin_cases k <;> decide
  simp [rectangle,WholeSquareLocalGapContent.box,peak,h]

/-- Every crossing pair carries the actual common-corner quotient. This
includes pairs with different maxima and pairs missing the largest root. -/
theorem crossing_product {g : Grid ℤ} (hg : g∈candidates)
    {i j k l u v : Fin 3} (ik : i≠k) (jl : j≠l) (ui : u≠i) (uk : u≠k)
    (vj : v≠j) (vl : v≠l) :
    ∃ q : ℤ, 0<q ∧ g u v=(scale g i j:ℤ)*(scale g k l:ℤ)*q ∧
      g 2 2*q < 4*coverFactor i j k l*chartWeight (rectangle g i j)*chartWeight (rectangle g k l) := by
  let r := rectangle g i j
  let t := rectangle g k l
  let A : ℤ := scale g i j
  let B : ℤ := scale g k l
  let F := coverFactor i j k l
  let w := g u v
  have fp : 0<F := by dsimp [F,coverFactor]; split <;> norm_num
  have abp : 0<A*B := by
    dsimp [A,B]
    exact_mod_cast Nat.mul_pos (WholeSquareNineCornerCharts.scale_pos hg.1 i j)
      (WholeSquareNineCornerCharts.scale_pos hg.1 k l)
  have co := WholeSquareNineCornerCharts.crossing hg.1 hg.2 ik jl
  have d1 := (WholeSquareNineCornerCharts.scale_dvd_iff g i j _).mp (dvd_refl _) u v ui vj
  have d2 := (WholeSquareNineCornerCharts.scale_dvd_iff g k l _).mp (dvd_refl _) u v uk vl
  have dn := co.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp d1) (Int.ofNat_dvd_left.mp d2)
  have di : A*B∣w := by simpa [A,B,w] using (Int.ofNat_dvd_left.mpr dn)
  obtain ⟨q,eq⟩ := di
  have wp : 0<w := hg.1.2.1 u v
  have qp := pos_of_mul_pos_right (eq ▸ wp) abp.le
  refine ⟨q,qp,eq,?_⟩
  have we (i j : Fin 3) (a : u≠i) (b : v≠j) : w≤peak g i j :=
    ((hg.1.2.2.1 u).monotone (WholeSquareOuterSlopeSignedGrid.le_lastIndex b)).trans
      ((hg.1.2.2.2.1 (WholeSquareOuterSlopeSignedGrid.lastIndex j)).monotone
        (WholeSquareOuterSlopeSignedGrid.le_lastIndex a))
  have wr : w≤r.d := (we i j ui vj).trans_eq (eq_peak g i j).symm
  have wt : w≤t.d := (we k l uk vl).trans_eq (eq_peak g k l).symm
  have top : g 2 2≤F*max r.d t.d := by
    dsimp [r,t,F]
    simpa only [eq_peak] using cover hg.1 ik jl
  have lower : g 2 2*w≤F*(r.d*t.d) := by
    have le := mul_le_mul top (le_min wr wt) wp.le ((hg.1.2.1 2 2).le.trans top)
    have mm : max r.d t.d * min r.d t.d=r.d*t.d := by
      rcases le_total r.d t.d with p|p
      · rw [max_eq_right p,min_eq_left p,mul_comm]
      · rw [max_eq_left p,min_eq_right p]
    rwa [mul_assoc,mm] at le
  have cr := grid_rectangle hg.1 i j
  have ct := grid_rectangle hg.1 k l
  have br : r.d<2*A*chartWeight r := by simpa only [A,r,scale_content] using raw_weight_bound cr.1 cr.2
  have bt : t.d<2*B*chartWeight t := by simpa only [B,t,scale_content] using raw_weight_bound ct.1 ct.2
  have strict := (mul_lt_mul_of_pos_right br (wp.trans_le wt)).trans
    (mul_lt_mul_of_pos_left bt ((wp.trans_le wr).trans br))
  apply (mul_lt_mul_iff_right₀ abp).mp
  calc
    (A*B)*(g 2 2*q)=g 2 2*w := by rw [eq]; ring
    _ ≤ F*(r.d*t.d) := lower
    _ < F*((2*A*chartWeight r)*(2*B*chartWeight t)) := mul_lt_mul_of_pos_left strict fp
    _ = (A*B)*(4*F*chartWeight r*chartWeight t) := by ring

/-- All first horizontal and vertical increments in the nine charts avoid
the southeast corner, including in the four rectangles containing it. -/
theorem ratios_ignore_ninth {g h : Grid ℤ}
    (same : ∀ i j, (i,j)≠(2,2) → g i j=h i j) (i j : Fin 3) :
    gapRatio (rectangle g i j)=gapRatio (rectangle h i j) := by
  let x := WholeSquareNineCornerCharts.left i
  let y := WholeSquareNineCornerCharts.left j
  let z := WholeSquareNineCornerCharts.right i
  let w := WholeSquareNineCornerCharts.right j
  have l (k : Fin 3) : WholeSquareNineCornerCharts.left k≠2 := by fin_cases k <;> decide
  change (((g x w-g x y:ℤ):ℚ)/(g z y-g x y:ℤ)) =
    (((h x w-h x y:ℤ):ℚ)/(h z y-h x y:ℤ))
  rw [same x w (fun e => l i (congrArg Prod.fst e)),
    same x y (fun e => l i (congrArg Prod.fst e)),
    same z y (fun e => l j (congrArg Prod.snd e))]

/-- Escape of the eight non-reference ratios plus the two reference
denominators obstructs both adaptive caps on the same perimeter model. -/
theorem simultaneous_escape {g : Grid ℤ} {B : ℤ}
    (orders : ∀ i j, Ordered (rectangle g i j))
    (mixed : ∀ i j, 0<(rectangle g i j).mixed)
    (escaped : ∀ i j, (i,j)≠(2,2) → gapRatio (rectangle g i j)∉ratioBox B)
    (base : B < (min (P g 2 2) (Q g 2 2):ℕ)) :
    (∀ i j, B<width (rectangle g i j) ∨ B<(min (P g i j) (Q g i j):ℕ)) ∧
    ∀ i j k l : Fin 3, (i,j)≠(k,l) →
      B<chartWeight (rectangle g i j)*chartWeight (rectangle g k l) := by
  have outside (i j : Fin 3) (ne : (i,j)≠(2,2)) :=
    ratio_escape (orders i j) (mixed i j) (escaped i j ne)
  have pos (i j : Fin 3) : 1≤chartWeight (rectangle g i j) := by
    obtain ⟨⟨a,b⟩,⟨p,_⟩,_⟩ := weight_retains_ratio (orders i j) (mixed i j)
    exact p.1.trans p.2
  constructor
  · intro i j
    by_cases h : (i,j)=(2,2)
    · obtain ⟨ei,ej⟩ := Prod.mk.inj h
      rw [ei,ej]
      exact Or.inr base
    · exact Or.inl (outside i j h).1
  · intro i j k l ne
    by_cases a : (i,j)=(2,2)
    · have b : (k,l)≠(2,2) := fun b => ne (a.trans b.symm)
      exact (outside k l b).2.trans_le (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (pos i j)
          ((show (0:ℤ)≤1 by decide).trans (pos k l)))
    · exact (outside i j a).2.trans_le (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (pos k l)
          ((show (0:ℤ)≤1 by decide).trans (pos i j)))

open WholeSquareNineCornerCharts (left right normalized)

theorem normalized_ratio (g : Grid ℤ) (i j k l : Fin 3)
    (sn : (scale g k l:ℚ)≠0) :
    gapRatio (rectangle g i j) =
      (normalized g k l (left i) (right j)-normalized g k l (left i) (left j)) /
      (normalized g k l (right i) (left j)-normalized g k l (left i) (left j)) := by
  simp only [normalized,rectangle,WholeSquareLocalGapContent.box,gapRatio,Int.cast_sub,
    ←sub_div,div_div_div_cancel_right₀ sn]

private theorem affine_back {x q : ℚ} {a D : ℤ}
    (e : q=(x-(a:ℚ))/(D:ℚ)) (dn : D≠0) : x=(a:ℚ)+(D:ℚ)*q := by
  have h : (D:ℚ)≠0 := by exact_mod_cast dn
  rw [e,mul_comm (D:ℚ),div_mul_cancel₀ _ h]
  ring

/-- At four panels adjacent to any fixed primitive base, an integral gap
keeps the denominator of the moving point in the gap ratio. -/
theorem four_side_ratios {g : Grid ℤ} {B a₀ b₀ c₀ d₀ : ℤ}
    (sn : (scale g 2 2:ℚ)≠0) (ord : Ordered ⟨a₀,b₀,c₀,d₀⟩)
    (a : normalized g 2 2 0 0=a₀) (b : normalized g 2 2 0 1=b₀)
    (c : normalized g 2 2 1 0=c₀) (d : normalized g 2 2 1 1=d₀)
    (x : B < ((normalized g 2 2 2 0).den:ℤ))
    (u : B < ((normalized g 2 2 0 2).den:ℤ))
    {i j : Fin 3} (panel : i=2 ∨ j=2) (ne : (i,j)≠(2,2)) :
    gapRatio (rectangle g i j)∉ratioBox B := by
  let X := normalized g 2 2 2 0
  let U := normalized g 2 2 0 2
  intro small
  rcases panel with rfl|rfl
  · fin_cases j
    · have eq := normalized_ratio g 2 0 2 2 sn
      change gapRatio (rectangle g 2 0)=(U-normalized g 2 2 0 1)/
        (normalized g 2 2 1 1-normalized g 2 2 0 1) at eq
      rw [b,d] at eq
      have ex := affine_back (a:=b₀) (D:=d₀-b₀) (by simpa only [Int.cast_sub] using eq)
        (sub_ne_zero.mpr ord.2.2.2.1.ne')
      exact u.not_ge (affine_den_cap small ex)
    · have eq := normalized_ratio g 2 1 2 2 sn
      change gapRatio (rectangle g 2 1)=(U-normalized g 2 2 0 0)/
        (normalized g 2 2 1 0-normalized g 2 2 0 0) at eq
      rw [a,c] at eq
      have ex := affine_back (a:=a₀) (D:=c₀-a₀) (by simpa only [Int.cast_sub] using eq)
        (sub_ne_zero.mpr ord.2.2.1.ne')
      exact u.not_ge (affine_den_cap small ex)
    · exact ne rfl
  · fin_cases i
    · have eq := normalized_ratio g 0 2 2 2 sn
      change gapRatio (rectangle g 0 2)=
        (normalized g 2 2 1 1-normalized g 2 2 1 0)/(X-normalized g 2 2 1 0) at eq
      rw [c,d] at eq
      have ei : (gapRatio (rectangle g 0 2))⁻¹=(X-(c₀:ℚ))/((d₀-c₀:ℤ):ℚ) := by
        rw [eq,inv_div,Int.cast_sub]
      have ex := affine_back ei (sub_ne_zero.mpr ord.2.2.2.2.1.ne')
      exact x.not_ge (affine_den_cap (inverse_ratio_box small) ex)
    · have eq := normalized_ratio g 1 2 2 2 sn
      change gapRatio (rectangle g 1 2)=
        (normalized g 2 2 0 1-normalized g 2 2 0 0)/(X-normalized g 2 2 0 0) at eq
      rw [a,b] at eq
      have ei : (gapRatio (rectangle g 1 2))⁻¹=(X-(a₀:ℚ))/((b₀-a₀:ℤ):ℚ) := by
        rw [eq,inv_div,Int.cast_sub]
      have ex := affine_back ei (sub_ne_zero.mpr ord.2.1.ne')
      exact x.not_ge (affine_den_cap (inverse_ratio_box small) ex)
    · exact ne rfl

/-- On the base-normalized eight-root model only the four ratios of
disjoint moving gaps need to be kept outside the finite menu. -/
theorem fixed_base_escape {g : Grid ℤ} {B a₀ b₀ c₀ d₀ : ℤ}
    (sn : (scale g 2 2:ℚ)≠0) (ord : Ordered ⟨a₀,b₀,c₀,d₀⟩)
    (a : normalized g 2 2 0 0=a₀) (b : normalized g 2 2 0 1=b₀)
    (c : normalized g 2 2 1 0=c₀) (d : normalized g 2 2 1 1=d₀)
    (orders : ∀ i j, Ordered (rectangle g i j))
    (mixed : ∀ i j, 0<(rectangle g i j).mixed)
    (x : B < (P g 2 2:ℤ)) (u : B < (Q g 2 2:ℤ))
    (escaped : ∀ i j : Fin 3, i≠2 → j≠2 → gapRatio (rectangle g i j)∉ratioBox B) :
    (∀ i j, B<width (rectangle g i j) ∨ B<(min (P g i j) (Q g i j):ℕ)) ∧
    ∀ i j k l : Fin 3, (i,j)≠(k,l) →
      B<chartWeight (rectangle g i j)*chartWeight (rectangle g k l) := by
  apply simultaneous_escape orders mixed
  · intro i j ne
    by_cases h : i=2 ∨ j=2
    · exact four_side_ratios sn ord a b c d x u h ne
    · exact escaped i j (fun z => h (Or.inl z)) (fun z => h (Or.inr z))
  · rcases le_total (P g 2 2) (Q g 2 2) with h|h
    · simpa only [min_eq_left h] using x
    · simpa only [min_eq_right h] using u

#print axioms normalized_ratio
#print axioms four_side_ratios
#print axioms fixed_base_escape

theorem weight_le_width_sq {r : Corners} (ord : Ordered r) :
    chartWeight r≤(width r)^2 := by
  let G := differences r
  have gp : 0<G := by
    unfold G differences
    exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (sub_ne_zero.mpr ord.2.1.ne')
  have da : G∣r.b-r.a := Int.gcd_dvd_left ..
  have db : G∣r.c-r.a := (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_left ..)
  have dc : G∣r.d-r.a := (Int.gcd_dvd_right ..).trans (Int.gcd_dvd_right ..)
  have W : G*width r=r.d-r.a := Int.mul_ediv_cancel' dc
  have split {a b : ℤ} (pos : 0<a) (cap : a≤r.d-r.a) (d1 : G∣a) (d2 : G∣b) :
      0≤numerator a b ∧ numerator a b≤width r := by
    have ep : 0<stepGcd a b := by unfold stepGcd; exact_mod_cast Int.gcd_pos_of_ne_zero_left b pos.ne'
    have gdiv : G∣stepGcd a b := Int.dvd_coe_gcd d1 d2
    have m := Int.le_of_dvd ep gdiv
    have al : stepGcd a b*numerator a b=a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
    have p : 0<stepGcd a b*numerator a b := by rw [al]; exact pos
    have np : 0≤numerator a b := (pos_of_mul_pos_right p ep.le).le
    refine ⟨np,(mul_le_mul_iff_right₀ gp).mp ?_⟩
    rw [W]
    exact (mul_le_mul_of_nonneg_right m np).trans (al.le.trans cap)
  have v1 : G∣r.d-r.c := by simpa using dvd_sub dc db
  have v2 : G∣r.d-r.b := by simpa using dvd_sub dc da
  have a := split (sub_pos.mpr ord.2.1) (sub_le_sub_right ord.2.2.2.1.le _) da v1
  have b := split (sub_pos.mpr ord.2.2.1) (sub_le_sub_right ord.2.2.2.2.1.le _) db v2
  simpa only [chartWeight,weight,pow_two] using mul_le_mul a.2 b.2 b.1 (a.1.trans a.2)

#print axioms weight_le_width_sq

#print axioms min_side_scale
#print axioms crossing_product
#print axioms ratios_ignore_ninth
#print axioms simultaneous_escape
#print axioms finite_ratio_box
#print axioms inverse_ratio_box
#print axioms affine_den_cap
#print axioms width_retains_ratio
#print axioms weight_retains_ratio
#print axioms ratio_escape
#print axioms side_factorization
#print axioms same_band_denominator
#print axioms crossing_denominators
#print axioms ninth_residual
end OMA.SemiMagicCubes.WholeSquareAdaptiveRectangle
