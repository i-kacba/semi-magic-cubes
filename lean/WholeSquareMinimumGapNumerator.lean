import WholeSquareCrossNormNumerator
import WholeSquareIsolatedStepCredit
import WholeSquareMixedResidualHeight
import WholeSquareCriticalGapPolynomial

/-! Retaining a distinguished small gap in the crossed norm height bound. -/
namespace OMA.SemiMagicCubes.WholeSquareMinimumGapNumerator

open ResearchClaims WholeSquareQuarticNumerator WholeSquareNumeratorNormMedian
open WholeSquareMixedResidualHeight (minGap minGap_pos minGap_axial)
open WholeSquareCrossNormHeight (crossNorms cross_norms_lower all_norms_upper)
open scoped BigOperators

abbrev H := minGap
abbrev Z (g : Grid ℤ) := g 2 2
abbrev Δ := SixGaps.gapProduct
abbrev N (g : Grid ℤ) := numerator g 1

def cancellation (g : Grid ℤ) : ℤ := Int.gcd ((Δ g)^2) (weight g)

def CrossBudget (g : Grid ℤ) : Prop := (N g)^8*(crossNorms g)^2 ≤ (allNorms g)^7

theorem cancellation_balance (g : Grid ℤ) : N g*cancellation g=(Δ g)^2 := by
  unfold N numerator WholeSquareGapRemainder.remainder cancellation
  rw [one_mul]
  exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

private theorem trans_min (g : Grid ℤ) : H (SixGaps.transpose g)=H g := by
  unfold H minGap
  rw [show SixGaps.transpose (SixGaps.transpose g)=g by rfl,min_comm]

private theorem trans_Δ (g : Grid ℤ) : Δ (SixGaps.transpose g)=Δ g := mul_comm _ _

private theorem adj (g : Grid ℤ) (i : Fin 3) (e : i≠1) :
    H g ≤ SixGaps.gap g i ∧ H g ≤ SixGaps.gap (SixGaps.transpose g) i := by
  have v : H g ≤ min (SixGaps.gap g 0) (SixGaps.gap g 2) := min_le_left _ _
  have h : H g ≤ min (SixGaps.gap (SixGaps.transpose g) 0)
      (SixGaps.gap (SixGaps.transpose g) 2) := min_le_right _ _
  fin_cases i
  · exact ⟨v.trans (min_le_left _ _),h.trans (min_le_left _ _)⟩
  · exact (e rfl).elim
  · exact ⟨v.trans (min_le_right _ _),h.trans (min_le_right _ _)⟩

theorem product_floor {g : Grid ℤ} (hg : SortedRootGrid g) : 4*(H g)^6≤Δ g :=
  WholeSquareUniformGap.product_floor (minGap_pos hg) (adj g)

private theorem measured {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) :
    g 1 j^3-g 0 j^3=SixGaps.gap g 0 ∧ g 2 j^3-g 1 j^3=SixGaps.gap g 2 := by
  constructor
  · change g 1 j^3-g 0 j^3=g 1 0^3-g 0 0^3
    linarith only [AxialSearch.rectangle hg 0 1 0 j]
  · change g 2 j^3-g 1 j^3=g 2 0^3-g 1 0^3
    linarith only [AxialSearch.rectangle hg 1 2 0 j]

theorem early_axis {g : Grid ℤ} (hg : SortedRootGrid g) (small : 2*H g≤(Z g)^2) :
    H g=SixGaps.gap g 0 ∨ H g=SixGaps.gap (SixGaps.transpose g) 0 := by
  have last : (Z g)^2<SixGaps.gap g 2 := by
    rw [←(measured hg 2).2]
    exact AxialSearch.square_lt_cube_gap (hg.2.1 1 2) (hg.2.2.2.1 2 (by decide))
  have far : (Z g)^2<SixGaps.gap (SixGaps.transpose g) 2 := by
    rw [←(measured (g:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) 2).2]
    exact AxialSearch.square_lt_cube_gap (hg.2.1 2 1) (hg.2.2.1 2 (by decide))
  have hp : 0<H g := minGap_pos hg
  have lv : H g<SixGaps.gap g 2 := by omega
  have lh : H g<SixGaps.gap (SixGaps.transpose g) 2 := by omega
  unfold H minGap at lv lh ⊢
  rcases min_choice (min (SixGaps.gap g 0) (SixGaps.gap g 2))
      (min (SixGaps.gap (SixGaps.transpose g) 0) (SixGaps.gap (SixGaps.transpose g) 2)) with l|r
  · rcases min_choice (SixGaps.gap g 0) (SixGaps.gap g 2) with a|b
    · exact Or.inl (l.trans a)
    · exact (lv.ne (l.trans b)).elim
  · rcases min_choice (SixGaps.gap (SixGaps.transpose g) 0) (SixGaps.gap (SixGaps.transpose g) 2) with a|b
    · exact Or.inr (r.trans a)
    · exact (lh.ne (r.trans b)).elim

private theorem short_rows {g : Grid ℤ} (hg : SortedRootGrid g) (axis : H g=SixGaps.gap g 0)
    (i j : Fin 3) (hi : i≠2) : g i j^2≤H g := by
  have p := AxialSearch.square_lt_cube_gap (hg.2.1 0 j) (hg.2.2.2.1 j (by decide : (0:Fin 3)<1))
  rw [(measured hg j).1,←axis] at p
  have le : g i j≤g 1 j := (hg.2.2.2.1 j).monotone (by omega)
  exact (pow_le_pow_left₀ (hg.2.1 i j).le le 2).trans p.le

private theorem norm_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<allNorms g := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) :
      0 < ∏ i : Fin 3, ∏ j : Fin 3, (WholeSquarePhasePartition.q f i j:ℤ) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Int.natCast_pos.mpr (Nat.pos_of_ne_zero (WholeSquarePhasePartition.pair_nz hf i j).2)
  exact mul_pos (axis hg) (axis (AxialSearch.transpose_grid hg))

theorem shape_cap {g : Grid ℤ} (hg : SortedRootGrid g) {a : ℤ} (an : 0 ≤ a)
    (budget : a * (crossNorms g)^2 ≤ (allNorms g)^7) :
    a ≤ 3^126 * ∏ i : Fin 3, ∏ j : Fin 3, g i j^(6*(i.val+j.val)+8*i.val*j.val) := by
  let W := ∏ i : Fin 3, ∏ j : Fin 3, g i j^(6*(i.val+j.val)+8*i.val*j.val)
  let U := ∏ i : Fin 3, ∏ j : Fin 3, g i j^(2*(i.val+j.val))
  let P := ∏ i : Fin 3, ∏ j : Fin 3, g i j^(4*(i.val+j.val-i.val*j.val))
  have q : allNorms g ≤ 3^18*U := all_norms_upper hg
  have p : P≤crossNorms g := cross_norms_lower hg
  have pp : 0<P := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => pow_pos (hg.2.1 i j) _
  change a≤3^126*W
  apply le_of_mul_le_mul_right _ (pow_pos pp 2)
  calc
    _ ≤ a*(crossNorms g)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pp.le p 2) an
    _ ≤ (allNorms g)^7 := budget
    _ ≤ (3^18*U)^7 := pow_le_pow_left₀ (norm_pos hg).le q 7
    _ = _ := by unfold U W P; simp only [Fin.prod_univ_three]; norm_num; ring

private theorem height_shape_rows {g : Grid ℤ}
    (p : ∀ i j, 0<g i j) (top : ∀ i j, g i j≤Z g)
    (short : ∀ i j, i≠2 → g i j^2≤H g) :
    (∏ i : Fin 3, ∏ j : Fin 3, g i j^(6*(i.val+j.val)+8*i.val*j.val)) ≤
      (H g)^39*(Z g)^102 := by
  have hp : 0≤H g := (sq_nonneg _).trans (short 0 0 (by decide))
  have zp : 0≤Z g := (p 2 2).le
  have capSq (i j : Fin 3) (ne : i≠2) (n : ℕ) :
      (g i j)^(2*n)≤(H g)^n := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (short i j ne) n
  have cap (j : Fin 3) (n : ℕ) : g 2 j^n≤(Z g)^n :=
    pow_le_pow_left₀ (p 2 j).le (top 2 j) n
  have small : (g 0 1)^6*(g 0 2)^12*((g 1 0)^6*(g 1 1)^20*(g 1 2)^34) ≤
      (H g)^3*(H g)^6*((H g)^3*(H g)^10*(H g)^17) := by
    have a := mul_le_mul (capSq 0 1 (by decide) 3) (capSq 0 2 (by decide) 6)
      (pow_nonneg (p 0 2).le _) (pow_nonneg hp _)
    have b := mul_le_mul (capSq 1 0 (by decide) 3) (capSq 1 1 (by decide) 10)
      (pow_nonneg (p 1 1).le _) (pow_nonneg hp _)
    have c := mul_le_mul b (capSq 1 2 (by decide) 17)
      (pow_nonneg (p 1 2).le _) (by positivity)
    exact mul_le_mul a c (by positivity) (by positivity)
  have far : (g 2 0)^12*(g 2 1)^34*(g 2 2)^56≤(Z g)^12*(Z g)^34*(Z g)^56 := by
    exact mul_le_mul (mul_le_mul (cap 0 12) (cap 1 34) (pow_nonneg (p 2 1).le _) (pow_nonneg zp _))
      (cap 2 56) (pow_nonneg (p 2 2).le _) (by positivity)
  calc
    _ = (g 0 1)^6*(g 0 2)^12*((g 1 0)^6*(g 1 1)^20*(g 1 2)^34)*
        ((g 2 0)^12*(g 2 1)^34*(g 2 2)^56) := by
      simp only [Fin.prod_univ_three]; norm_num
    _ ≤ _ := by
      have e := mul_le_mul small far
        (mul_nonneg (mul_nonneg (pow_nonneg (p 2 0).le _) (pow_nonneg (p 2 1).le _))
          (pow_nonneg (p 2 2).le _)) (by positivity)
      exact e.trans_eq (by ring)

private theorem near_cap_of_budget {g : Grid ℤ} (hg : SortedRootGrid g) (small : 2*H g≤(Z g)^2)
    {a : ℤ} (an : 0 ≤ a) (budget : a * (crossNorms g)^2 ≤ (allNorms g)^7) : a≤3^126*(H g)^39*(Z g)^102 := by
  have top (i j : Fin 3) : g i j≤Z g :=
    ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))
  have e := shape_cap hg an budget
  have cap := early_axis hg small
  rcases cap with r|c
  · have h := height_shape_rows hg.2.1 top (short_rows hg r)
    exact e.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by decide))
  · let f := SixGaps.transpose g
    have hf := AxialSearch.transpose_grid hg
    have r : H f=SixGaps.gap f 0 := (trans_min g).trans c
    have h := height_shape_rows (g:=f) hf.2.1 (fun i j => top j i) (short_rows hf r)
    have tr : (∏ i : Fin 3, ∏ j : Fin 3, f i j^(6*(i.val+j.val)+8*i.val*j.val)) =
        ∏ i : Fin 3, ∏ j : Fin 3, g i j^(6*(i.val+j.val)+8*i.val*j.val) := by
      unfold f SixGaps.transpose
      simp only [Fin.prod_univ_three]; norm_num; ring
    rw [tr,show H f=H g from trans_min g] at h
    exact e.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by decide))

theorem near_cap {g : Grid ℤ} (hg : SortedRootGrid g) (small : 2*H g≤(Z g)^2)
    (budget : CrossBudget g) : (N g)^8≤3^126*(H g)^39*(Z g)^102 :=
  near_cap_of_budget hg small (by positivity) budget

def retainedWeight (g : Grid ℤ) := (cancelled g 1)^6 * medianQuotient g

theorem crossBudget {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    CrossBudget g :=
  Int.le_of_dvd (pow_pos (norm_pos hg) 7) (WholeSquareCrossNormHeight.whole_divisibility hg prim)

private theorem retainedWeight_nonneg (g : Grid ℤ) : 0 ≤ retainedWeight g := by
  have mn : 0 ≤ medianQuotient g :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => Int.natCast_nonneg _)
      (Finset.prod_nonneg fun _ _ => Int.natCast_nonneg _)
  unfold retainedWeight
  positivity

theorem near_weighted_cap {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (small : 2*H g≤(Z g)^2) : (N g)^8*retainedWeight g≤3^126*(H g)^39*(Z g)^102 := by
  apply near_cap_of_budget hg small (mul_nonneg (by positivity) (retainedWeight_nonneg g))
  rw [retainedWeight, ←mul_assoc ((N g)^8)]
  exact Int.le_of_dvd (pow_pos (norm_pos hg) 7) (WholeSquareCrossNormHeight.weighted_whole_divisibility hg prim)

private theorem near_floors_rows {g : Grid ℤ} (hg : SortedRootGrid g)
    (small : 2*H g≤(Z g)^2) (axis : H g=SixGaps.gap g 0) :
    (H g)^4*(Z g)^6≤4*Δ g ∧ H g*(Z g)^12≤256*Δ g := by
  let z := Z g
  let h := H g
  let v := SixGaps.gap g 1
  let b := SixGaps.gap g 2
  let r := SixGaps.gap (SixGaps.transpose g) 0
  let t := SixGaps.gap (SixGaps.transpose g) 2
  let U := r*(r+t)*t
  have zp : 0<z := hg.2.1 2 2
  have hp : 0<h := minGap_pos hg
  have vh : v=h+b := by
    change SixGaps.gap g 1 = H g + SixGaps.gap g 2
    rw [axis]
    change g 2 0^3-g 0 0^3=(g 1 0^3-g 0 0^3)+(g 2 0^3-g 1 0^3)
    ring
  have bh : h≤b := (adj g 2 (by decide)).1
  have rh : h≤r := (adj g 0 (by decide)).2
  have th : h≤t := (adj g 2 (by decide)).2
  have rp : 0<r := hp.trans_le rh
  have tp : 0<t := hp.trans_le th
  have bp : 0<b := hp.trans_le bh
  have vp : 0<v := (ResidualGapProduct.gap_pos hg 1).1
  have g12 : g 1 2≤z := (hg.2.2.2.1 2).monotone (by decide)
  have half : 2*g 1 2^3≤z^3 := by
    have h1 := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (short_rows hg axis 1 2 (by decide)) (by decide : (0:ℤ)≤2)).trans small)
      (hg.2.1 1 2).le
    have h2 := mul_le_mul_of_nonneg_left g12 (sq_nonneg z)
    nlinarith only [h1,h2]
  have vlarge : z^3≤2*v := by
    dsimp [z,v]
    have p := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
    have a := p.monotone ((hg.2.2.2.1 0).monotone (by decide : (0:Fin 3)≤1))
    have e := AxialSearch.rectangle hg 1 2 0 2
    change 2*g 1 2^3≤g 2 2^3 at half
    change g 2 2^3 ≤ 2*(g 2 0^3-g 0 0^3)
    linarith only [e,a,half]
  have blarge : z^3≤4*b := by linarith only [vlarge,vh,bh]
  have vl : z^6≤8*v*b := by
    have e := mul_le_mul vlarge blarge (pow_nonneg zp.le 3) (by positivity : 0≤2*v)
    nlinarith only [e]
  have U1 : 2*h^3≤U := by
    have rt : 2*h≤r+t := by linarith
    have e := mul_le_mul (mul_le_mul rh rt (by positivity) rp.le) th hp.le (by positivity)
    dsimp [U]
    nlinarith only [e]
  have far0 : z≤2*g 2 0 := by
    apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).le_iff_le.mp
    have e := AxialSearch.rectangle hg 1 2 0 2
    have l : z^3 ≤ 2*g 2 0^3 := by
      linarith only [e,half,pow_pos (hg.2.1 1 0) 3]
    nlinarith only [l,pow_nonneg (hg.2.1 2 0).le 3]
  have far1 : z≤2*g 2 1 := far0.trans (mul_le_mul_of_nonneg_left
    ((hg.2.2.1 2).monotone (by decide : (0:Fin 3)≤1)) (by decide))
  have rl : z^2≤4*r := by
    change z^2≤4*SixGaps.gap (SixGaps.transpose g) 0
    rw [←(measured (g:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) 2).1]
    have p := AxialSearch.square_lt_cube_gap (hg.2.1 2 0) (hg.2.2.1 2 (by decide : (0:Fin 3)<1))
    have b := pow_le_pow_left₀ zp.le far1 2
    change _ ≤ 4*(g 2 1^3-g 2 0^3)
    nlinarith only [b,p]
  have tl : z^2≤4*t := by
    change z^2≤4*SixGaps.gap (SixGaps.transpose g) 2
    rw [←(measured (g:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) 2).2]
    have p := AxialSearch.square_lt_cube_gap (hg.2.1 2 1) (hg.2.2.1 2 (by decide : (1:Fin 3)<2))
    change z^2<g 2 2^3-g 2 1^3 at p
    change _ ≤ 4*(g 2 2^3-g 2 1^3)
    nlinarith only [p,sq_nonneg z]
  have U2 : z^6≤32*U := by
    have rt : z^2≤2*(r+t) := by linarith
    have e := mul_le_mul (mul_le_mul rl rt (sq_nonneg z) (by positivity)) tl
      (sq_nonneg z) (by positivity)
    dsimp [U]
    nlinarith only [e]
  have fact : Δ g=(h*v*b)*U := by
    unfold Δ SixGaps.gapProduct
    simp only [Fin.prod_univ_three]
    have tr : SixGaps.gap (SixGaps.transpose g) 1=r+t := by
      change g 0 2^3-g 0 0^3=(g 0 1^3-g 0 0^3)+(g 0 2^3-g 0 1^3)
      ring
    rw [←axis,tr]
  rw [fact]
  constructor
  · have e := mul_le_mul vl U1 (by positivity : 0≤2*h^3) (by positivity : 0≤8*v*b)
    have ee := mul_le_mul_of_nonneg_right e hp.le
    nlinarith only [ee]
  · have e := mul_le_mul vl U2 (pow_nonneg zp.le 6) (by positivity : 0≤8*v*b)
    have ee := mul_le_mul_of_nonneg_right e hp.le
    nlinarith only [ee]

theorem near_floors {g : Grid ℤ} (hg : SortedRootGrid g) (small : 2*H g≤(Z g)^2) :
    (H g)^4*(Z g)^6≤4*Δ g ∧ H g*(Z g)^12≤256*Δ g := by
  rcases early_axis hg small with r|c
  · exact near_floors_rows hg small r
  · let f := SixGaps.transpose g
    have sm : 2*H f≤(Z f)^2 := by rw [trans_min]; exact small
    have r : H f=SixGaps.gap f 0 := (trans_min g).trans c
    have e := near_floors_rows (g:=f) (AxialSearch.transpose_grid hg) sm r
    rw [trans_min,trans_Δ] at e
    exact e

private theorem product_cap_of_weight {g : Grid ℤ} {w B : ℤ} (cap : (N g)^8*w≤B) :
    (Δ g)^16*w≤B*(cancellation g)^8 := by
  calc
    _ = ((Δ g)^2)^8*w := by ring
    _ = ((N g)^8*w)*(cancellation g)^8 := by rw [←cancellation_balance,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cap (by positivity)

theorem product_cap {g : Grid ℤ} {B : ℤ} (cap : (N g)^8≤B) :
    (Δ g)^16≤B*(cancellation g)^8 := by
  simpa only [mul_one] using product_cap_of_weight (g:=g) (w:=1) (by rwa [mul_one])

private theorem near_upper_of_weight {g : Grid ℤ} (hg : SortedRootGrid g) (small : 2*H g≤(Z g)^2)
    {w : ℤ} (wn : 0≤w) (cap : (N g)^8*w≤3^126*(H g)^39*(Z g)^102) :
    (H g)^25*w≤4^16*3^126*(Z g)^6*(cancellation g)^8 := by
  let z := Z g
  let h := H g
  let b := cancellation g
  have zp : 0<z := hg.2.1 2 2
  have hp : 0<h := minGap_pos hg
  have mul := pow_pos hp 39
  apply le_of_mul_le_mul_right _ (mul_pos mul (pow_pos zp 96))
  calc
    _ = (h^4*z^6)^16*w := by ring
    _ ≤ (4*Δ g)^16*w := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hp.le 4) (pow_nonneg zp.le 6))
      (near_floors hg small).1 16) wn
    _ = 4^16*((Δ g)^16*w) := by rw [mul_pow]; ring
    _ ≤ 4^16*((3^126*h^39*z^102)*b^8) :=
      mul_le_mul_of_nonneg_left (product_cap_of_weight cap) (by decide)
    _ = _ := by ring

private theorem near_lower_of_weight {g : Grid ℤ} (hg : SortedRootGrid g) (small : 2*H g≤(Z g)^2)
    {w : ℤ} (wn : 0≤w) (cap : (N g)^8*w≤3^126*(H g)^39*(Z g)^102) :
    (Z g)^90*w≤256^16*3^126*(H g)^23*(cancellation g)^8 := by
  let z := Z g
  let h := H g
  let b := cancellation g
  have zp : 0<z := hg.2.1 2 2
  have hp : 0<h := minGap_pos hg
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos hp 16) (pow_pos zp 102))
  calc
    _ = (h*z^12)^16*w := by ring
    _ ≤ (256*Δ g)^16*w :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hp.le (pow_nonneg zp.le 12)) (near_floors hg small).2 16) wn
    _ = 256^16*((Δ g)^16*w) := by rw [mul_pow]; ring
    _ ≤ 256^16*((3^126*h^39*z^102)*b^8) :=
      mul_le_mul_of_nonneg_left (product_cap_of_weight cap) (by decide)
    _ = _ := by ring

theorem near_upper {g : Grid ℤ} (hg : SortedRootGrid g) (small : 2*H g≤(Z g)^2)
    (budget : CrossBudget g) : (H g)^25≤4^16*3^126*(Z g)^6*(cancellation g)^8 := by
  simpa only [mul_one] using near_upper_of_weight hg small (w:=1) (by decide)
    (by simpa only [mul_one] using near_cap hg small budget)

theorem near_lower_credit {g : Grid ℤ} (hg : SortedRootGrid g) (small : 2*H g≤(Z g)^2)
    (budget : CrossBudget g) : (Z g)^90≤256^16*3^126*(H g)^23*(cancellation g)^8 := by
  simpa only [mul_one] using near_lower_of_weight hg small (w:=1) (by decide)
    (by simpa only [mul_one] using near_cap hg small budget)

theorem near_weighted_thresholds {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (small : 2*H g≤(Z g)^2) :
    (H g)^25*retainedWeight g≤4^16*3^126*(Z g)^6*(cancellation g)^8 ∧
      (Z g)^90*retainedWeight g≤256^16*3^126*(H g)^23*(cancellation g)^8 := by
  have wn := retainedWeight_nonneg g
  exact ⟨near_upper_of_weight hg small wn (near_weighted_cap hg prim small),
    near_lower_of_weight hg small wn (near_weighted_cap hg prim small)⟩

theorem cancellation_coupling {g : Grid ℤ} (hg : SortedRootGrid g) :
    cancellation g*stepGcds g=WholeSquarePairContentHeight.rootSteps g*cancelled g 1 := by
  have pn : 0<N g := WholeSquareOmittedGapNumerator.remainder_pos
    (pow_pos (ResidualGapProduct.gapProduct_pos hg) 2)
  have e : N g*cancelled g 1=packet g := by
    have eq := WholeSquareNumeratorNormMedian.numerator_eq hg 1 (by decide)
    rw [one_pow] at eq
    unfold N cancelled
    rw [eq]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  apply mul_left_cancel₀ pn.ne'
  calc
    _ = (Δ g)^2*stepGcds g := by rw [←cancellation_balance]; ring
    _ = WholeSquarePairContentHeight.rootSteps g*packet g := full_step_balance hg
    _ = _ := by rw [←e]; ring

set_option exponentiation.threshold 512 in
theorem near_ratio {g : Grid ℤ} (hg : SortedRootGrid g) (small : 2*H g≤(Z g)^2)
    (budget : CrossBudget g) :
    ((H g)^3)^25≤4^48*3^378*(Z g)^18*(cancellation g)^24 ∧
      (Z g)^270≤256^48*3^378*((H g)^3)^23*(cancellation g)^24 := by
  constructor
  · have e := pow_le_pow_left₀ (pow_nonneg (minGap_pos hg).le 25) (near_upper hg small budget) 3
    calc
      _ = ((H g)^25)^3 := by ring
      _ ≤ _ := e
      _ = _ := by ring
  · have e := pow_le_pow_left₀ (pow_nonneg (hg.2.1 2 2).le 90) (near_lower_credit hg small budget) 3
    calc
      _ = ((Z g)^90)^3 := by ring
      _ ≤ _ := e
      _ = _ := by ring

set_option exponentiation.threshold 512 in
theorem near_threshold {g : Grid ℤ} (hg : SortedRootGrid g) (small : 2*H g≤(Z g)^2)
    (budget : CrossBudget g) :
    600^25*(Z g)^82 < 4^48*3^378*(cancellation g)^24 := by
  let z := Z g
  let h := H g
  have zp : 0<z := hg.2.1 2 2
  obtain ⟨x,y⟩ := WholeSquareSharpAxialGap.axial_bound hg (minGap_axial g)
  have low := pow_lt_pow_left₀ (y.trans x)
    (mul_nonneg (by decide : (0:ℤ)≤600) (pow_nonneg zp.le 4)) (by decide : 25≠0)
  apply lt_of_mul_lt_mul_right (a:=z^18) _ (pow_nonneg zp.le 18)
  calc
    _ = (600*z^4)^25 := by ring
    _ < (h^3)^25 := low
    _ ≤ 4^48*3^378*(Z g)^18*(cancellation g)^24 := (near_ratio hg small budget).1
    _ = _ := by ring

private theorem power_cutoff {z h B0 K L c : ℤ} (zp : 0<z) (hp : 0<h)
    (low : z^1421≤B0*h^1065) (upper : h^25≤K*z^6*c^8)
    (credit : c^1136≤L*z^3883) : z^5≤B0^10*K^426*L^3 := by
  have lo := pow_le_pow_left₀ (pow_nonneg zp.le 1421) low 10
  have up := pow_le_pow_left₀ (pow_nonneg hp.le 25) upper 426
  have cr := pow_le_pow_left₀ (by positivity : 0≤c^1136) credit 3
  have last : h^10650≤K^426*L^3*z^14205 := by
    calc
      _ = (h^25)^426 := by ring
      _ ≤ _ := up
      _ = (K^426*z^2556)*(c^1136)^3 := by ring
      _ ≤ (K^426*z^2556)*(L*z^3883)^3 := mul_le_mul_of_nonneg_left cr (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_right (a:=z^14205) _ (pow_pos zp 14205)
  calc
    _ = (z^1421)^10 := by ring
    _ ≤ _ := lo
    _ = B0^10*h^10650 := by ring
    _ ≤ B0^10*(K^426*L^3*z^14205) := mul_le_mul_of_nonneg_left last (by positivity)
    _ = _ := by ring

/-- The slightly supercritical power is enough, using the unconditional
power gap theorem for the very same distinguished gap. -/
theorem near_height {g : Grid ℤ} (hg : SortedRootGrid g) (small : 2*H g≤(Z g)^2)
    (budget : CrossBudget g) {L : ℤ}
    (credit : (cancellation g)^1136≤L*(Z g)^3883) :
    (Z g)^5 ≤ (WholeSquareCriticalGapPolynomial.coefficient*2^355)^10*
      (4^16*3^126)^426*L^3 :=
  power_cutoff (hg.2.1 2 2) (minGap_pos hg)
    (WholeSquareCriticalGapPolynomial.gap_power hg (minGap_axial g)) (near_upper hg small budget) credit

theorem near_uniform_credit {g : Grid ℤ} (hg : SortedRootGrid g) (small : 2*H g≤(Z g)^2)
    (budget : CrossBudget g) :
    2^23*(Z g)^44≤256^16*3^126*(cancellation g)^8 := by
  let z := Z g
  let h := H g
  let F : ℤ := 256^16*3^126*(cancellation g)^8
  have zp : 0<z := hg.2.1 2 2
  have hn : 0≤2*h := by exact mul_nonneg (by decide) (minGap_pos hg).le
  have t := pow_le_pow_left₀ hn small 23
  have u := mul_le_mul_of_nonneg_left (near_lower_credit hg small budget) (by decide : (0:ℤ)≤2^23)
  apply le_of_mul_le_mul_right (a:=z^46) _ (pow_pos zp 46)
  calc
    _ = 2^23*z^90 := by ring
    _ ≤ 2^23*(256^16*3^126*(H g)^23*(cancellation g)^8) := u
    _ = F*(2*h)^23 := by dsimp [F,h]; ring
    _ ≤ F*((Z g)^2)^23 := mul_le_mul_of_nonneg_left t (by dsimp [F]; positivity)
    _ = _ := by ring

theorem large_threshold {g : Grid ℤ} (hg : SortedRootGrid g) (large : (Z g)^2≤2*H g)
    (cap : (N g)^8≤3^126*(Z g)^180) :
    (Z g)^12≤16^16*3^126*(cancellation g)^8 := by
  let z := Z g
  let h := H g
  have zp : 0<z := hg.2.1 2 2
  have e : z^12≤16*Δ g := calc
    _ = (z^2)^6 := by ring
    _ ≤ (2*h)^6 := pow_le_pow_left₀ (sq_nonneg z) large 6
    _ = 16*(4*h^6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (product_floor hg) (by decide)
  apply le_of_mul_le_mul_right (a:=z^180) _ (pow_pos zp 180)
  calc
    _ = (z^12)^16 := by ring
    _ ≤ (16*Δ g)^16 := pow_le_pow_left₀ (pow_nonneg zp.le 12) e 16
    _ = 16^16*(Δ g)^16 := mul_pow _ _ _
    _ ≤ 16^16*((3^126*z^180)*(cancellation g)^8) :=
      mul_le_mul_of_nonneg_left (product_cap cap) (by decide)
    _ = _ := by ring

theorem flat_near_upper {g : Grid ℤ} (hg : SortedRootGrid g) (small : 2*H g≤(Z g)^2)
    (cap : (N g)^8≤3^126*(Z g)^180) :
    (H g)^64≤4^16*3^126*(Z g)^84*(cancellation g)^8 := by
  have zp : 0<Z g := hg.2.1 2 2
  have hp := minGap_pos hg
  apply le_of_mul_le_mul_right (a:=(Z g)^96) _ (pow_pos zp 96)
  calc
    _ = ((H g)^4*(Z g)^6)^16 := by ring
    _ ≤ (4*Δ g)^16 := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hp.le 4) (pow_nonneg zp.le 6))
      (near_floors hg small).1 16
    _ = 4^16*(Δ g)^16 := mul_pow _ _ _
    _ ≤ 4^16*((3^126*(Z g)^180)*(cancellation g)^8) :=
      mul_le_mul_of_nonneg_left (product_cap cap) (by decide)
    _ = _ := by ring

theorem cancellation_split {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {h s : ℕ} (hh : 0<h) (sf : Squarefree s)
    (J : WholeSquarePairContentHeight.rootSteps g=(h:ℤ)^2*s) :
    let A := (WholeSquareQuarticSquareCover.chart g h).num
    let I := (Int.gcd (Δ g) (WholeSquareQuarticCrossedCredit.unscaledCredit g h):ℤ)
    cancellation g=I^2*(Int.gcd A s:ℤ) ∧
      (cancellation g)^2≤I^4*(WholeSquareQuarticCrossedCredit.correction g h)^2*(h:ℤ)^2*credit g := by
  dsimp only
  let A := (WholeSquareQuarticSquareCover.chart g h).num
  let I := (Int.gcd (Δ g) (WholeSquareQuarticCrossedCredit.unscaledCredit g h):ℤ)
  let G := (Int.gcd A s:ℤ)
  let E := WholeSquareQuarticCrossedCredit.correction g h
  have np : 0<N g := by
    have x := numerator_floor hg (by decide : (0:ℤ)<1)
    rw [one_mul] at x
    exact (sq_nonneg _).trans_lt x
  have a : A*I=Δ g := by
    unfold A
    rw [WholeSquareQuarticCrossedCredit.full_remainder hg prim hh sf J]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have n : N g*G=A^2 := by
    unfold N
    rw [←WholeSquareQuarticNumeratorWidth.remove_three hg prim 18]
    change WholeSquareQuarticReadingDenominators.splitNumerator g * G = A^2
    rw [WholeSquareQuarticSquareCover.numerator_eq hg hh sf J]
    exact Int.ediv_mul_cancel ((Int.gcd_dvd_left A (s:ℤ)).trans (dvd_pow (dvd_refl A) (by decide)))
  have e : cancellation g=I^2*G := by
    apply mul_left_cancel₀ np.ne'
    calc
      _ = (Δ g)^2 := cancellation_balance g
      _ = (A*I)^2 := by rw [a]
      _ = _ := by rw [mul_pow,←n]; ring
  refine ⟨e,?_⟩
  have sp : 0<(s:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero
  have bg : G^2≤(s:ℤ)^2 :=
    pow_le_pow_left₀ (Int.natCast_nonneg _) (Int.le_of_dvd sp (Int.gcd_dvd_right A s)) 2
  have hp : (0:ℤ)<h := by exact_mod_cast hh
  have credit' := WholeSquareIsolatedStepCredit.step_cover_upper hg prim hh sf J
  have x : G^2≤E^2*(h:ℤ)^2*credit g := by
    apply le_of_mul_le_mul_right (a:=(h:ℤ)^4) _ (pow_pos hp 4)
    calc
      _ ≤ (s:ℤ)^2*(h:ℤ)^4 := mul_le_mul_of_nonneg_right bg (pow_nonneg hp.le 4)
      _ = (WholeSquarePairContentHeight.rootSteps g)^2 := by rw [J]; ring
      _ ≤ E^2*(h:ℤ)^6*credit g := credit'
      _ = _ := by ring
  calc
    _ = I^4*G^2 := by rw [e]; ring
    _ ≤ I^4*(E^2*(h:ℤ)^2*credit g) := mul_le_mul_of_nonneg_left x (by positivity)
    _ = _ := by ring

def replaceCorner (g : Grid ℤ) (t : ℤ) : Grid ℤ :=
  fun i j => if i=2 ∧ j=2 then t else g i j

def ninthCancellation (g : Grid ℤ) (t : ℤ) : ℤ := Int.gcd ((Δ g)^2) (weight (replaceCorner g t))

private theorem replaceCorner_actual (g : Grid ℤ) : replaceCorner g (Z g)=g := by
  funext i j
  by_cases h : i=2 ∧ j=2
  · obtain ⟨rfl,rfl⟩ := h
    simp [replaceCorner]
  · simp [replaceCorner,h]

theorem ninth_actual (g : Grid ℤ) : ninthCancellation g (Z g)=cancellation g := by
  unfold ninthCancellation cancellation
  rw [replaceCorner_actual]

theorem corner_cube {g : Grid ℤ} (hg : SortedRootGrid g) :
    (Z g)^3=g 2 0^3+g 0 2^3-g 0 0^3 := by
  linarith only [AxialSearch.rectangle hg 0 2 0 2]

/-- The pooled form of the weighted threshold keeps the actual ordinary steps
and step gcds at the ninth root supplied by `corner_cube`. -/
theorem ninth_pooled_threshold {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (small : 2*H g≤(Z g)^2) :
    let t := Z g
    let f := replaceCorner g t
    t^90*(stepGcds f)^6*medianQuotient f ≤ 256^16*3^126*(H g)^23*
      (ninthCancellation g t)^2*(WholeSquarePairContentHeight.rootSteps f)^6 := by
  dsimp only
  rw [ninth_actual, replaceCorner_actual]
  let B := cancellation g
  let J := WholeSquarePairContentHeight.rootSteps g
  let C := cancelled g 1
  let U := stepGcds g
  let M := medianQuotient g
  let L : ℤ := 256^16*3^126*(H g)^23
  have posN : 0 < N g := WholeSquareOmittedGapNumerator.remainder_pos
    (pow_pos (ResidualGapProduct.gapProduct_pos hg) 2)
  have bp : 0 < B := pos_of_mul_pos_right
    (cancellation_balance g ▸ pow_pos (ResidualGapProduct.gapProduct_pos hg) 2) posN.le
  have jp : 0 < J := WholeSquareRamifiedCofactor.steps_pos hg
  have hb : B*U=J*C := cancellation_coupling hg
  have ht : (Z g)^90*(C^6*M) ≤ L*B^8 := (near_weighted_thresholds hg prim small).2
  apply le_of_mul_le_mul_right (a:=B^6) _ (pow_pos bp 6)
  calc
    _ = (Z g)^90*(B*U)^6*M := by ring
    _ = ((Z g)^90*(C^6*M))*J^6 := by rw [hb]; ring
    _ ≤ (L*B^8)*J^6 := mul_le_mul_of_nonneg_right ht (pow_nonneg jp.le 6)
    _ = _ := by ring

/-- In the low-gap branch the ninth-cell gcd must meet both thresholds.
In the other branch the flat cap already puts a lower bound on it. -/
theorem ninth_thresholds {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    let B := ninthCancellation g (Z g)
    if 2*H g≤(Z g)^2 then
      600^25*(Z g)^82<4^48*3^378*B^24 ∧ (Z g)^90≤256^16*3^126*(H g)^23*B^8
    else (Z g)^12≤16^16*3^126*B^8 := by
  dsimp only
  rw [ninth_actual]
  split
  · rename_i h
    exact ⟨near_threshold hg h (crossBudget hg prim),near_lower_credit hg h (crossBudget hg prim)⟩
  · rename_i h
    exact large_threshold hg (le_of_not_ge h) (WholeSquareCrossNormHeight.uniform_crossed_upper hg prim)

/-- Unbounded positive integer data satisfying the projected weighted budget
and both distinguished product floors. The certificate concerns the scalar
inequalities obtained by projecting away from the nine grid entries. -/
theorem scalar_obstruction (t : ℤ) (ht : 10 ≤ t) :
    let z := t^1065
    let h := t^1421
    let d := t^14202
    let b := t^10656
    let n := t^17748
    let w := t^31950
    let p := t^29820
    z^1421 = h^1065 ∧ h^2130 = z^2842 ∧ 600*z^4 < h^3 ∧ 2*h ≤ z^2 ∧
    4*h^6 ≤ d ∧ h^4*z^6 ≤ d ∧ h*z^12 ≤ d ∧ n*b = d^2 ∧
    (Int.gcd (d^2) b : ℤ) = b ∧ d^3 = b*w ∧ n^8*p^2 ∣ w^7 := by
  dsimp only
  have one : 1 ≤ t := by omega
  have tp : 0 < t := by omega
  have mono {a b : ℕ} (e : a ≤ b) : t^a ≤ t^b := pow_le_pow_right₀ one e
  have cube : 600 < t^3 := (by decide : (600:ℤ)<10^3).trans_le
    (pow_le_pow_left₀ (by decide : (0:ℤ)≤10) ht 3)
  have two : 2 ≤ t := by omega
  have four : 4 ≤ t := by omega
  refine ⟨by ring, by ring, ?_, ?_, ?_, ?_, ?_, by ring, ?_, by ring, ?_⟩
  · calc
      _ < t^3*(t^1065)^4 := mul_lt_mul_of_pos_right cube (pow_pos (pow_pos tp 1065) 4)
      _ = _ := by ring
  · calc
      _ ≤ t*(t^1421) := mul_le_mul_of_nonneg_right two (pow_nonneg tp.le _)
      _ = t^1422 := by ring
      _ ≤ t^2130 := mono (by decide)
      _ = _ := by ring
  · calc
      _ ≤ t*(t^1421)^6 := mul_le_mul_of_nonneg_right four (pow_nonneg (pow_nonneg tp.le _) _)
      _ = t^8527 := by ring
      _ ≤ _ := mono (by decide)
  · calc
      _ = t^12074 := by ring
      _ ≤ _ := mono (by decide)
  · calc
      _ = t^14201 := by ring
      _ ≤ _ := mono (by decide)
  · have dvd : t^10656 ∣ (t^14202)^2 := ⟨t^17748,by ring⟩
    exact Int.dvd_antisymm (Int.natCast_nonneg _) (pow_nonneg tp.le _)
      (Int.gcd_dvd_right _ _) (Int.dvd_coe_gcd dvd dvd_rfl)
  · exact ⟨t^22026,by ring⟩

#print axioms cancellation_balance
#print axioms product_floor
#print axioms early_axis
#print axioms shape_cap
#print axioms crossBudget
#print axioms near_weighted_cap
#print axioms near_weighted_thresholds
#print axioms cancellation_coupling
#print axioms near_cap
#print axioms near_floors
#print axioms product_cap
#print axioms near_upper
#print axioms near_lower_credit
#print axioms near_ratio
#print axioms near_threshold
#print axioms near_height
#print axioms near_uniform_credit
#print axioms large_threshold
#print axioms flat_near_upper
#print axioms cancellation_split
#print axioms ninth_actual
#print axioms corner_cube
#print axioms ninth_pooled_threshold
#print axioms ninth_thresholds
#print axioms scalar_obstruction

end OMA.SemiMagicCubes.WholeSquareMinimumGapNumerator
