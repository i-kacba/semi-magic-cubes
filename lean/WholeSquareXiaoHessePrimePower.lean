import WholeSquareXiaoHesseTopWeights
import WholeSquareXiaoRootOverlap

/-! A prime-power cutoff from both physical axis gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoHessePrimePower
open ResearchClaims WholeSquareXiaoMatching WholeSquareXiaoHeight WholeSquareXiaoHesseCharge
open WholeSquareXiaoHesseWeights WholeSquareXiaoHesseFermat WholeSquareXiaoHesseTopWeights
open WholeSquareXiaoRootOverlap (split_cube_depth three_cube_depth)
open scoped BigOperators

/-- A prime-power component of a normalized two-cube gap pays either the linear factor
or the quadratic factor. At 3 the linear factor pays with a one-power loss. -/
theorem prime_component_bound {p e M : ℕ} (hp : p.Prime) (ep : 0<e) {x y : ℤ}
    (yp : 0<y) (lt : y<x) (cap : x<(M:ℤ)) (unit : ¬(p:ℤ)∣x)
    (divides : (p:ℤ)^(3*e) ∣ x^3-y^3) :
    p^(3*e)<3*M^2 := by
  have xp : 0<x := yp.trans lt
  have mp : 0<(M:ℤ) := xp.trans cap
  have M1 : 1≤(M:ℤ) := by omega
  have lin : x-y<(M:ℤ) := by omega
  have quad : RationalGapDenominator.Q x y<3*(M:ℤ)^2 := by
    have yl : y<(M:ℤ) := lt.trans cap
    unfold RationalGapDenominator.Q
    nlinarith only [mul_pos (sub_pos.mpr cap) (add_pos mp xp),
      mul_pos (sub_pos.mpr yl) (add_pos mp yp),
      mul_pos mp (sub_pos.mpr cap), mul_pos xp (sub_pos.mpr yl)]
  have qp : 0<RationalGapDenominator.Q x y := by
    unfold RationalGapDenominator.Q
    positivity
  have bound : (p:ℤ)^(3*e)<3*(M:ℤ)^2 := by
    by_cases three : p=3
    · subst p
      have exp : 3*e-1+1=3*e := by omega
      have dh := (three_cube_depth (by omega : 0<3*e-1) unit).mp (exp.symm ▸ divides)
      have ev : (3:ℤ)^(3*e-1)≤x-y := Int.le_of_dvd (sub_pos.mpr lt) dh
      have h := mul_lt_mul_of_pos_right (ev.trans_lt lin) (show (0:ℤ)<3 by decide)
      rw [←pow_succ,exp] at h
      exact h.trans_le (by nlinarith only [mul_nonneg mp.le (sub_nonneg.mpr M1)])
    · have h := (split_cube_depth hp three unit).mp divides
      split at h
      · have d : (p:ℤ)^(3*e)≤x-y := Int.le_of_dvd (sub_pos.mpr lt) h
        exact (d.trans_lt lin).trans_le (by nlinarith only [mp, mul_nonneg mp.le (sub_nonneg.mpr M1)])
      · exact (Int.le_of_dvd qp h).trans_lt quad
  exact_mod_cast bound

private def physical (swapped : Bool) (r c : I) : Cell :=
  if swapped then (c,r) else (r,c)

private def lineIndex (swapped : Bool) (x : Cell) : I :=
  if swapped then x.2 else x.1

private def axis (swapped : Bool) (g : Grid ℤ) : Grid ℤ :=
  if swapped then SixGaps.transpose g else g

private def axisLine (swapped : Bool) (r : I) : Finset Cell :=
  Finset.univ.filter fun x => lineIndex swapped x=r

private theorem line_mem (b : Bool) (r c : I) : physical b r c∈axisLine b r := by
  cases b <;> simp [physical,lineIndex,axisLine]

private theorem axes_sep (b : Bool) (r s c : I) (sr : s≠r) :
    ∀ z∈(axisLine b r).erase (physical b r c), nonattacking (physical b s c) z := by
  intro z hz
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hz
  have eq := (Finset.mem_filter.mp mem).2
  cases b
  · change z.1=r at eq
    change s≠z.1 ∧ c≠z.2
    exact ⟨eq ▸ sr, fun e => ne (Prod.ext eq e.symm)⟩
  · change z.2=r at eq
    change c≠z.1 ∧ s≠z.2
    exact ⟨fun e => ne (Prod.ext e.symm eq), eq ▸ sr⟩

private theorem arm_labels : ∀ b : Bool, ∀ r s c : I, s≠r →
    let x := physical b r c
    let y := physical b s c
    y.2-y.1≠x.2-x.1 ∧ y.2+y.1≠x.2+x.1 := by decide

private theorem root_read {g : Grid ℤ} (hg : Full g) (b : Bool) (r c : I) :
    (root g (physical b r c):ℤ)=axis b g r c := by
  cases b
  · exact Int.natAbs_of_nonneg (hg.1.2.1 r c).le
  · exact Int.natAbs_of_nonneg (hg.1.2.1 c r).le

private theorem axis_gap_value {g : Grid ℤ} (hg : Full g) (b : Bool) (s c : I) :
    axis b g (indexPair s).2 c^3-axis b g (indexPair s).1 c^3=SixGaps.gap (axis b g) s := by
  cases b
  · dsimp [axis,SixGaps.gap]
    linarith only [hg.1.2.2.2.2 (indexPair s).2 c,hg.1.2.2.2.2 (indexPair s).1 c]
  · dsimp [axis,SixGaps.gap,SixGaps.transpose]
    linarith only [hg.1.2.2.2.2 c (indexPair s).2,hg.1.2.2.2.2 c (indexPair s).1]

private theorem axis_gap_pos {g : Grid ℤ} (hg : Full g) (b : Bool) (s : I) :
    0<SixGaps.gap (axis b g) s := by
  cases b
  · exact (ResidualGapProduct.gap_pos hg.1 s).1
  · exact (ResidualGapProduct.gap_pos hg.1 s).2

private theorem line_cube_dvd {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) (b : Bool) (r : I) :
    (∏ x ∈ axisLine b r, weightRoot hg x)^3∣(SixGaps.gap (axis b g) (2-r)).natAbs := by
  rw [←Finset.prod_pow]
  simp_rw [←weight_cube hg ht F]
  cases b
  · exact row_product_dvd_gap hg r
  · exact col_product_dvd_gap hg r

private theorem arm_unit {g : Grid ℤ} (hg : Full g) {p : ℕ} (hp : p.Prime)
    (b : Bool) {r s c : I} (sr : s≠r)
    (pd : p∣weightRoot hg (physical b r c)) :
    ¬ (p:ℤ)∣axis b g s c := by
  let X := gridData hg
  let x := physical b r c
  let y := physical b s c
  have du : p∣X.u (x.2-x.1) := pd.trans (Nat.gcd_dvd_left _ _)
  have dv : p∣X.v (x.2+x.1) := pd.trans (Nat.gcd_dvd_right _ _)
  have lab := arm_labels b r s c sr
  have n := X.complementary_unit hp du dv lab.1 lab.2
  change ¬ (p:ℤ) ∣ cross g (y.2-y.1) (y.2+y.1) at n
  rw [cross_back] at n
  cases b <;> exact n

private theorem gap_input {g : Grid ℤ} (hg : Full g) {t k p e : ℕ} (hp : p.Prime) (ep : 0<e)
    (ht : hesseExcess hg=t^3) (big : largest g<t) (F : CoupledFermat (gridData hg) t k)
    (b : Bool) (r c : I) (power : p^e∣weightRoot hg (physical b r c)) :
    let V := ∏ z ∈ Finset.univ \ axisLine b r, weightRoot hg z
    p^(3*e)<3*(weightRoot hg (physical b r c)*V)^2 := by
  let s := axisLine b r
  let x := physical b r c
  let d := weightRoot hg
  let V := ∏ z ∈ Finset.univ \ s, d z
  let W := ∏ z ∈ s.erase x, d z
  let i := (indexPair (2-r)).1
  let j := (indexPair (2-r)).2
  have hi : i≠r := by change (indexPair (2-r)).1≠r; fin_cases r <;> decide
  have hj : j≠r := by change (indexPair (2-r)).2≠r; fin_cases r <;> decide
  have pos (z : Cell) : 0<d z := by
    exact Nat.gcd_pos_of_pos_left _ ((gridData hg).up _)
  have wp : 0<W := Finset.prod_pos fun z _ => pos z
  have split : W*d x=∏ z ∈ s,d z := Finset.prod_erase_mul _ _ (line_mem b r c)
  have tv : V*(W*d x)=t := by
    rw [split]
    exact (Finset.prod_sdiff (f:=d) (Finset.subset_univ s)).trans (total_roots hg ht F)
  have root_div (l : I) (lr : l≠r) : W∣root g (physical b l c) := by
    have dprod : W∣∏ z ∈ Finset.univ.filter (nonattacking (physical b l c)),d z := by
      apply Finset.prod_dvd_prod_of_subset
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,axes_sep b r l c lr z hz⟩
    have h := cell_charge_dvd hg (physical b l c)
    unfold cellCharge supportedProduct at h
    simp_rw [weight_cube hg ht F] at h
    rw [Finset.prod_pow] at h
    exact (Nat.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp
      ((dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dprod 3) _).trans h)
  obtain ⟨H,hH⟩ := root_div i hi
  obtain ⟨G,hG⟩ := root_div j hj
  have hHr : axis b g i c=(W:ℤ)*H := by rw [←root_read hg b i c,hH,Nat.cast_mul]
  have hGr : axis b g j c=(W:ℤ)*G := by rw [←root_read hg b j c,hG,Nat.cast_mul]
  have hpv : p∣d x := (dvd_pow_self _ ep.ne').trans power
  have unit : ¬(p:ℤ)∣(G:ℤ) := by
    intro hd
    apply arm_unit hg hp b hj hpv
    rw [hGr]
    exact dvd_mul_of_dvd_right hd _
  have Wn : (W:ℤ)≠0 := by exact_mod_cast wp.ne'
  have gap := axis_gap_value hg b (2-r) c
  change axis b g j c^3-axis b g i c^3=_ at gap
  rw [hGr,hHr,mul_pow,mul_pow,←mul_sub] at gap
  have gp := axis_gap_pos hg b (2-r)
  have ij : (H:ℤ)<G := by
    apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).lt_iff_lt.mp
    have wn : 0<(W:ℤ)^3 := pow_pos (by exact_mod_cast wp) _
    have vv : 0<(W:ℤ)^3*((G:ℤ)^3-(H:ℤ)^3) := gap ▸ gp
    exact sub_pos.mp (pos_of_mul_pos_right vv wn.le)
  have hpH : 0<(H:ℤ) := by
    have raw : 0<root g (physical b i c) :=
      Int.natAbs_pos.mpr (hg.1.2.1 _ _).ne'
    rw [hH] at raw
    exact_mod_cast (Nat.pos_of_mul_pos_left raw : 0<H)
  have cap : G<d x*V := by
    have lt := (root_le_largest hg (physical b j c)).trans_lt big
    rw [hG,←tv] at lt
    apply Nat.lt_of_mul_lt_mul_left (a:=W)
    calc
      W*G < V*(W*d x) := lt
      _ = W*(d x*V) := by ring
  have l := line_cube_dvd hg ht F b r
  change (∏ z ∈ s,d z)^3∣(SixGaps.gap (axis b g) (2-r)).natAbs at l
  rw [←split] at l
  have scaled := (pow_dvd_pow_of_dvd (mul_dvd_mul (dvd_refl W) power) 3).trans l
  have lift : ((W:ℤ)*(p:ℤ)^e)^3 ∣ SixGaps.gap (axis b g) (2-r) := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] using scaled
  rw [←gap,mul_pow,mul_dvd_mul_iff_left (pow_ne_zero _ Wn),←pow_mul,mul_comm e 3] at lift
  exact prime_component_bound hp ep hpH ij (by exact_mod_cast cap) unit lift

/-- Each prime-power component of a physical weight is bounded on both axes. -/
theorem full_grid_prime_component {g : Grid ℤ} (hg : Full g) {t k p e : ℕ}
    (hp : p.Prime) (ep : 0<e) (ht : hesseExcess hg=t^3)
    (big : largest g<t) (F : CoupledFermat (gridData hg) t k)
    (r c : I) (power : p^e∣weightRoot hg (r,c)) :
    let d := weightRoot hg
    p^(3*e)<3*(d (r,c)*(∏ z ∈ Finset.univ.filter (fun z : Cell => z.1≠r),d z))^2 ∧
    p^(3*e)<3*(d (r,c)*(∏ z ∈ Finset.univ.filter (fun z : Cell => z.2≠c),d z))^2 := by
  have er : Finset.univ \ axisLine false r=Finset.univ.filter (fun z : Cell => z.1≠r) := by
    ext z; simp [axisLine,lineIndex]
  have ec : Finset.univ \ axisLine true c=Finset.univ.filter (fun z : Cell => z.2≠c) := by
    ext z; simp [axisLine,lineIndex]
  have vr := gap_input hg hp ep ht big F false r c power
  have vc := gap_input hg hp ep ht big F true c r power
  dsimp only at vr vc ⊢
  rw [er] at vr
  rw [ec] at vc
  exact ⟨vr,vc⟩

private theorem pair_prod {g : Grid ℤ} (hg : Full g) {x y : Cell} (ne : x≠y) :
    remaining hg x y * weightRoot hg x * weightRoot hg y =
      (∏ z : Cell, weightRoot hg z) := by
  unfold remaining
  rw [mul_right_comm,
    Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩),
    Finset.prod_erase_mul _ _ (Finset.mem_univ _)]

private theorem aligned_axis_bound {g : Grid ℤ} (hg : Full g) {t k p e : ℕ}
    (hp : p.Prime) (ep : 0<e) (ht : hesseExcess hg=t^3)
    (big : largest g<t) (F : CoupledFermat (gridData hg) t k)
    (side : Bool) (r c : I) {y : Cell} (ne : physical side r c≠y)
    (line : lineIndex side y=r) (ord : weightRoot hg y≤weightRoot hg (physical side r c))
    (power : weightRoot hg (physical side r c)=p^e) :
    t<9*(remaining hg (physical side r c) y)^5 := by
  let x := physical side r c
  let J := remaining hg x y
  let V := ∏ z ∈ Finset.univ \ axisLine side r, weightRoot hg z
  have hl := gap_input hg hp ep ht big F side r c (power.symm ▸ dvd_refl (p^e))
  change p^(3*e)<3*(weightRoot hg (physical side r c)*V)^2 at hl
  rw [power] at hl
  have ax : p^e<3*V^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=(p^e)^2)
    calc
      _ = p^(3*e) := by rw [mul_comm 3 e,pow_mul]; ring
      _ < _ := hl
      _ = _ := by ring
  have vl : V≤J := by
    have jp : 0<J := Finset.prod_pos fun z _ =>
      Nat.gcd_pos_of_pos_left _ ((gridData hg).up _)
    apply Nat.le_of_dvd jp
    apply Finset.prod_dvd_prod_of_subset
    intro z hz
    obtain ⟨_,out⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_erase.mpr ⟨fun e => out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ line⟩),
      Finset.mem_erase.mpr ⟨fun e => out (e.symm ▸ line_mem side r c),Finset.mem_univ _⟩⟩
  have al : weightRoot hg x<3*J^2 :=
    (power.symm ▸ ax).trans_le (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left vl 2))
  have bl := ord.trans_lt al
  have jp : 0<J := Finset.prod_pos fun z _ =>
    Nat.gcd_pos_of_pos_left _ ((gridData hg).up _)
  have bp : 0<weightRoot hg y := Nat.gcd_pos_of_pos_left _ ((gridData hg).up _)
  have eq := (pair_prod hg ne).trans (total_roots hg ht F)
  change J*weightRoot hg x*weightRoot hg y=t at eq
  calc
    t = J*(weightRoot hg x*weightRoot hg y) := by rw [←eq]; ring
    _ < J*((3*J^2)*(3*J^2)) := Nat.mul_lt_mul_of_pos_left
      ((Nat.mul_lt_mul_of_pos_right al bp).trans
        (Nat.mul_lt_mul_of_pos_left bl (mul_pos (by decide) (pow_pos jp _)))) jp
    _ = _ := by ring

/-- When the larger of two aligned physical weights is a prime power, the
other seven weight roots give an explicit cutoff. -/
theorem prime_power_aligned_bound {g : Grid ℤ} (hg : Full g) {t k p e : ℕ}
    (hp : p.Prime) (ep : 0<e) (ht : hesseExcess hg=t^3)
    (big : largest g<t) (F : CoupledFermat (gridData hg) t k)
    {x y : Cell} (ne : x≠y) (aligned : x.1=y.1 ∨ x.2=y.2)
    (ord : weightRoot hg y≤weightRoot hg x) (power : weightRoot hg x=p^e) :
    t<9*(remaining hg x y)^5 := by
  obtain a|a := aligned
  · exact aligned_axis_bound hg hp ep ht big F false x.1 x.2 ne a.symm ord power
  · exact aligned_axis_bound hg hp ep ht big F true x.2 x.1 ne a.symm ord power

/-- The two factor sizes suffice for a relative cutoff when either factor is small. -/
theorem phase_split_cutoffs {a b J V l q : ℕ} (factors : a=l*q) (ap : 0<a) (jp : 0<J)
    (ord : b≤a) (vle : V≤J) (linear : l^3<3*V*a) (quadratic : q^3<3*V^2*a^2) :
    a*b*J<3*J^2*q^3 ∧ a*b*J<9*J^5*l^6 := by
  have lp : 0<l := by
    by_contra! h
    have e : l=0 := by omega
    rw [e,zero_mul] at factors
    exact ap.ne' factors
  have qp : 0<q := by
    by_contra! h
    have e : q=0 := by omega
    rw [e,mul_zero] at factors
    exact ap.ne' factors
  have al : a^2<3*V*q^3 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a)
    calc
      _ = q^3*l^3 := by rw [factors]; ring
      _ < q^3*(3*V*a) := Nat.mul_lt_mul_of_pos_left linear (pow_pos qp _)
      _ = _ := by ring
  have aq : a<3*V^2*l^3 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a^2)
    calc
      _ = l^3*q^3 := by rw [factors]; ring
      _ < l^3*(3*V^2*a^2) := Nat.mul_lt_mul_of_pos_left quadratic (pow_pos lp _)
      _ = _ := by ring
  have t : a*b*J≤a^2*J := by rw [pow_two]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ord)
  constructor
  · calc
      _ ≤ _ := t
      _ < (3*V*q^3)*J := Nat.mul_lt_mul_of_pos_right al jp
      _ ≤ (3*J*q^3)*J := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ vle))
      _ = _ := by ring
  · have aqJ : a<3*J^2*l^3 := aq.trans_le
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left vle 2)))
    calc
      _ ≤ _ := t
      _ < (3*J^2*l^3)^2*J :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left aqJ (by decide)) jp
      _ = _ := by ring

/-- A power bound on the seven-weight product closes a relative estimate
exactly when its exponent contribution is below the available power of t. -/
theorem concentration_cutoff {t J C K m n s : ℕ}
    (margin : m*s<n) (relative : t<K*J^m) (concentration : J^n≤C*t^s) :
    t^(n-m*s)<K^n*C^m := by
  have lift : t^(n-m*s)*t^(m*s)<(K^n*C^m)*t^(m*s) := calc
    _ = t^n := by rw [←pow_add,Nat.sub_add_cancel margin.le]
    _ < (K*J^m)^n := Nat.pow_lt_pow_left relative (by omega)
    _ = K^n*(J^n)^m := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm m n]
    _ ≤ K^n*(C*t^s)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left concentration _)
    _ = _ := by rw [mul_pow,←pow_mul,mul_comm s m,mul_assoc]
  exact Nat.lt_of_mul_lt_mul_right lift

/-- The order bound on the complement of the two largest physical weights. -/
theorem largest_pair_balance {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k)
    {x y : Cell} (ne : x≠y) (ord : weightRoot hg y≤weightRoot hg x)
    (top : ∀ z : Cell, z≠x → z≠y → weightRoot hg z≤weightRoot hg y) :
    (remaining hg x y)^9≤t^7 := by
  let d := weightRoot hg
  let s := (Finset.univ.erase x).erase y
  let J := remaining hg x y
  have card : s.card=7 := by
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      show Fintype.card Cell=9 by decide]
  have jb : J≤(d y)^7 := calc
    _ ≤ ∏ _z ∈ s, d y := Finset.prod_le_prod' fun z hz => by
      obtain ⟨hy,hz⟩ := Finset.mem_erase.mp hz
      exact top z (Finset.mem_erase.mp hz).1 hy
    _ = _ := by rw [Finset.prod_const,card]
  have j2 : J^2≤(d x*d y)^7 := calc
    _ ≤ ((d y)^7)^2 := Nat.pow_le_pow_left jb 2
    _ = (d y*d y)^7 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ord) 7
  have eq := (pair_prod hg ne).trans (total_roots hg ht F)
  change J*d x*d y=t at eq
  calc
    _ = J^2*J^7 := by ring
    _ ≤ (d x*d y)^7*J^7 := Nat.mul_le_mul_right _ j2
    _ = _ := by rw [←mul_pow,←eq]; ring

/-- Multiplication of the nine mean-separation bounds, using the exact
product of the reduced denominators. -/
theorem width_from_denominators {t W : ℕ} (tp : 0<t) (den : Cell→ℕ)
    (product : (∏ x, den x)=t^4)
    (separation : ∀ x, t^3<3*W*(den x)^3) :
    t^5<27*W^3 := by
  have card : Fintype.card Cell=9 := by decide
  have products : (t^3)^9<(3*W)^9*(t^4)^3 := calc
    _ = ∏ _x : Cell, t^3 := by rw [Finset.prod_const,Finset.card_univ,card]
    _ < ∏ x : Cell, 3*W*(den x)^3 := Finset.prod_lt_prod_of_nonempty
      (fun _ _ => pow_pos tp _) (fun x _ => separation x) Finset.univ_nonempty
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,card,Finset.prod_pow,product]
  have lift : (t^5)^3*t^12<(27*W^3)^3*t^12 := calc
    _ = (t^3)^9 := by ring
    _ < (3*W)^9*(t^4)^3 := products
    _ = _ := by ring
  exact (Nat.pow_lt_pow_iff_left (by decide : (3:ℕ)≠0)).mp (Nat.lt_of_mul_lt_mul_right lift)

#print axioms prime_component_bound
#print axioms full_grid_prime_component
#print axioms prime_power_aligned_bound
#print axioms concentration_cutoff
#print axioms phase_split_cutoffs
#print axioms largest_pair_balance
#print axioms width_from_denominators
end OMA.SemiMagicCubes.WholeSquareXiaoHessePrimePower
