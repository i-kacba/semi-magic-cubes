import WholeSquareXiaoHesseTopWeights
import WholeSquareQuarticCofactor
import RootDeterminantUpper
import SixGapBounds

/-! Eighteen physical pairs in the saturated Hesse branch. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoHesseWidth
open ResearchClaims WholeSquareXiaoMatching WholeSquareXiaoHeight WholeSquareXiaoHesseCharge
open WholeSquareXiaoHesseWeights WholeSquareXiaoHesseFermat WholeSquareXiaoHesseTopWeights
open scoped BigOperators

abbrev PairIndex := Bool × I × I

def first (p : PairIndex) : Cell :=
  if p.1 then (p.2.2,(indexPair p.2.1).1) else ((indexPair p.2.1).1,p.2.2)

def last (p : PairIndex) : Cell :=
  if p.1 then (p.2.2,(indexPair p.2.1).2) else ((indexPair p.2.1).2,p.2.2)

def pairCover (p : PairIndex) : Finset Cell := arms (first p) ∪ arms (last p)

def pairDen {g : Grid ℤ} (hg : Full g) (p : PairIndex) : ℕ :=
  ∏ x ∈ pairCover p, weightRoot hg x

def pairContent {g : Grid ℤ} (hg : Full g) (p : PairIndex) : ℕ :=
  ∏ x ∈ Finset.univ \ pairCover p, weightRoot hg x

def cubeWidth (g : Grid ℤ) := (largest g)^3-(root g (0,0))^3

private theorem covers_count : ∀ x : Cell,
    ((Finset.univ : Finset PairIndex).filter fun p => x∈pairCover p).card=14 := by decide

private theorem complements_count : ∀ x : Cell,
    ((Finset.univ : Finset PairIndex).filter fun p => x∈(Finset.univ : Finset Cell) \ pairCover p).card=4 := by decide

private theorem counted_product {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (s : ι → Finset κ) (d : κ → ℕ) (n : ℕ)
    (count : ∀ x : κ, ((Finset.univ : Finset ι).filter fun i => x∈s i).card=n) :
    (∏ i, ∏ x ∈ s i, d x)=(∏ x, d x)^n := calc
  _ = ∏ i : ι, ∏ x : κ, if x∈s i then d x else 1 := by
    apply Finset.prod_congr rfl
    intro i _
    rw [←Finset.prod_filter]
    congr 1
    ext x
    simp
  _ = ∏ x : κ, ∏ i : ι, if x∈s i then d x else 1 := Finset.prod_comm
  _ = ∏ x : κ, (d x)^n := by
    apply Finset.prod_congr rfl
    intro x _
    rw [←Finset.prod_filter,Finset.prod_const,count x]
  _ = _ := Finset.prod_pow ..

theorem pair_den_product {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) :
    (∏ p : PairIndex, pairDen hg p)=t^14 := by
  unfold pairDen
  rw [counted_product pairCover (weightRoot hg) 14 covers_count,total_roots hg ht F]

theorem pair_content_product {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) :
    (∏ p : PairIndex, pairContent hg p)=t^4 := by
  unfold pairContent
  rw [counted_product _ (weightRoot hg) 4 complements_count,total_roots hg ht F]

private theorem root_cast {g : Grid ℤ} (hg : Full g) (x : Cell) :
    (root g x:ℤ)=g x.1 x.2 := Int.natAbs_of_nonneg (hg.1.2.1 _ _).le

private theorem root_min {g : Grid ℤ} (hg : Full g) (x : Cell) :
    root g (0,0)≤root g x := by
  have cmp := ((hg.1.2.2.1 0).monotone (Fin.zero_le x.2)).trans
    ((hg.1.2.2.2.1 x.2).monotone (Fin.zero_le x.1))
  have h : (root g (0,0):ℤ)≤(root g x:ℤ) := by simpa only [root_cast hg] using cmp
  exact_mod_cast h

private theorem pair_order {g : Grid ℤ} (hg : Full g) (p : PairIndex) :
    root g (first p)<root g (last p) := by
  obtain ⟨axis,s,c⟩ := p
  have ord : (indexPair s).1<(indexPair s).2 := by fin_cases s <;> decide
  have h : (root g (first (axis,s,c)):ℤ)<(root g (last (axis,s,c)):ℤ) := by
    rw [root_cast hg,root_cast hg]
    cases axis
    · exact hg.1.2.2.2.1 c ord
    · exact hg.1.2.2.1 c ord
  exact_mod_cast h

private theorem den_pos {g : Grid ℤ} (hg : Full g) (p : PairIndex) : 0<pairDen hg p :=
  Finset.prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ ((gridData hg).up _)

private theorem pair_scaled_root {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) (p : PairIndex) (x : Cell)
    (sub : arms x⊆pairCover p) : t∣root g x*pairDen hg p := by
  obtain ⟨n,_,e⟩ := arm_exact hg ht F x
  have h : t∣root g x*(∏ z ∈ arms x,weightRoot hg z) := by rw [←e,mul_assoc]; exact dvd_mul_right _ _
  exact h.trans (mul_dvd_mul (dvd_refl _) (Finset.prod_dvd_prod_of_subset _ _ _ sub))

theorem pair_scaled_step {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) (p : PairIndex) :
    t∣(root g (last p)-root g (first p))*pairDen hg p := by
  rw [Nat.sub_mul]
  exact Nat.dvd_sub (pair_scaled_root hg ht F p _ Finset.subset_union_right)
    (pair_scaled_root hg ht F p _ Finset.subset_union_left)

theorem ordinary_step_content {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) :
    t^4∣∏ p : PairIndex, (root g (last p)-root g (first p)) := by
  rw [←pair_content_product hg ht F]
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  have e : pairContent hg p*pairDen hg p=t := by
    unfold pairContent pairDen
    exact (Finset.prod_sdiff (f:=weightRoot hg) (Finset.subset_univ _)).trans (total_roots hg ht F)
  have h := pair_scaled_step hg ht F p
  rw [←e] at h
  exact (mul_dvd_mul_iff_right (den_pos hg p).ne').mp h

private theorem diag_bound {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (F : CoupledFermat (gridData hg) t k) (kp : 0<k) : t^3≤3*(largest g)^3 := by
  have h := (gridData hg).rows 0
  rw [Fin.sum_univ_three] at h
  change g 0 0^3+g 2 2^3+g 1 1^3=((gridData hg).S:ℤ) at h
  rw [F.sum_eq,Nat.cast_mul,Nat.cast_pow] at h
  have z := root_cast hg (2,2)
  change (largest g:ℤ)=g 2 2 at z
  have bound (x : Cell) : g x.1 x.2^3≤(largest g:ℤ)^3 := by
    have e : (root g x:ℤ)≤(largest g:ℤ) := by exact_mod_cast root_le_largest hg x
    rw [root_cast hg] at e
    exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone e
  have kpos : 1≤(k:ℤ) := by exact_mod_cast (show 1≤k from kp)
  have kt : (t:ℤ)^3≤(k:ℤ)*(t:ℤ)^3 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right kpos (pow_nonneg (Int.natCast_nonneg t) 3)
  exact_mod_cast (show (t:ℤ)^3≤3*(largest g:ℤ)^3 by
    linarith only [h,kt,bound (0,0),bound (1,1),bound (2,2)])

private theorem width_split_eq {g : Grid ℤ} (hg : Full g) :
    cubeWidth g+(root g (0,0))^3=(largest g)^3 :=
  Nat.sub_add_cancel (Nat.pow_le_pow_left (root_le_largest hg (0,0)) 3)

private theorem narrow_minimum {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (F : CoupledFermat (gridData hg) t k) (kp : 0<k)
    (narrow : 6*cubeWidth g<t^3) : t<2*root g (0,0) := by
  have B := diag_bound hg F kp
  rw [←width_split_eq hg] at B
  apply (Nat.pow_lt_pow_iff_left (by decide : (3:ℕ)≠0)).mp
  rw [mul_pow]
  norm_num
  omega

theorem narrow_all_pairs {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) (kp : 0<k)
    (narrow : 6*cubeWidth g<t^3) (p : PairIndex) :
    t^3≤4*cubeWidth g*pairDen hg p := by
  let m := root g (0,0)
  let W := cubeWidth g
  let u := root g (first p)
  let v := root g (last p)
  let L := pairDen hg p
  have eq : W+m^3=(largest g)^3 := width_split_eq hg
  have B := diag_bound hg F kp
  rw [←eq] at B
  have m2 : t<2*m := narrow_minimum hg F kp narrow
  have ord : u<v := pair_order hg p
  have Mv : m≤v := root_min hg _
  have t2 : t^2≤4*v^2 := by
    have h : t≤2*v := m2.le.trans (Nat.mul_le_mul_left 2 Mv)
    have e := Nat.pow_le_pow_left h 2
    rw [mul_pow] at e
    norm_num at e
    exact e
  have Dv : (v-u)*v^2+u^3≤v^3 := calc
    _ ≤ (v-u)*v^2+u*v^2 :=
      Nat.add_le_add_left (by rw [pow_succ u 2,mul_comm (u^2)]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ord.le 2)) _
    _ = ((v-u)+u)*v^2 := by ring
    _ = _ := by rw [Nat.sub_add_cancel ord.le]; ring
  have Wv : (v-u)*v^2≤W := by
    have low : (root g (0,0))^3≤u^3 := Nat.pow_le_pow_left (root_min hg _) 3
    have high : v^3≤(largest g)^3 := Nat.pow_le_pow_left (root_le_largest hg _) 3
    change m^3≤u^3 at low
    omega
  have tstep : t≤(v-u)*L := Nat.le_of_dvd (mul_pos (Nat.sub_pos_of_lt ord) (den_pos hg p))
    (pair_scaled_step hg ht F p)
  calc
    t^3 = t^2*t := by ring
    _ ≤ (4*v^2)*((v-u)*L) := Nat.mul_le_mul t2 tstep
    _ = 4*((v-u)*v^2)*L := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Wv)

private theorem t_pos {g : Grid ℤ} (hg : Full g) {t : ℕ} (ht : hesseExcess hg=t^3) : 0<t := by
  have h := WholeSquareXiaoHesseDenominator.Data.excess_pos (gridData hg)
  change 0<hesseExcess hg at h
  rw [ht] at h
  by_contra! h0
  have e : t=0 := by omega
  simp [e] at h

theorem narrow_width_power {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) (kp : 0<k)
    (narrow : 6*cubeWidth g<t^3) : t^20≤(4*cubeWidth g)^9 := by
  let W := cubeWidth g
  have card : Fintype.card PairIndex=18 := by decide
  have product : (t^3)^18≤(4*W)^18*t^14 := calc
    _ = ∏ _p : PairIndex, t^3 := by rw [Finset.prod_const,Finset.card_univ,card]
    _ ≤ ∏ p : PairIndex, 4*W*pairDen hg p := Finset.prod_le_prod' fun p _ =>
      narrow_all_pairs hg ht F kp narrow p
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,card,pair_den_product hg ht F]
  have lift : (t^20)^2*t^14≤((4*W)^9)^2*t^14 := calc
    _ = (t^3)^18 := by ring
    _ ≤ (4*W)^18*t^14 := product
    _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    (Nat.le_of_mul_le_mul_right lift (pow_pos (t_pos hg ht) _))

/-- The narrow branch pays all eighteen actual root steps. The other branch
already has cube width at least one sixth of the scale cube. -/
theorem full_width_power {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) (kp : 0<k) :
    t^20≤(6*cubeWidth g)^9 := by
  by_cases narrow : 6*cubeWidth g<t^3
  · exact (narrow_width_power hg ht F kp narrow).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 4≤6)) 9)
  · calc
      t^20 ≤ t^27 := Nat.pow_le_pow_right (t_pos hg ht) (by decide)
      _ = (t^3)^9 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_not_gt narrow) 9


private theorem arm_labels : ∀ x y : Cell, y∈arms x →
    x.2-x.1≠y.2-y.1 ∧ x.2+x.1≠y.2+y.1 := by decide

private theorem arm_coprime {g : Grid ℤ} (hg : Full g) {x y : Cell} (mem : y∈arms x) :
    (weightRoot hg y).Coprime (root g x) := by
  let X := gridData hg
  apply Nat.coprime_of_dvd
  intro p hp a b
  have du : p∣X.u (y.2-y.1) := a.trans (Nat.gcd_dvd_left _ _)
  have dv : p∣X.v (y.2+y.1) := a.trans (Nat.gcd_dvd_right _ _)
  have lbl := arm_labels x y mem
  apply X.complementary_unit hp du dv lbl.1 lbl.2
  change (p:ℤ) ∣ cross g (x.2-x.1) (x.2+x.1)
  rw [cross_back,←root_cast hg x]
  exact_mod_cast b

/-- All four arm weights cancel from the actual coordinate gcd. -/
theorem coordinate_content {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) (x : Cell) :
    t.gcd (root g x)=∏ z ∈ Finset.univ \ arms x, weightRoot hg z := by
  let d := weightRoot hg
  let A := ∏ z ∈ arms x, d z
  let C := ∏ z ∈ Finset.univ \ arms x, d z
  have ap : 0<A := Finset.prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ ((gridData hg).up _)
  have split : C*A=t := (Finset.prod_sdiff (f:=d) (Finset.subset_univ _)).trans (total_roots hg ht F)
  obtain ⟨n,_,e⟩ := arm_exact hg ht F x
  change t*d x*n=root g x*A at e
  have root_eq : C*(d x*n)=root g x := by
    apply mul_right_cancel₀ ap.ne'
    calc
      _ = (C*A)*d x*n := by ring
      _ = _ := by rw [split,e]
  have cop : A.Coprime (root g x) :=
    Nat.coprime_prod_left_iff.mpr fun _ hy => arm_coprime hg hy
  have c2 : A.Coprime (d x*n) := cop.coprime_dvd_right (by rw [←root_eq]; exact dvd_mul_left _ _)
  change t.gcd (root g x)=C
  rw [←split,←root_eq,Nat.gcd_mul_left,c2.gcd_eq_one,mul_one]

private theorem coordinate_count : ∀ x : Cell,
    ((Finset.univ : Finset Cell).filter fun y => x∈(Finset.univ : Finset Cell) \ arms y).card=5 :=
  by decide

theorem nine_gcd_product {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) :
    (∏ x : Cell, t.gcd (root g x))=t^5 := by
  simp_rw [coordinate_content hg ht F]
  rw [counted_product _ (weightRoot hg) 5 coordinate_count,total_roots hg ht F]

private theorem weightRoot_coprime {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k)
    {x y : Cell} (ne : x≠y) : (weightRoot hg x).Coprime (weightRoot hg y) := by
  have h := weights_coprime hg ne
  rw [weight_cube hg ht F,weight_cube hg ht F] at h
  exact (h.coprime_dvd_left (dvd_pow_self _ (by decide : (3:ℕ)≠0))).coprime_dvd_right
    (dvd_pow_self _ (by decide : (3:ℕ)≠0))

private theorem weightRoot_dvd_nonattacking {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k)
    {x y : Cell} (sep : nonattacking y x) : weightRoot hg x∣root g y := by
  have d : weight hg x∣cellCharge hg y := by
    unfold cellCharge supportedProduct
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sep⟩)) _
  have e := d.trans (cell_charge_dvd hg y)
  rw [weight_cube hg ht F] at e
  exact (Nat.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp e

/-- Every determinant term contains the whole saturated scale. -/
theorem scale_dvd_determinant {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) :
    (t:ℤ)∣(Matrix.of g).det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have h : t∣∏ i : I, root g (σ i,i) := by
    rw [←total_roots hg ht F]
    apply Fintype.prod_dvd_of_isRelPrime
    · intro x y ne
      exact Nat.coprime_iff_isRelPrime.mp (weightRoot_coprime hg ht F ne)
    · intro x
      have choice : ∀ a b : I, ∃ i : I, i≠a ∧ i≠b := by decide
      obtain ⟨i,hi,hx⟩ := choice x.2 (σ.symm x.1)
      have ne : σ i≠x.1 := fun e => hx (by simpa using congrArg σ.symm e)
      exact (weightRoot_dvd_nonattacking hg ht F ⟨ne,hi⟩).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have z := Int.natCast_dvd_natCast.mpr h
  simp only [Nat.cast_prod,root_cast hg] at z
  exact z

/-- The determinant and the six gaps give a stronger obstruction
throughout the narrow branch. -/
theorem narrow_determinant_width {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) (kp : 0<k)
    (narrow : 6*cubeWidth g<t^3) : 729*t^16<1984*(cubeWidth g)^6 := by
  let a := g 0 0
  let D := (Matrix.of g).det
  let Δ := SixGaps.gapProduct g
  let W := (cubeWidth g:ℤ)
  have ap : 0<a := hg.1.2.1 _ _
  have tp : 0<(t:ℤ) := by exact_mod_cast t_pos hg ht
  have td : (t:ℤ)≤D := Int.le_of_dvd (RootDeterminant.det_pos_int hg.1) (scale_dvd_determinant hg ht F)
  have min : (t:ℤ)<2*a := by
    have q : (t:ℤ)<2*(root g (0,0):ℤ) := by exact_mod_cast narrow_minimum hg F kp narrow
    simpa only [root_cast hg] using q
  have power : (t:ℤ)^15≤(2*a)^15 := pow_le_pow_left₀ tp.le min.le 15
  have WD : W=g 2 2^3-g 0 0^3 := by
    have e := congrArg (fun n : ℕ => (n:ℤ)) (width_split_eq hg)
    push_cast at e
    change W+(root g (0,0):ℤ)^3=(root g (2,2):ℤ)^3 at e
    rw [root_cast hg,root_cast hg] at e
    linarith only [e]
  have sp : 1024*Δ<W^6 := by
    rw [WD]
    obtain ⟨u,v⟩ := SixGapBounds.gap_product_span hg.1
    exact u.trans_lt v
  have hh : 729*(t:ℤ)^16<1984*W^6 := calc
    _ = 729*((t:ℤ)^15*t) := by ring
    _ ≤ 729*((2*a)^15*D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul power td tp.le (pow_nonneg (by positivity) _)) (by decide)
    _ = 2^15*(729*a^15*D) := by ring
    _ ≤ 2^15*(62*Δ) := mul_le_mul_of_nonneg_left (RootDeterminantUpper.det_upper_int hg.1) (by decide)
    _ = 1984*(1024*Δ) := by ring
    _ < _ := mul_lt_mul_of_pos_left sp (by decide)
  dsimp only [W] at hh
  exact_mod_cast hh

/-- The determinant adds a stronger exponent in the narrow range. -/
theorem full_determinant_width {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) (kp : 0<k) :
    t^16≤(6*cubeWidth g)^6 := by
  by_cases narrow : 6*cubeWidth g<t^3
  · have h := narrow_determinant_width hg ht F kp narrow
    calc
      t^16 ≤ 729*t^16 := by omega
      _ ≤ 1984*(cubeWidth g)^6 := h.le
      _ ≤ 6^6*(cubeWidth g)^6 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  · calc
      t^16 ≤ t^18 := Nat.pow_le_pow_right (t_pos hg ht) (by decide)
      _ = (t^3)^6 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_not_gt narrow) 6

/-- The eighteen factors are the original root-step product. -/
theorem original_step_content {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) :
    (t:ℤ)^4∣WholeSquarePairContentHeight.rootSteps g := by
  have D := Int.natCast_dvd_natCast.mpr (ordinary_step_content hg ht F)
  rw [Nat.cast_pow,Nat.cast_prod] at D
  have factor (p : PairIndex) :
      ((root g (last p)-root g (first p):ℕ):ℤ) =
       g (last p).1 (last p).2-g (first p).1 (first p).2 := by
    rw [Nat.cast_sub (pair_order hg p).le,root_cast hg,root_cast hg]
  simp_rw [factor] at D
  rw [Fintype.prod_prod_type,Fintype.prod_bool] at D
  simpa [first,last,Fintype.prod_prod_type,WholeSquarePairContentHeight.rootSteps,
    WholeSquareLineContentHeight.allRootSteps,WholeSquareLineContentHeight.rootStepProduct,
    SixGaps.transpose,Fin.prod_univ_three,indexPair,mul_comm] using D

/-- The two axes together supply six powers of the saturated scale. -/
theorem six_gap_content {g : Grid ℤ} (hg : Full g) {t : ℕ} (ht : hesseExcess hg=t^3) :
    (t:ℤ)^6∣SixGaps.gapProduct g := by
  have side (h : Grid ℤ) (R : I→ℕ) (parts : (∏ i,R i)=hesseExcess hg)
      (divides : ∀ i, R i∣(SixGaps.gap h (2-i)).natAbs) :
      (hesseExcess hg:ℤ)∣∏ i, SixGaps.gap h i := by
    have d (i : I) : (R i:ℤ)∣SixGaps.gap h (2-i) :=
      Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using divides i)
    have prod : (∏ i : I, (R i:ℤ))∣∏ i : I, SixGaps.gap h (2-i) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro i _
      exact d i
    have order : (∏ i : I, SixGaps.gap h (2-i))=∏ i : I, SixGaps.gap h i := by
      rw [Fin.prod_univ_three,Fin.prod_univ_three]
      change SixGaps.gap h 2*SixGaps.gap h 1*SixGaps.gap h 0=_
      ring
    rw [order,←Nat.cast_prod,parts] at prod
    exact prod
  have v := side g (rowProduct hg) (row_products hg) (row_product_dvd_gap hg)
  have w := side (SixGaps.transpose g) (colProduct hg) (col_products hg) (col_product_dvd_gap hg)
  have e : (hesseExcess hg:ℤ)*(hesseExcess hg:ℤ)=(t:ℤ)^6 := by rw [ht,Nat.cast_pow]; ring
  exact e ▸ mul_dvd_mul v w

private theorem line_has_arm : ∀ b : Bool, ∀ r : I, ∀ y : Cell,
    ∃ c : I, y∈arms (if b then (c,r) else (r,c)) := by decide

private theorem triple_content_dvd (f : I→ℕ) (c : I) : tripleGcd f∣f c := by
  fin_cases c
  · exact Nat.gcd_dvd_left _ _
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)

/-- The contents of the six original rows and columns are prime to the saturated scale. -/
theorem six_line_coprime {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (ht : hesseExcess hg=t^3) (F : CoupledFermat (gridData hg) t k) (b : Bool) (r : I) :
    t.Coprime (tripleGcd (fun c => root g (if b then (c,r) else (r,c)))) := by
  rw [←total_roots hg ht F]
  apply Nat.coprime_prod_left_iff.mpr
  intro y _
  obtain ⟨c,mem⟩ := line_has_arm b r y
  exact (arm_coprime hg mem).coprime_dvd_right
    (triple_content_dvd (fun j => root g (if b then (j,r) else (r,j))) c)

#print axioms pair_den_product
#print axioms ordinary_step_content
#print axioms narrow_all_pairs
#print axioms narrow_width_power
#print axioms full_width_power
#print axioms coordinate_content
#print axioms nine_gcd_product
#print axioms scale_dvd_determinant
#print axioms narrow_determinant_width
#print axioms full_determinant_width
#print axioms original_step_content
#print axioms six_gap_content
#print axioms six_line_coprime
end OMA.SemiMagicCubes.WholeSquareXiaoHesseWidth
