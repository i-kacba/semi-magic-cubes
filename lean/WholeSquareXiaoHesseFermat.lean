import WholeSquareXiaoHesseWeights

/-! Small supports and coupled Fermat equations in the saturated Hesse branch. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoHesseFermat
open ResearchClaims WholeSquareXiaoMatching WholeSquareXiaoHeight WholeSquareXiaoHesseCharge
open WholeSquareXiaoHesseWeights
open scoped BigOperators

def support {g : Grid ℤ} (hg : Full g) : Finset Cell :=
  Finset.univ.filter fun x => weight hg x≠1

private theorem outside_support {g : Grid ℤ} (hg : Full g) {x : Cell}
    (h : x∉support hg) : weight hg x=1 := by
  simpa [support] using h

private abbrev SmallLayout (s : Finset Cell) : Prop :=
  (∃ i : I, ∀ x∈s, x.1=i) ∨ (∃ j : I, ∀ x∈s, x.2=j) ∨
  (∃ x : Cell, ∀ y∈s, nonattacking x y) ∨
  (∃ x∈s, ∀ y∈s, y≠x → nonattacking x y)

set_option maxHeartbeats 0 in
private theorem small_layout : ∀ s : Finset Cell, s.card≤3 → SmallLayout s := by
  simp only [SmallLayout]
  decide +kernel

private theorem root_cast {g : Grid ℤ} (hg : Full g) (x : Cell) :
    (root g x:ℤ)=g x.1 x.2 := Int.natAbs_of_nonneg (hg.1.2.1 _ _).le

private theorem gap_bounds {g : Grid ℤ} (hg : Full g) (s : I) :
    (SixGaps.gap g s).natAbs≤(largest g)^3 ∧
    (SixGaps.gap (SixGaps.transpose g) s).natAbs≤(largest g)^3 := by
  have h (x : Cell) : (g x.1 x.2)^3≤(largest g:ℤ)^3 := by
    have v : (root g x:ℤ)≤(largest g:ℤ) := by exact_mod_cast root_le_largest hg x
    rw [root_cast hg] at v
    exact (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone v
  have p := ResidualGapProduct.gap_pos hg.1 s
  constructor
  · have d : SixGaps.gap g s≤(largest g:ℤ)^3 := by
      change g (indexPair s).2 0^3-g (indexPair s).1 0^3≤_
      linarith only [h ((indexPair s).2,0),pow_pos (hg.1.2.1 (indexPair s).1 0) 3]
    exact_mod_cast (show ((SixGaps.gap g s).natAbs:ℤ)≤(largest g:ℤ)^3 by
      rw [Int.natAbs_of_nonneg p.1.le]; exact d)
  · have d : SixGaps.gap (SixGaps.transpose g) s≤(largest g:ℤ)^3 := by
      change g 0 (indexPair s).2^3-g 0 (indexPair s).1^3≤_
      linarith only [h (0,(indexPair s).2),pow_pos (hg.1.2.1 0 (indexPair s).1) 3]
    exact_mod_cast (show ((SixGaps.gap (SixGaps.transpose g) s).natAbs:ℤ)≤(largest g:ℤ)^3 by
      rw [Int.natAbs_of_nonneg p.2.le]; exact d)

theorem small_support_bound {g : Grid ℤ} (hg : Full g) (small : (support hg).card≤3) :
    hesseExcess hg≤(largest g)^3 := by
  classical
  rcases small_layout (support hg) small with row|col|unused|isolated
  · obtain ⟨i,hi⟩ := row
    have e : rowProduct hg i=hesseExcess hg := by
      rw [←product_weights hg]
      unfold rowProduct supportedProduct
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro x _ hx
      exact outside_support hg (fun hs => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi x hs⟩))
    have d := row_product_dvd_gap hg i
    rw [e] at d
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (ResidualGapProduct.gap_pos hg.1 (2-i)).1.ne') d).trans
      (gap_bounds hg _).1
  · obtain ⟨j,hj⟩ := col
    have e : colProduct hg j=hesseExcess hg := by
      rw [←product_weights hg]
      unfold colProduct supportedProduct
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro x _ hx
      exact outside_support hg (fun hs => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj x hs⟩))
    have d := col_product_dvd_gap hg j
    rw [e] at d
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (ResidualGapProduct.gap_pos hg.1 (2-j)).2.ne') d).trans
      (gap_bounds hg _).2
  · obtain ⟨x,hx⟩ := unused
    have d := unused_crossing hg x (fun y hy => outside_support hg (fun hs => hy (hx y hs)))
    have pos : 0<root g x := Int.natAbs_pos.mpr (hg.1.2.1 _ _).ne'
    exact (Nat.le_of_dvd (pow_pos pos 3) d).trans (Nat.pow_le_pow_left (root_le_largest hg x) 3)
  · obtain ⟨x,_,hx⟩ := isolated
    have d := isolated_bound hg x (fun y ne hy => outside_support hg (fun hs => hy (hx y hs ne)))
    have t := Nat.mul_le_mul_left (hesseExcess hg) (show 1≤weight hg x from weight_pos hg x)
    simpa only [mul_one] using t.trans d


/-- The product after omitting one entry, with indices taken modulo three. -/
private theorem split_prod (f : I → ℕ) (i : I) :
    (∏ j, f j)=f i*(f (i+1)*f (i+2)) := by
  rw [Fin.prod_univ_three]
  fin_cases i
  · change f 0*f 1*f 2=f 0*(f 1*f 2)
    ring
  · change f 0*f 1*f 2=f 1*(f 2*f 0)
    ring
  · change f 0*f 1*f 2=f 2*(f 0*f 1)
    ring

private def others (f : I → ℕ) (i : I) := f (i+1)*f (i+2)

private theorem prime_at {p : ℕ} (hp : p.Prime) {f : I → ℕ}
    (d : p∣∏ i, f i) : ∃ i, p∣f i := by
  rw [Fin.prod_univ_three] at d
  rcases hp.dvd_mul.mp d with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  · exact ⟨2,h⟩

/-- The two Fermat equations at each pair of transversals, with their
common root scale and with reduced projected denominators. -/
structure CoupledFermat (X : WholeSquareXiaoHeight.Data) (t k : ℕ) : Prop where
  left_scale : (∏ i, X.u i)=t
  right_scale : (∏ j, X.v j)=t
  sum_eq : X.S=k*t^3
  coprime : t.Coprime k
  rows : ∀ i, (∑ j, ((X.v j:ℤ)*X.r i j)^3)=(k:ℤ)*(others X.u i:ℤ)^3
  cols : ∀ j, (∑ i, ((X.u i:ℤ)*X.r i j)^3)=(k:ℤ)*(others X.v j:ℤ)^3
  rows_primitive : ∀ i p, p.Prime → p∣others X.u i →
    ∃ j, ¬ (p:ℤ)∣(X.v j:ℤ)*X.r i j
  cols_primitive : ∀ j p, p.Prime → p∣others X.v j →
    ∃ i, ¬ (p:ℤ)∣(X.u i:ℤ)*X.r i j

theorem coupled_fermat {g : Grid ℤ} (hg : Full g) (big : (largest g)^3<hesseExcess hg) :
    ∃ t k : ℕ, largest g<t ∧ hesseExcess hg=t^3 ∧ (k=1 ∨ k=2) ∧
      CoupledFermat (gridData hg) t k := by
  let X := gridData hg
  let Q := hesseExcess hg
  let t := ∏ i, X.u i
  obtain ⟨hu,hv,hs,_⟩ := large_excess_cube hg big
  change t^3=Q at hu
  change (∏ j, X.v j)^3=Q at hv
  change X.S=Q ∨ X.S=2*Q at hs
  have ht : largest g<t := by
    by_contra! h
    apply big.not_ge
    change Q≤(largest g)^3
    rw [←hu]
    exact Nat.pow_le_pow_left h 3
  have he : (∏ j, X.v j)=t := by
    have e : ((∏ j, X.v j : ℕ):ℤ)^3=(t:ℤ)^3 := by exact_mod_cast hv.trans hu.symm
    exact_mod_cast (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective e
  obtain ⟨k,hk,hS⟩ : ∃ k : ℕ, (k=1 ∨ k=2) ∧ X.S=k*t^3 := by
    rcases hs with h|h
    · exact ⟨1,Or.inl rfl,by rw [one_mul,hu,h]⟩
    · exact ⟨2,Or.inr rfl,by rw [hu,h]⟩
  have gp : Q≠0 := (WholeSquareXiaoHesseDenominator.Data.excess_pos X).ne'
  have P3 : X.P^3=Q^2 := by
    unfold WholeSquareXiaoHeight.Data.P
    rw [mul_pow,he,hu,pow_two]
  have d := WholeSquareXiaoHesseDenominator.Data.excess_mul_gcd X
  change Q*(X.P^3).gcd X.S=X.P^3 at d
  rw [P3,hS,hu,pow_two,mul_comm k Q,Nat.gcd_mul_left,←mul_assoc] at d
  have Qk : Q.gcd k=1 := mul_left_cancel₀ (mul_ne_zero gp gp) (by rwa [mul_one])
  have tk : t.Coprime k := by
    apply Nat.coprime_of_dvd
    intro p hp dt dk
    have dQ : p∣Q := hu ▸ dt.trans (dvd_pow_self _ (by decide : (3:ℕ)≠0))
    have v := Nat.dvd_gcd dQ dk
    rw [Qk] at v
    exact hp.not_dvd_one v
  have hCast : (X.S:ℤ)=(k:ℤ)*(t:ℤ)^3 := by exact_mod_cast hS
  have ul (i : I) : t=X.u i*others X.u i := split_prod X.u i
  have vr (j : I) : t=X.v j*others X.v j := he.symm.trans (split_prod X.v j)
  refine ⟨t,k,ht,hu.symm,hk,⟨rfl,he,hS,tk,?_,?_,?_,?_⟩⟩
  · intro i
    have e : (X.u i:ℤ)^3 * (∑ j, ((X.v j:ℤ)*X.r i j)^3)=(X.S:ℤ) := by
      rw [Finset.mul_sum,←X.rows i]
      apply Finset.sum_congr rfl
      intro j _
      rw [←mul_pow,X.factor]
      ring
    rw [hCast,ul i,Nat.cast_mul,mul_pow] at e
    have z : ((X.u i:ℤ)^3)≠0 := pow_ne_zero _ (by exact_mod_cast (X.up i).ne')
    apply mul_left_cancel₀ z
    calc
      _ = (k:ℤ)*((X.u i:ℤ)^3*(others X.u i:ℤ)^3) := e
      _ = _ := by ring
  · intro j
    have e : (∑ i, ((X.u i:ℤ)*X.r i j)^3) * (X.v j:ℤ)^3=(X.S:ℤ) := by
      rw [Finset.sum_mul,←X.cols j]
      apply Finset.sum_congr rfl
      intro i _
      rw [←mul_pow,X.factor]
    rw [hCast,vr j,Nat.cast_mul,mul_pow] at e
    have z : ((X.v j:ℤ)^3)≠0 := pow_ne_zero _ (by exact_mod_cast (X.vp j).ne')
    apply mul_right_cancel₀ z
    calc
      _ = (k:ℤ)*((X.v j:ℤ)^3*(others X.v j:ℤ)^3) := e
      _ = _ := by ring
  · intro i p hp h
    have hu' : ∃ i' : I, i≠i' ∧ p∣X.u i' := by
      have ne : ∀ i : I, i≠i+1 ∧ i≠i+2 := by decide
      rcases hp.dvd_mul.mp h with a|b
      · exact ⟨i+1,(ne i).1,a⟩
      · exact ⟨i+2,(ne i).2,b⟩
    have ht' : p∣t := h.trans (ul i ▸ dvd_mul_left _ _)
    obtain ⟨j,hj⟩ := prime_at hp (he.symm ▸ ht' : p∣∏ j, X.v j)
    have ne : ∀ j : I, j+1≠j := by decide
    obtain ⟨i',hi,di⟩ := hu'
    refine ⟨j+1,fun v => X.complementary_unit hp di hj hi (ne j) ?_⟩
    rw [X.factor,mul_assoc,mul_comm (X.r i (j+1))]
    exact dvd_mul_of_dvd_right v _
  · intro j p hp h
    have hv' : ∃ j' : I, j≠j' ∧ p∣X.v j' := by
      have ne : ∀ j : I, j≠j+1 ∧ j≠j+2 := by decide
      rcases hp.dvd_mul.mp h with a|b
      · exact ⟨j+1,(ne j).1,a⟩
      · exact ⟨j+2,(ne j).2,b⟩
    have ht' : p∣t := h.trans (vr j ▸ dvd_mul_left _ _)
    obtain ⟨i,hi⟩ := prime_at hp (show p∣∏ i, X.u i from ht')
    have ne : ∀ i : I, i+1≠i := by decide
    obtain ⟨j',hj,dj⟩ := hv'
    refine ⟨i+1,fun v => X.complementary_unit hp hi dj (ne i) hj ?_⟩
    rw [X.factor]
    exact dvd_mul_of_dvd_left v _

theorem large_support {g : Grid ℤ} (hg : Full g) (big : (largest g)^3<hesseExcess hg) :
    4≤(support hg).card := by
  by_contra! h
  exact big.not_ge (small_support_bound hg (by omega))

theorem scales_below {g : Grid ℤ} (hg : Full g) (i j : I) :
    (gridData hg).u i*(gridData hg).v j≤largest g := by
  let X := gridData hg
  let x : Cell := (WholeSquareTwistMenuDescent.commonRow i j,WholeSquareTwistMenuDescent.commonCol i j)
  have f : X.root i j=g x.1 x.2 := rfl
  have b : ((largest g:ℕ):ℤ)≥X.root i j := by
    have d : (root g x:ℤ)≤(largest g:ℤ) := by exact_mod_cast root_le_largest hg x
    rwa [root_cast hg,←f] at d
  have up : 0<(X.u i:ℤ) := by exact_mod_cast X.up i
  have vp : 0<(X.v j:ℤ) := by exact_mod_cast X.vp j
  have rp : 1≤X.r i j := by have := X.rpos i j; omega
  have d : (X.u i:ℤ)*(X.v j:ℤ)≤X.root i j := by
    rw [X.factor, mul_assoc]
    have h : (X.v j:ℤ)≤X.r i j*(X.v j:ℤ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right rp vp.le
    exact mul_le_mul_of_nonneg_left h up.le
  change X.u i*X.v j≤largest g
  exact_mod_cast d.trans b

/-- At most one among all six removed scales is a unit. -/
theorem scale_units {g : Grid ℤ} (hg : Full g) {t k : ℕ} (ht : largest g<t)
    (F : CoupledFermat (gridData hg) t k) :
    let X := gridData hg
    (∀ i i', X.u i=1 → X.u i'=1 → i=i') ∧
    (∀ j j', X.v j=1 → X.v j'=1 → j=j') ∧
    (∀ i j, X.u i=1 → X.v j=1 → False) := by
  let X := gridData hg
  have e (i j : I) : X.u i*X.v j<t := (scales_below hg i j).trans_lt ht
  have u (i : I) : X.u i<t := lt_of_le_of_lt
    (by simpa only [mul_one] using Nat.mul_le_mul_left (X.u i) (show 1≤X.v 0 from X.vp 0)) (e i 0)
  have v (j : I) : X.v j<t := lt_of_le_of_lt
    (by simpa only [one_mul] using Nat.mul_le_mul_right (X.v j) (show 1≤X.u 0 from X.up 0)) (e 0 j)
  have last : ∀ i j : I, i≠j → i=j+1 ∨ i=j+2 := by decide
  refine ⟨?_,?_,?_⟩
  · intro i i' a b
    by_contra ne
    have eq := F.left_scale
    rw [split_prod X.u i', b, one_mul] at eq
    rcases last i i' ne with h|h
    · rw [←h,a,one_mul] at eq
      exact (u _).ne eq
    · rw [←h,a,mul_one] at eq
      exact (u _).ne eq
  · intro j j' a b
    by_contra ne
    have eq := F.right_scale
    rw [split_prod X.v j', b, one_mul] at eq
    rcases last j j' ne with h|h
    · rw [←h,a,one_mul] at eq
      exact (v _).ne eq
    · rw [←h,a,mul_one] at eq
      exact (v _).ne eq
  · intro i j a b
    have eu := F.left_scale
    have ev := F.right_scale
    rw [split_prod X.u i, a, one_mul] at eu
    rw [split_prod X.v j, b, one_mul] at ev
    have lt : X.u (i+1)*X.v (j+1)*(X.u (i+2)*X.v (j+2))<t*t := calc
      _ < t*(X.u (i+2)*X.v (j+2)) :=
        Nat.mul_lt_mul_of_pos_right (e (i+1) (j+1)) (mul_pos (X.up _) (X.vp _))
      _ < t*t := Nat.mul_lt_mul_of_pos_left (e (i+2) (j+2)) (Nat.zero_lt_of_lt ht)
    have same :
        X.u (i+1)*X.v (j+1)*(X.u (i+2)*X.v (j+2))=t*t := calc
      _ = (X.u (i+1)*X.u (i+2))*(X.v (j+1)*X.v (j+2)) := by ring
      _ = _ := congrArg₂ (·*·) eu ev
    exact lt.ne same

private theorem prime_power_at {p n : ℕ} (hp : p.Prime) (hn : 0<n)
    {f : I → ℕ} (pos : ∀ i, 0<f i)
    (unique : ∀ {i j}, p∣f i → p∣f j → i=j)
    (d : p^n∣∏ i, f i) : ∃ i, p^n∣f i := by
  classical
  obtain ⟨i,hi⟩ := prime_at hp ((dvd_pow_self p hn.ne').trans d)
  have pd : n≤(∏ i, f i).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Finset.prod_pos (fun i _ => pos i)).ne').mp d
  rw [Nat.factorization_prod_apply (fun i _ => (pos i).ne'),
    Finset.sum_eq_single i (fun j _ ne => Nat.factorization_eq_zero_of_not_dvd
      (fun hj => ne (unique hj hi))) (fun hi => (hi (Finset.mem_univ _)).elim)] at pd
  exact ⟨i,(hp.pow_dvd_iff_le_factorization (pos i).ne').mpr pd⟩

/-- Exact reduction of each shared coordinate of the six Fermat points. -/
theorem coordinate_gcd {g : Grid ℤ} (hg : Full g) {t k : ℕ}
    (F : CoupledFermat (gridData hg) t k) (i j : I) :
    let X := gridData hg
    t.gcd (X.root i j).natAbs=(X.u i).lcm (X.v j) := by
  let X := gridData hg
  have fact : (X.root i j).natAbs=X.u i*(X.r i j).natAbs*X.v j := by
    rw [X.factor,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  change t.gcd (X.root i j).natAbs=(X.u i).lcm (X.v j)
  apply Nat.dvd_antisymm
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p n hp h
    by_cases hn : n=0
    · simp [hn]
    have dt : p^n∣t := h.trans (Nat.gcd_dvd_left _ _)
    obtain ⟨a,da⟩ := prime_power_at hp (Nat.pos_of_ne_zero hn) X.up
      (fun h₁ h₂ => X.unique_left hp h₁ h₂) (F.left_scale.symm ▸ dt)
    obtain ⟨b,db⟩ := prime_power_at hp (Nat.pos_of_ne_zero hn) X.vp
      (fun h₁ h₂ => X.unique_right hp h₁ h₂) (F.right_scale.symm ▸ dt)
    by_cases ai : a=i
    · exact (ai ▸ da).trans (Nat.dvd_lcm_left _ _)
    by_cases bj : b=j
    · exact (bj ▸ db).trans (Nat.dvd_lcm_right _ _)
    have pd : p∣p^n := dvd_pow_self p hn
    have droot : p∣(X.root i j).natAbs := pd.trans (h.trans (Nat.gcd_dvd_right _ _))
    have lift : (p:ℤ)∣X.root i j := Int.natAbs_dvd_natAbs.mp (by simpa using droot)
    exact (X.complementary_unit hp (pd.trans da) (pd.trans db) (Ne.symm ai) (Ne.symm bj) lift).elim
  · apply Nat.lcm_dvd
    · apply Nat.dvd_gcd
      · rw [←F.left_scale]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      · rw [fact]
        exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
    · apply Nat.dvd_gcd
      · rw [←F.right_scale]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      · rw [fact]
        exact dvd_mul_left _ _

theorem distinct_primes {g : Grid ℤ} (hg : Full g) {t : ℕ} (h : hesseExcess hg=t^3) :
    (support hg).card≤t.primeFactors.card := by
  classical
  have tn : t≠0 := by
    intro z
    exact (WholeSquareXiaoHesseDenominator.Data.excess_pos (gridData hg)).ne'
      (h.trans (by simp [z]))
  have prime (x : {x // x∈support hg}) : ∃ p, p.Prime ∧ p∣weight hg x :=
    Nat.exists_prime_and_dvd (by simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and] using x.property)
  let f (x : {x // x∈support hg}) := (prime x).choose
  have mem (x : {x // x∈support hg}) : f x∈t.primeFactors := by
    have d := (prime x).choose_spec
    have dt : f x∣t^3 := d.2.trans (h ▸ weight_dvd hg x)
    exact Nat.mem_primeFactors.mpr ⟨d.1,d.1.dvd_of_dvd_pow dt,tn⟩
  let emb : {x // x∈support hg} → {p // p∈t.primeFactors} := fun x => ⟨f x,mem x⟩
  have inj : Function.Injective emb := by
    intro a b eq
    apply Subtype.ext
    by_contra ne
    have cp := weights_coprime hg ne
    have e : f a=f b := congrArg Subtype.val eq
    have pa := (prime a).choose_spec
    have pb := (prime b).choose_spec
    have d : f a∣(weight hg a).gcd (weight hg b) := Nat.dvd_gcd pa.2 (e.symm ▸ pb.2)
    change (weight hg a).gcd (weight hg b)=1 at cp
    rw [cp] at d
    exact pa.1.not_dvd_one d
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective emb inj

#print axioms small_support_bound
#print axioms coupled_fermat
#print axioms large_support
#print axioms scales_below
#print axioms scale_units
#print axioms coordinate_gcd
#print axioms distinct_primes
end OMA.SemiMagicCubes.WholeSquareXiaoHesseFermat
