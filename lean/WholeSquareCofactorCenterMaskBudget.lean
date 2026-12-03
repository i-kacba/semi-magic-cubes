import WholeSquareCofactorCenterMasks

/-! Products of many prime powers attached to dense center masks. -/
namespace OMA.SemiMagicCubes.WholeSquareCofactorCenterMaskBudget

open ResearchClaims PrimitiveRoots WholeSquareCofactorCenterMasks
open WholeSquareCofactorCenterCRT (total)
open WholeSquareMixedMinor (minor m minor_pos_int)
open scoped BigOperators

def markedProduct (T : Finset ℕ) (s : ℕ → ℕ) : ℤ := ∏ p ∈ T, (p:ℤ)^s p

theorem weighted_product_dvd (g : Grid ℤ) (r : ℤ) (T : Finset ℕ) (s : ℕ → ℕ)
    (prime : ∀ p∈T, p.Prime) (k : ℕ)
    (dense : ∀ p∈T, k≤(mask g r (p^s p)).card) :
    (markedProduct T s)^k ∣ ∏ c : Cell, mark g r c := by
  rw [markedProduct,←Finset.prod_pow]
  simp only [←pow_mul]
  apply DeterminantCredit.combine_primes (fun p => s p*k) prime
  intro p pm
  let M := mask g r (p^s p)
  have every (c : Cell) (hc : c∈M) : (p:ℤ)^s p ∣ mark g r c := by
    simpa only [Nat.cast_pow] using mem_mask.mp hc
  have d : ((p:ℤ)^s p)^M.card ∣ ∏ c ∈ M, mark g r c := by
    rw [←Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ every
  rw [pow_mul]
  exact (pow_dvd_pow _ (dense p pm)).trans
    (d.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)))

private theorem root_le {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) : g i j≤g 2 2 :=
  ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))

theorem weighted_product_bound {g : Grid ℤ} (hg : SortedRootGrid g) (T : Finset ℕ)
    (s : ℕ → ℕ) (prime : ∀ p∈T, p.Prime) (k : ℕ)
    {r : ℤ} (lo : g 2 2<r) (hi : r≤3*g 2 2)
    (dense : ∀ p∈T, k≤(mask g r (p^s p)).card) :
    (markedProduct T s)^k≤(3*g 2 2)^9 := by
  have pos (c : Cell) : 0 < mark g r c := sub_pos.mpr ((root_le hg c.1 c.2).trans_lt lo)
  have upper (c : Cell) : mark g r c ≤ 3*g 2 2 := by
    unfold mark
    linarith only [hi,hg.2.1 c.1 c.2]
  calc
    _ ≤ ∏ c : Cell, mark g r c := Int.le_of_dvd
      (Finset.prod_pos fun c _ => pos c) (weighted_product_dvd g r T s prime k dense)
    _ ≤ ∏ _ : Cell, 3*g 2 2 :=
      Finset.prod_le_prod (fun c _ => (pos c).le) (fun c _ => upper c)
    _ = _ := by simp [Fintype.card_prod]

/-- Every prime power with seven or more marks fits into the same
absolute product, including the two small nonsplit primes. -/
theorem exceptional_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {r : ℤ} (hr : total g=3*r) (T : Finset ℕ) (s : ℕ → ℕ)
    (prime : ∀ p∈T, p.Prime) (sp : ∀ p∈T, 0<s p)
    (dense : ∀ p∈T, 7≤(mask g r (p^s p)).card) :
    markedProduct T s∣42 := by
  apply DeterminantCredit.combine_primes s prime
  intro p pm
  let : Fact p.Prime := ⟨prime p pm⟩
  rcases dense_mask_classification hg prim hr (sp p pm) (by linarith only [dense p pm]) with h|h
  · have := dense p pm
    omega
  · rcases h with ⟨one,⟨h,_⟩|⟨h,_⟩⟩
    · rcases h with rfl|rfl <;> rw [one,pow_one] <;> decide
    · subst p
      rw [one,pow_one]
      decide

theorem exceptional_split_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {r : ℤ} (hr : total g=3*r) (T : Finset ℕ) (s : ℕ → ℕ)
    (prime : ∀ p∈T, p.Prime) (big : ∀ p∈T, 5≤p) (sp : ∀ p∈T, 0<s p)
    (dense : ∀ p∈T, 7≤(mask g r (p^s p)).card) :
    markedProduct T s∣7 := by
  apply DeterminantCredit.combine_primes s prime
  intro p pm
  let : Fact p.Prime := ⟨prime p pm⟩
  rcases dense_large_prime hg prim hr (big p pm) (sp p pm) (by linarith only [dense p pm]) with h|h
  · obtain ⟨hp,hs,_⟩ := h
    rw [hs,pow_one,hp]
    decide
  · have := dense p pm
    omega

private theorem minor_zero_row {R : Type} [CommRing R] (f : Grid R) (o : Fin 3)
    (diff : ∀ i k j : Fin 3, i≠o → k≠o → f k j-f i j=f k 0-f i 0) : minor f=0 := by
  fin_cases o
  · have e := diff 1 2 1 (by decide) (by decide)
    have h := diff 1 2 2 (by decide) (by decide)
    have z : m f 1 0=0 := by
      change f 1 1+f 2 0-f 1 0-f 2 1=0
      linear_combination -e
    have q : m f 1 1=0 := by
      change f 1 2+f 2 1-f 1 1-f 2 2=0
      linear_combination e-h
    simp [minor,z,q]
  · have e := diff 0 2 1 (by decide) (by decide)
    have h := diff 0 2 2 (by decide) (by decide)
    have z : m f 1 0 = -m f 0 0 := by
      change f 1 1+f 2 0-f 1 0-f 2 1=-(f 0 1+f 1 0-f 0 0-f 1 1)
      linear_combination -e
    have q : m f 1 1 = -m f 0 1 := by
      change f 1 2+f 2 1-f 1 1-f 2 2=-(f 0 2+f 1 1-f 0 1-f 1 2)
      linear_combination e-h
    rw [minor,z,q]
    ring
  · have e := diff 0 1 1 (by decide) (by decide)
    have h := diff 0 1 2 (by decide) (by decide)
    have z : m f 0 0=0 := by
      change f 0 1+f 1 0-f 0 0-f 1 1=0
      linear_combination -e
    have q : m f 0 1=0 := by
      change f 0 2+f 1 1-f 0 1-f 1 2=0
      linear_combination e-h
    simp [minor,z,q]

private theorem unit_row_credit {g : Grid ℤ} (hg : SortedRootGrid g) {p s : ℕ}
    (hp : p.Prime) (p3 : p≠3) {r : ℤ} (unit : ¬ (p:ℤ)∣r)
    (band : RowBand (mask g r (p^s))) : (p:ℤ)^(2*s)∣minor g := by
  obtain ⟨o,ho⟩ := band
  let N := p^(2*s)
  let f : Grid (ZMod N) := fun i j => g i j
  let F (a : ℤ) := (a-r)^2*(a+2*r)
  have p3u : ¬ (p:ℤ)∣3 := by
    intro d
    exact p3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast d))
  have pUnit := Nat.prime_iff_prime_int.mp hp
  have cop : IsCoprime ((p:ℤ)^(2*s)) (3*r^2) :=
    (pUnit.coprime_iff_not_dvd.mpr (pUnit.not_dvd_mul p3u
      (fun h => unit (pUnit.dvd_of_dvd_pow h)))).pow_left
  have Q (i j : Fin 3) (hn : i≠o) : (p:ℤ)^(2*s)∣F (g i j) := by
    have d : (p:ℤ)^s∣r-g i j := by
      simpa only [Nat.cast_pow,mark] using mem_mask.mp (ho i j hn)
    have en : (p:ℤ)^s∣g i j-r := by
      rw [show g i j-r=-(r-g i j) by ring,dvd_neg]
      exact d
    rw [show (2*s:ℕ)=s*2 by omega,pow_mul]
    change ((p:ℤ)^s)^2 ∣ (g i j-r)^2*(g i j+2*r)
    exact (pow_dvd_pow_of_dvd en 2).mul_right _
  have exp (a : ℤ) : a^3=r^3+3*r^2*(a-r)+F a := by dsimp [F]; ring
  have delta (i k j : Fin 3) (hi : i≠o) (hk : k≠o) :
      f k j-f i j=f k 0-f i 0 := by
    have h : 3*r^2*((g k j-g i j)-(g k 0-g i 0)) =
        -((F (g k j)-F (g i j))-(F (g k 0)-F (g i 0))) := by
      linear_combination AxialSearch.rectangle hg i k 0 j-exp (g i 0)-exp (g k j)+exp (g k 0)+exp (g i j)
    have e : (p:ℤ)^(2*s)∣(g k j-g i j)-(g k 0-g i 0) := by
      apply cop.dvd_of_dvd_mul_left
      rw [h,dvd_neg]
      exact dvd_sub (dvd_sub (Q k j hk) (Q i j hi)) (dvd_sub (Q k 0 hk) (Q i 0 hi))
    have d : (N:ℤ)∣(g k j-g i j)-(g k 0-g i 0) := by simpa only [N,Nat.cast_pow] using e
    simpa only [f,Int.cast_sub,sub_eq_zero] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr d
  have eq := minor_zero_row f o delta
  have d : (N:ℤ)∣minor g := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by
    simpa only [minor,m,f,Int.cast_sub,Int.cast_add,Int.cast_mul] using eq)
  simpa only [N,Nat.cast_pow] using d

theorem unit_band_credit {g : Grid ℤ} (hg : SortedRootGrid g) {p s : ℕ}
    (hp : p.Prime) (p3 : p≠3) {r : ℤ} (unit : ¬ (p:ℤ)∣r)
    (band : RowBand (mask g r (p^s)) ∨ ColumnBand (mask g r (p^s))) :
    (p:ℤ)^(2*s)∣minor g := by
  rcases band with h|h
  · exact unit_row_credit hg hp p3 unit h
  · let gt : Grid ℤ := fun i j => g j i
    obtain ⟨o,h⟩ := h
    have mT (i j : Fin 2) : m gt i j=m g j i := by
      unfold m gt
      ring
    have check : minor gt=minor g := by unfold minor; simp only [mT]; ring
    rw [←check]
    apply unit_row_credit (AxialSearch.transpose_grid hg) hp p3 unit
    refine ⟨o,fun i j hi => ?_⟩
    have d : ((p^s:ℕ):ℤ) ∣ mark g r (j,i) := mem_mask.mp (h j i hi)
    exact mem_mask.mpr (show ((p^s:ℕ):ℤ) ∣ mark gt r (i,j) from d)

private theorem minor_lt_height {g : Grid ℤ} (hg : SortedRootGrid g) : minor g<(g 2 2)^2 := by
  have pos (i j : Fin 2) : 0 < m g i j := mixed_difference_pos _ _ _ _
    (hg.2.1 _ _) (hg.2.2.1 _ j.castSucc_lt_succ) (hg.2.2.2.1 _ i.castSucc_lt_succ)
    (by linarith only [AxialSearch.rectangle hg i.castSucc i.succ j.castSucc j.succ])
  have upper (i j : Fin 2) : m g i j<g 2 2 := by
    unfold m
    linarith only [hg.2.2.2.1 j.succ i.castSucc_lt_succ,hg.2.1 i.castSucc j.castSucc,
      root_le hg i.succ j.castSucc]
  calc
    _ < m g 0 0*m g 1 1 := sub_lt_self _ (mul_pos (pos _ _) (pos _ _))
    _ < _ := by
      rw [pow_two]
      exact mul_lt_mul'' (upper _ _) (upper _ _) (pos _ _).le (pos _ _).le

/-- All unit-center bands share a quadratic credit in the same mixed minor.
The entire product of their prime powers is strictly below the height. -/
theorem unit_band_product {g : Grid ℤ} (hg : SortedRootGrid g) {r : ℤ}
    (T : Finset ℕ) (s : ℕ → ℕ) (prime : ∀ p∈T, p.Prime) (away : ∀ p∈T, p≠3)
    (unit : ∀ p∈T, ¬ (p:ℤ)∣r)
    (band : ∀ p∈T, RowBand (mask g r (p^s p)) ∨ ColumnBand (mask g r (p^s p))) :
    (markedProduct T s)^2∣minor g ∧ markedProduct T s<g 2 2 := by
  have d : (markedProduct T s)^2∣minor g := by
    rw [markedProduct,←Finset.prod_pow]
    simp only [←pow_mul,Nat.mul_comm _ 2]
    exact DeterminantCredit.combine_primes (fun p => 2*s p) prime fun p pm =>
      unit_band_credit hg (prime p pm) (away p pm) (unit p pm) (band p pm)
  exact ⟨d,lt_of_pow_lt_pow_left₀ 2 (hg.2.1 2 2).le
    ((Int.le_of_dvd (minor_pos_int hg) d).trans_lt (minor_lt_height hg))⟩

/-- The linear product bound includes both dense split bands and the
possible isolated exception at seven, if all selected centers are units. -/
theorem dense_unit_split_bound {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {r : ℤ} (hr : total g=3*r) (T : Finset ℕ) (s : ℕ → ℕ)
    (prime : ∀ p∈T, p.Prime) (big : ∀ p∈T, 5≤p)
    (sp : ∀ p∈T, 0<s p) (unit : ∀ p∈T, ¬ (p:ℤ)∣r)
    (dense : ∀ p∈T, 6≤(mask g r (p^s p)).card) :
    markedProduct T s<7*g 2 2 := by
  classical
  let exceptional (p : ℕ) := 7≤(mask g r (p^s p)).card
  let E := T.filter exceptional
  let B := T.filter fun p => ¬ exceptional p
  have E7 : markedProduct E s∣7 := exceptional_split_product hg prim hr E s
    (fun p h => prime p (Finset.mem_filter.mp h).1)
    (fun p h => big p (Finset.mem_filter.mp h).1)
    (fun p h => sp p (Finset.mem_filter.mp h).1)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have BP := (unit_band_product hg B s
    (fun p h => prime p (Finset.mem_filter.mp h).1)
    (fun p h => by have := big p (Finset.mem_filter.mp h).1; omega)
    (fun p h => unit p (Finset.mem_filter.mp h).1) (by
      intro p h
      obtain ⟨pm,ne⟩ := Finset.mem_filter.mp h
      let : Fact p.Prime := ⟨prime p pm⟩
      rcases dense_large_prime hg prim hr (big p pm) (sp p pm) (dense p pm) with e|b
      · exact (ne (by unfold exceptional; omega)).elim
      · exact b.2)).2
  have EP : 0 < markedProduct E s := Finset.prod_pos fun p pm =>
    pow_pos (by exact_mod_cast (prime p (Finset.mem_filter.mp pm).1).pos) _
  have fact : markedProduct E s*markedProduct B s=markedProduct T s :=
    Finset.prod_filter_mul_prod_filter_not T exceptional _
  rw [←fact]
  exact (mul_lt_mul_of_pos_left BP EP).trans_le
    (mul_le_mul_of_nonneg_right (Int.le_of_dvd (by decide : (0:ℤ)<7) E7) (hg.2.1 2 2).le)

/-- The coefficient of a constant translation in the ordinary determinant
is the ordinary mixed minor. -/
theorem determinant_translation (g : Grid ℤ) (r : ℤ) :
    (Matrix.of g).det=(Matrix.of (fun i j => g i j-r)).det+r*minor g := by
  simp [Matrix.det_fin_three,minor,m]
  ring

private theorem centered_row_det {g : Grid ℤ} {r : ℤ} {q : ℕ}
    (band : RowBand (mask g r q)) : (q:ℤ)^2 ∣ (Matrix.of (fun i j => g i j-r)).det := by
  obtain ⟨o,h⟩ := band
  let c (i : Fin 3) : ℤ := if i=o then 1 else q
  have div (i j : Fin 3) : c i ∣ g i j-r := by
    by_cases e : i=o
    · simp [c,e]
    · have d := mem_mask.mp (h i j e)
      rw [show g i j-r=-(r-g i j) by ring,dvd_neg,show c i=(q:ℤ) from if_neg e]
      exact d
  let A : Matrix (Fin 3) (Fin 3) ℤ := fun i j => (g i j-r)/c i
  have e : Matrix.of (fun i j => g i j-r) = Matrix.of (fun i j => c i*A i j) := by
    ext i j
    exact (Int.mul_ediv_cancel' (div i j)).symm
  have prod : (∏ i, c i)=(q:ℤ)^2 := by
    fin_cases o <;> simp +decide [c,Fin.prod_univ_three,pow_two]
  rw [e,Matrix.det_mul_column,prod]
  exact dvd_mul_right _ _

theorem unit_band_determinants {g : Grid ℤ} (hg : SortedRootGrid g) {p s : ℕ}
    (hp : p.Prime) (p3 : p≠3) {r : ℤ} (unit : ¬ (p:ℤ)∣r)
    (band : RowBand (mask g r (p^s)) ∨ ColumnBand (mask g r (p^s))) :
    (p:ℤ)^(2*s)∣(Matrix.of g).det ∧ (p:ℤ)^(2*s)∣minor g := by
  have mk := unit_band_credit hg hp p3 unit band
  have centered : ((p^s:ℕ):ℤ)^2∣(Matrix.of (fun i j => g i j-r)).det := by
    rcases band with h|h
    · exact centered_row_det h
    · let gt : Grid ℤ := fun i j => g j i
      have ht : RowBand (mask gt r (p^s)) := by
        obtain ⟨o,ho⟩ := h
        refine ⟨o,fun i j hi => ?_⟩
        have d : ((p^s:ℕ):ℤ) ∣ mark g r (j,i) := mem_mask.mp (ho j i hi)
        exact mem_mask.mpr (show ((p^s:ℕ):ℤ) ∣ mark gt r (i,j) from d)
      rw [←Matrix.det_transpose]
      exact centered_row_det ht
  refine ⟨?_,mk⟩
  rw [determinant_translation g r]
  apply dvd_add _ (mk.mul_left r)
  simpa only [Nat.cast_pow,←pow_mul,Nat.mul_comm s 2] using centered

open WholeSquareDoubleLineCofactorAspect (afterInert)
open WholeSquareTwoAgreementResidual (Eligible)

theorem unit_band_residual_depth {g : Grid ℤ} (hg : SortedRootGrid g)
    {p s : ℕ} [Fact p.Prime] (p3 : p≠3) (noninert : p%3≠2)
    {S : Finset ℕ} (hs : Eligible g S) (out : p∉S) {r : ℤ}
    (unit : ¬ (p:ℤ)∣r)
    (band : RowBand (mask g r (p^s)) ∨ ColumnBand (mask g r (p^s)))
    (depth : padicValInt p (SixGaps.gapProduct g)≤6*s) :
    padicValInt p (afterInert g S)≤2*s := by
  obtain ⟨d,k⟩ := unit_band_determinants hg (Fact.out : p.Prime) p3 unit band
  have vd := ((padicValInt_dvd_iff _ _).mp d).resolve_left (RootDeterminant.det_pos_int hg).ne'
  have vk := ((padicValInt_dvd_iff _ _).mp k).resolve_left (minor_pos_int hg).ne'
  rw [WholeSquareUncreditedGap.Q_depth_axes hg hs noninert out,←ResidualGapProduct.val_gapProduct hg p]
  omega

/-- After both determinant credits, a bounded-depth unit-band packet has
a uniform subquartic bound, even with arbitrarily many selected bands. -/
theorem unit_band_residual_product {g : Grid ℤ} (hg : SortedRootGrid g) {r : ℤ}
    {S : Finset ℕ} (hs : Eligible g S) (T : Finset ℕ) (s : ℕ → ℕ)
    (prime : ∀ p∈T, p.Prime) (split : ∀ p∈T, p%3=1) (out : ∀ p∈T, p∉S)
    (unit : ∀ p∈T, ¬ (p:ℤ)∣r)
    (band : ∀ p∈T, RowBand (mask g r (p^s p)) ∨ ColumnBand (mask g r (p^s p)))
    (depth : ∀ p∈T, padicValInt p (SixGaps.gapProduct g)≤6*s p) :
    (∏ p ∈ T, (p:ℤ)^padicValInt p (afterInert g S)) < (g 2 2)^2 := by
  have p3 (p : ℕ) (pm : p∈T) : p≠3 := by
    have := split p pm
    omega
  have mp : 0 < markedProduct T s := Finset.prod_pos fun p pm =>
    pow_pos (by exact_mod_cast (prime p pm).pos) _
  calc
    _ ≤ ∏ p ∈ T, (p:ℤ)^(2*s p) := by
      apply Finset.prod_le_prod
      · intro p pm
        positivity
      · intro p pm
        let : Fact p.Prime := ⟨prime p pm⟩
        have h := unit_band_residual_depth hg (p3 p pm) (by have := split p pm; omega)
          hs (out p pm) (unit p pm) (band p pm) (depth p pm)
        exact pow_le_pow_right₀ (by exact_mod_cast (prime p pm).one_lt.le) h
    _ = (markedProduct T s)^2 := by
      rw [markedProduct,←Finset.prod_pow]
      simp only [←pow_mul,Nat.mul_comm _ 2]
    _ < _ := pow_lt_pow_left₀ (unit_band_product hg T s prime p3 unit band).2 mp.le (by decide)

#print axioms weighted_product_dvd
#print axioms weighted_product_bound
#print axioms exceptional_product
#print axioms exceptional_split_product
#print axioms unit_band_credit
#print axioms unit_band_product
#print axioms dense_unit_split_bound
#print axioms determinant_translation
#print axioms unit_band_determinants
#print axioms unit_band_residual_depth
#print axioms unit_band_residual_product

end OMA.SemiMagicCubes.WholeSquareCofactorCenterMaskBudget
