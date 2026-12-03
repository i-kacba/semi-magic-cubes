import WholeSquareAxialXiaoCredit

/-! The shared contents of two physical lines can be removed from
the complementary-minor charge of the crossed residual matrix. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialXiaoMinors

open ResearchClaims WholeSquareXiaoHeight WholeSquareXiaoMatching
open WholeSquareXiaoLineGap (physicalResidue rowScore colScore row_product col_product)
open WholeSquareXiaoMarkedBudget (deficit deficit_dvd_charge weight)
open WholeSquareAxialXiaoCredit (strip_coprime_scale strip_dvd_residue)
open WholeSquareTwistMenuDescent (commonRow commonCol)
open WholeSquareTwistMenuDescentStrip (StripIndex retains stripContent strip_contents_coprime)
open WholeSquarePrimitiveFiniteness (candidates)
open scoped BigOperators

private theorem cube_mono : StrictMono (fun x : ℤ => x^3) :=
  Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)

theorem physical_minor (X : Data) (i j : I) :
    minor X.r (j-i) (j+i) =
      (physicalResidue X i (j+1)*physicalResidue X i (j+2))^3 -
      (physicalResidue X (i+1) j*physicalResidue X (i+2) j)^3 := by
  have indices : ∀ i j : I,
      ((j-i+1,j+i+1)=(j+1-i,j+1+i)) ∧
      ((j-i+2,j+i+2)=(j+2-i,j+2+i)) ∧
      ((j-i+1,j+i+2)=(j-(i+2),j+(i+2))) ∧
      ((j-i+2,j+i+1)=(j-(i+1),j+(i+1))) := by decide
  obtain ⟨e₁,e₂,e₃,e₄⟩ := indices i j
  let R (a : I×I) := X.r a.1 a.2
  change (R (j-i+1,j+i+1)*R (j-i+2,j+i+2))^3 -
    (R (j-i+1,j+i+2)*R (j-i+2,j+i+1))^3 = _
  rw [e₁,e₂,e₃,e₄]
  unfold physicalResidue R
  ring

private theorem rotate_product (f : I→ℤ) (i : I) :
    f i*(f (i+1)*f (i+2))=∏ k, f k := by
  rw [Fin.prod_univ_three]
  fin_cases i
  · change f 0*(f 1*f 2)=_; ring
  · change f 1*(f 2*f 0)=_; ring
  · change f 2*(f 0*f 1)=_; ring

theorem zero_implies_line_product {g : Grid ℤ} (hg : g∈candidates) {i j : I}
    (h : minor (gridData hg).r (j-i) (j+i)=0) :
    (∏ k, g i k)=(∏ k, g k j) := by
  let X := gridData hg
  rw [physical_minor] at h
  have eq := cube_mono.injective (sub_eq_zero.mp h)
  rw [row_product hg i,col_product hg j]
  congr 1
  unfold rowScore colScore
  rw [←rotate_product (physicalResidue X i) j,←rotate_product (fun k => physicalResidue X k j) i,eq]

private theorem remaining_index : ∀ i j k : I, i≠j → k≠i → k≠j → k= -(i+j) := by decide

private theorem reorder_product (f : I→ℤ) {i j : I} (ne : i≠j) :
    f i*f j*f (-(i+j))=∏ k, f k := by
  rw [Fin.prod_univ_three]
  fin_cases i <;> fin_cases j
  · contradiction
  · change f 0*f 1*f 2=_; ring
  · change f 0*f 2*f 1=_; ring
  · change f 1*f 0*f 2=_; ring
  · contradiction
  · change f 1*f 2*f 0=_; ring
  · change f 2*f 0*f 1=_; ring
  · change f 2*f 1*f 0=_; ring
  · contradiction

private theorem two_matches {a b : I→ℤ} (ap : ∀ i, 0<a i) (sa : StrictMono a) (sb : StrictMono b)
    (totals : (∏ i, a i)=∏ j, b j) {i j k l : I} (ne : (i,j)≠(k,l))
    (h : a i=b j) (h' : a k=b l) : ∀ n, a n=b n := by
  have ik : i≠k := by
    intro e
    apply ne
    exact Prod.ext e (sb.injective (h.symm.trans (congrArg a e |>.trans h')))
  have jl : j≠l := by
    intro e
    apply ne
    exact Prod.ext (sa.injective (h.trans (congrArg b e |>.trans h'.symm))) e
  have third : a (-(i+k))=b (-(j+l)) := by
    apply mul_left_cancel₀ (mul_ne_zero (ap i).ne' (ap k).ne')
    calc
      _ = ∏ n, a n := reorder_product a ik
      _ = ∏ n, b n := totals
      _ = _ := by rw [←reorder_product b jl,h,h']
  let f (n : I) := if n=i then j else if n=k then l else -(j+l)
  have hf (n : I) : a n=b (f n) := by
    by_cases ei : n=i
    · simpa [f,ei] using h
    · by_cases ek : n=k
      · unfold f
        rw [if_neg ei,if_pos ek,ek]
        exact h'
      · unfold f
        rw [if_neg ei,if_neg ek,remaining_index i k n ik ei ek]
        exact third
  have sf : StrictMono f := by
    intro x y le
    apply sb.lt_iff_lt.mp
    rw [←hf x,←hf y]
    exact sa le
  have f01 : (f 0).val<(f 1).val := sf (show (0:I)<1 by decide)
  have f12 : (f 1).val<(f 2).val := sf (show (1:I)<2 by decide)
  have id (n : I) : f n=n := by
    apply Fin.ext
    have size := (f 2).isLt
    fin_cases n
    · change (f 0).val=0; omega
    · change (f 1).val=1; omega
    · change (f 2).val=2; omega
  intro n
  simpa only [id n] using hf n

private theorem row_asc {g : Grid ℤ} (hg : SortedRootGrid g) :
    StrictMono (fun i => ∏ j, g i j) := by
  intro i k ik
  apply Finset.prod_lt_prod
  · exact fun j _ => hg.2.1 i j
  · exact fun j _ => (hg.2.2.2.1 j ik).le
  · exact ⟨0,Finset.mem_univ _,hg.2.2.2.1 0 ik⟩

private theorem diagonal_match_impossible {g : Grid ℤ} (hg : SortedRootGrid g)
    (h : ∀ i, (∏ j, g i j)=(∏ j, g j i)) : False := by
  let delta (i : I) := (g i 0)^3-(g 0 i)^3
  obtain ⟨i,_,best⟩ := Finset.exists_max_image (Finset.univ : Finset I) delta Finset.univ_nonempty
  have cmp (j : I) : g j i≤g i j := by
    apply cube_mono.le_iff_le.mp
    have hj := best j (Finset.mem_univ j)
    dsimp [delta] at hj
    linarith only [hj,hg.2.2.2.2 i j,hg.2.2.2.2 j i]
  have ne : g (i+1) i≠g i (i+1) := by
    intro e
    exact (show i+1≠i by fin_cases i <;> decide) (hg.1 e).1
  have strict : (∏ j, g j i)<∏ j, g i j := by
    apply Finset.prod_lt_prod
    · exact fun j _ => hg.2.1 j i
    · exact fun j _ => cmp j
    · exact ⟨i+1,Finset.mem_univ _,lt_of_le_of_ne (cmp _) ne⟩
  exact strict.ne (h i).symm

/-- Two distinct zero minors would match all three physical row products
with all three column products, forcing a repeated cell. -/
theorem zero_minor_position_unique {g : Grid ℤ} (hg : g∈candidates) {a b : I×I}
    (h : minor (gridData hg).r (a.2-a.1) (a.2+a.1)=0)
    (h' : minor (gridData hg).r (b.2-b.1) (b.2+b.1)=0) : a=b := by
  by_contra ne
  apply diagonal_match_impossible hg.1
  have tot : (∏ i : I, ∏ j : I, g i j)=(∏ j : I, ∏ i : I, g i j) := Finset.prod_comm
  exact two_matches (fun i => Finset.prod_pos fun j _ => hg.1.2.1 i j) (row_asc hg.1)
    (row_asc (AxialSearch.transpose_grid hg.1)) tot ne
    (zero_implies_line_product hg h) (zero_implies_line_product hg h')

private theorem meets_arms : ∀ (s : StripIndex) (i j : I), retains s i j →
    (retains s i (j+1) ∨ retains s i (j+2)) ∧ (retains s (i+1) j ∨ retains s (i+2) j) := by
  decide +kernel

private theorem strip_dvd_card {g : Grid ℤ} (hg : g∈candidates) {w : ℕ} (s : StripIndex)
    (hd : stripContent g s w) (i j : I) (keep : retains s i j)
    (nn : minor (gridData hg).r (j-i) (j+i)≠0) :
    w^3∣card (gridData hg).r (j-i) (j+i) := by
  let X := gridData hg
  obtain ⟨row,col⟩ := meets_arms s i j keep
  have r : (w:ℤ)∣physicalResidue X i (j+1)*physicalResidue X i (j+2) :=
    row.elim (fun h => dvd_mul_of_dvd_left (strip_dvd_residue hg s hd h) _)
      (fun h => dvd_mul_of_dvd_right (strip_dvd_residue hg s hd h) _)
  have c : (w:ℤ)∣physicalResidue X (i+1) j*physicalResidue X (i+2) j :=
    col.elim (fun h => dvd_mul_of_dvd_left (strip_dvd_residue hg s hd h) _)
      (fun h => dvd_mul_of_dvd_right (strip_dvd_residue hg s hd h) _)
  have d : (w:ℤ)^3∣minor X.r (j-i) (j+i) := by
    rw [physical_minor]
    exact dvd_sub (pow_dvd_pow_of_dvd r 3) (pow_dvd_pow_of_dvd c 3)
  simpa only [card,if_neg nn,Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr d

private theorem all_cards (r : Grid ℤ) :
    (∏ ab : I×I, card r (ab.2-ab.1) (ab.2+ab.1))=charge r := by
  rw [Fintype.prod_prod_type]
  simp only [charge,Fin.prod_univ_three]
  change ((card r 0 0*card r 1 1*card r 2 2)*
    (card r 2 1*card r 0 2*card r 1 0)*
    (card r 1 2*card r 2 0*card r 0 1))=_
  ac_rfl

theorem strip_dvd_charge {g : Grid ℤ} (hg : g∈candidates) {w : ℕ} (s : StripIndex)
    (hd : stripContent g s w) : w^15∣charge (gridData hg).r := by
  let r := (gridData hg).r
  let S := (Finset.univ : Finset (I×I)).filter (fun a => retains s a.1 a.2)
  let T := S.filter (fun a => minor r (a.2-a.1) (a.2+a.1)≠0)
  have sc : S.card=6 := by cases s with
    | inl i => fin_cases i <;> decide +kernel
    | inr j => fin_cases j <;> decide +kernel
  have tc : 5≤T.card := by
    by_cases bad : ∃ a∈S, minor r (a.2-a.1) (a.2+a.1)=0
    · obtain ⟨a,ma,az⟩ := bad
      have sub : S.erase a ⊆ T := by
        intro b mb
        obtain ⟨ne,sb⟩ := Finset.mem_erase.mp mb
        exact Finset.mem_filter.mpr ⟨sb,fun bz => ne (zero_minor_position_unique hg bz az)⟩
      have caps := Finset.card_le_card sub
      rwa [Finset.card_erase_of_mem ma,sc] at caps
    · have eq : T=S := Finset.filter_eq_self.mpr fun a ma z => bad ⟨a,ma,z⟩
      rw [eq,sc]
      decide
  let F (a : I×I) := card r (a.2-a.1) (a.2+a.1)
  have div : w^(3*T.card) ∣ ∏ a ∈ T, F a := by
    rw [pow_mul,← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro a ha
    obtain ⟨keep,nz⟩ := Finset.mem_filter.mp ha
    exact strip_dvd_card hg s hd a.1 a.2 (Finset.mem_filter.mp keep).2 nz
  rw [←all_cards]
  exact ((pow_dvd_pow w (by omega : 15≤3*T.card)).trans div).trans
    (Finset.prod_dvd_prod_of_subset T Finset.univ F T.subset_univ)

def overlapProduct (w : StripIndex→ℕ) : ℕ := ∏ s, w s

theorem overlap_dvd_charge {g : Grid ℤ} (hg : g∈candidates) (w : StripIndex→ℕ)
    (hd : ∀ s, stripContent g s (w s)) : (overlapProduct w)^15∣charge (gridData hg).r := by
  unfold overlapProduct
  rw [←Finset.prod_pow]
  apply Int.natCast_dvd_natCast.mp
  push_cast
  apply Finset.prod_dvd_of_coprime
  · intro s _ t _ ne
    exact (strip_contents_coprime hg.1 hg.2 ne (hd s) (hd t)).pow
  · intro s _
    exact_mod_cast strip_dvd_charge hg s (hd s)

theorem deficit_trimmed {g : Grid ℤ} (hg : g∈candidates) (w : StripIndex→ℕ)
    (hd : ∀ s, stripContent g s (w s)) :
    deficit (gridData hg)*(overlapProduct w)^15 ∣ charge (gridData hg).r := by
  let X := gridData hg
  have cp : (overlapProduct w).Coprime X.P :=
    Nat.coprime_prod_left_iff.mpr fun s _ => strip_coprime_scale hg s (hd s)
  have d : deficit X∣X.P^3 :=
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have cp' := ((cp.pow 15 3).coprime_dvd_right d).symm
  exact cp'.mul_dvd_of_dvd_of_dvd (deficit_dvd_charge X) (overlap_dvd_charge hg w hd)

def sharedContent (g : Grid ℤ) : StripIndex → ℕ
  | .inl r => (WholeSquarePhysicalScale.rowScale g (r+1)).gcd (WholeSquarePhysicalScale.rowScale g (r+2))
  | .inr c => (WholeSquarePhysicalScale.colScale g (c+1)).gcd (WholeSquarePhysicalScale.colScale g (c+2))

private theorem complement_cases : ∀ i j : I, j≠i → j=i+1 ∨ j=i+2 := by decide

theorem sharedContent_spec {g : Grid ℤ} (hg : g∈candidates) (s : StripIndex) :
    stripContent g s (sharedContent g s) := by
  intro i j keep
  have fact := WholeSquarePhysicalScale.cell_factors hg.1 hg.2 i j
  have dr : WholeSquarePhysicalScale.rowScale g i ∣ (g i j).natAbs :=
    ⟨_,by rw [fact,mul_assoc]⟩
  have dc : WholeSquarePhysicalScale.colScale g j ∣ (g i j).natAbs :=
    by rw [fact]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have dd : sharedContent g s ∣ (g i j).natAbs := by
    cases s with
    | inl r =>
      rcases complement_cases r i keep with e|e
      · subst i; exact (Nat.gcd_dvd_left _ _).trans dr
      · subst i; exact (Nat.gcd_dvd_right _ _).trans dr
    | inr c =>
      rcases complement_cases c j keep with e|e
      · subst j; exact (Nat.gcd_dvd_left _ _).trans dc
      · subst j; exact (Nat.gcd_dvd_right _ _).trans dc
  rw [←Int.natAbs_dvd_natAbs]
  simpa only [Int.natAbs_natCast] using dd

theorem shared_trimmed {g : Grid ℤ} (hg : g∈candidates) :
    deficit (gridData hg)*(overlapProduct (sharedContent g))^15 ∣ charge (gridData hg).r :=
  deficit_trimmed hg _ (sharedContent_spec hg)

theorem marked_overlap_height {g : Grid ℤ} (hg : g∈candidates) (w : StripIndex→ℕ)
    (hd : ∀ s, stripContent g s (w s))
    (wp : ∀ s, 0<w s) :
    g 2 2^6*(overlapProduct w:ℤ)^15 < 12*(budget g:ℤ)^15 := by
  let X := gridData hg
  let W : ℤ := overlapProduct w
  have Wp : 0<W := by
    dsimp only [W]
    exact_mod_cast (Finset.prod_pos fun s _ => wp s : 0<overlapProduct w)
  have cut : (deficit X:ℤ)*W^15≤(charge X.r:ℤ) := by
    dsimp only [W]
    exact_mod_cast Nat.le_of_dvd (Data.charge_pos X.r) (deficit_trimmed hg w hd)
  have B : total X.r=(budget g:ℤ) := by
    simp only [total,budget,Nat.cast_prod,X,gridData]
  have wt : 0≤weight X := by
    unfold weight WholeSquareXiaoMarkedBudget.rowPair WholeSquareXiaoMarkedBudget.colPair
    have := X.rpos 0 1
    have := X.rpos 1 2
    have := X.rpos 2 0
    have := X.rpos 1 0
    have := X.rpos 2 2
    positivity
  have bw := WholeSquareXiaoMarkedBudget.weight_le X
  have k := charge_le X.rpos
  calc
    _ < (6*(deficit X:ℤ)*weight X)*W^15 := mul_lt_mul_of_pos_right
      (WholeSquareXiaoMarkedBudget.grid_height hg) (pow_pos Wp 15)
    _ = 6*((deficit X:ℤ)*W^15)*weight X := by ring
    _ ≤ 6*(total X.r)^12*(2*(total X.r)^3) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (cut.trans k) (by decide)) bw wt
        (by positivity)
    _ = _ := by rw [←B]; ring

#print axioms physical_minor
#print axioms zero_minor_position_unique
#print axioms strip_dvd_charge
#print axioms overlap_dvd_charge
#print axioms deficit_trimmed
#print axioms shared_trimmed
#print axioms marked_overlap_height

end OMA.SemiMagicCubes.WholeSquareAxialXiaoMinors
