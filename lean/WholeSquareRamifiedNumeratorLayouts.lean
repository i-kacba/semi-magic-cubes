import WholeSquareRamifiedNumeratorEdges

/-! Saturation at three for the unit, single-line and two-block layouts. -/
namespace OMA.SemiMagicCubes.WholeSquareRamifiedNumerator

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight WholeSquareLineContentHeight
open WholeSquareRamifiedCofactor WholeSquareRamifiedNonunits
open scoped BigOperators

local notation "v" => padicValInt 3

private theorem open_upper {g : Grid ℤ} (hg : SortedRootGrid g) {r j : Fin 3}
    (h : OpenEdge (fun i j => (3:ℤ)∣g i j) r j) :
    v (SixGaps.gap g r)≤v (step g r j)+1 := by
  have zero : edgeDepth g r j=0 := by
    rcases h with hu|hu <;> simp [edgeDepth,unit_depth_zero hu]
  have d := (edge_floor hg r j).2.2
  omega

private theorem pair_upper {g : Grid ℤ} (hg : SortedRootGrid g) {r a b c : Fin 3}
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (ha : OpenEdge (fun i j => (3:ℤ)∣g i j) r a)
    (hb : OpenEdge (fun i j => (3:ℤ)∣g i j) r b) {d : ℕ}
    (hc : d≤v (step g r c)) :
    2*v (SixGaps.gap g r)+d≤(∑ j, v (step g r j))+2 := by
  rw [sum_reorder _ ab ac bc]
  have ha := open_upper hg ha
  have hb := open_upper hg hb
  omega

theorem units_fit {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (3:ℤ)∣g i j) :
    Fits g := by
  let t := AllGapDeterminant.threeCredit g
  have k : t≤v (minor g) := depth_le (minor_pos_int hg).ne' (WholeSquareThreeMixed.three_credit hg hu)
  have d : t≤v (Matrix.of g).det := by
    apply depth_le (RootDeterminant.det_pos_int hg).ne'
    simpa only [t,AllGapDeterminant.threeCredit,if_pos hu,Fin.prod_univ_three,Fin.sum_univ_three,pow_add]
      using (ThreeGapDeterminant.sorted_grid_credit hg hu)
  have z (f : Grid ℤ) (hf : SortedRootGrid f) (units : ∀ i j, ¬ (3:ℤ)∣f i j) (r : Fin 3) :
      v (SixGaps.gap f r)≤2*(v (SixGaps.gap f r)-1) := by
    have e := edge_split hf r 0
    have a : edgeDepth f r 0=0 := by simp [edgeDepth,unit_depth_zero (units _ _)]
    dsimp only at e
    rw [a] at e
    omega
  have s (f : Grid ℤ) (hf : SortedRootGrid f) (units : ∀ i j, ¬ (3:ℤ)∣f i j) :
      gaps f≤2*(∑ r, (v (SixGaps.gap f r)-1)) := by
    rw [gaps,Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => z f hf units r
  have A := s g hg hu
  have B := s (SixGaps.transpose g) (AxialSearch.transpose_grid hg) (fun i j => hu j i)
  have e : v (SixGaps.gapProduct g)=gaps g+gaps (SixGaps.transpose g) := ResidualGapProduct.val_gapProduct hg 3
  have f : t=(∑ r, (v (SixGaps.gap g r)-1)) + (∑ r, (v (SixGaps.gap (SixGaps.transpose g) r)-1)) := by
    simp [t,AllGapDeterminant.threeCredit,hu]
  unfold Fits
  omega

theorem single_row_fit {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3)
    (h : ∀ i j, (3:ℤ)∣g i j ↔ i=r) : Fits g := by
  let q := complementPair r
  let a := (indexPair q).1
  let b := (indexPair q).2
  have ar : a≠r := (omit_ne r).1
  have br : b≠r := (omit_ne r).2
  have ab : a≠b := (ordered q).ne
  have z : gaps g=v (SixGaps.gap g q) := by
    apply sum_gap_single
    intro s sq
    apply mixed_gap_zero (j:=0) hg
    rcases contains r s sq with l|u
    · rw [l,h,h]
      simp [show (indexPair s).2≠r by rw [←l]; exact (ordered s).ne.symm]
    · rw [u,h,h]
      simp [show (indexPair s).1≠r by rw [←u]; exact (ordered s).ne]
  have A : 2*gaps g≤v (allRootSteps g)+2 := by
    rw [z]
    have t := pair_upper hg (r:=q) (a:=0) (b:=1) (c:=2) (by decide) (by decide) (by decide)
      (Or.inl (fun d => ar ((h _ _).mp d))) (Or.inl (fun d => ar ((h _ _).mp d)))
      (Nat.zero_le (v (step g q 2)))
    have u := step_sum_le hg q
    omega
  have ht : SortedRootGrid (SixGaps.transpose g) := AxialSearch.transpose_grid hg
  have one (s : Fin 3) : 2*v (SixGaps.gap (SixGaps.transpose g) s)≤
      (∑ j, v (step (SixGaps.transpose g) s j))+1 := by
    have d : 1≤v (step (SixGaps.transpose g) s r) := by
      apply depth_pos (step_pos ht s r).ne'
      exact dvd_sub ((h r _).mpr rfl) ((h r _).mpr rfl)
    have u := pair_upper ht (r:=s) ab ar br
      (Or.inl (fun d => ar ((h _ _).mp d))) (Or.inl (fun d => br ((h _ _).mp d))) d
    change 2*v (SixGaps.gap (SixGaps.transpose g) s)+1≤
      (∑ j, v (step (SixGaps.transpose g) s j))+2 at u
    omega
  have B : 2*gaps (SixGaps.transpose g)≤v (allRootSteps (SixGaps.transpose g))+3 := by
    have t := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => one s)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← (val_axis ht).2,
      show (∑ _ : Fin 3, (1:ℕ))=3 by decide +kernel] at t
    exact t
  exact fit_of_axes hg A B (by have := minor_two hg; have := det_one hg; omega)

private theorem four_axis {g : Grid ℤ} (hg : SortedRootGrid g) (r c : Fin 3)
    (h : ∀ i j, (3:ℤ)∣g i j ↔ (i=r ∧ j≠c) ∨ (i≠r ∧ j=c)) :
    2*gaps g≤v (allRootSteps g)+2 := by
  let q := complementPair r
  let a := (indexPair (complementPair c)).1
  let b := (indexPair (complementPair c)).2
  have ac : a≠c := (omit_ne c).1
  have bc : b≠c := (omit_ne c).2
  have ab : a≠b := (ordered (complementPair c)).ne
  have z : gaps g=v (SixGaps.gap g q) := by
    apply sum_gap_single
    intro s sq
    apply mixed_gap_zero (j:=a) hg
    rcases contains r s sq with l|u
    · rw [h,h,l]
      simp [ac,show (indexPair s).2≠r by rw [←l]; exact (ordered s).ne.symm]
    · rw [h,h,u]
      simp [ac,show (indexPair s).1≠r by rw [←u]; exact (ordered s).ne]
  have o (j : Fin 3) (jc : j≠c) : OpenEdge (fun i j => (3:ℤ)∣g i j) q j :=
    Or.inl (fun d => by have := (h _ _).mp d; simp [(omit_ne r).1,jc,q] at this)
  rw [z]
  have e := pair_upper hg (r:=q) ab ac bc (o a ac) (o b bc) (Nat.zero_le (v (step g q c)))
  have w := step_sum_le hg q
  omega

theorem four_fit {g : Grid ℤ} (hg : SortedRootGrid g) (h : FourSupport g) : Fits g := by
  obtain ⟨r,c,h⟩ := h
  have B := four_axis (g:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) c r
    (fun i j => by simpa only [and_comm,or_comm,SixGaps.transpose] using h j i)
  exact fit_of_axes hg (four_axis hg r c h) B (by have := minor_two hg; omega)

private theorem five_axis {g : Grid ℤ} (hg : SortedRootGrid g) (r c : Fin 3)
    (h : ∀ i j, (3:ℤ)∣g i j ↔ (i=r ∧ j=c) ∨ (i≠r ∧ j≠c)) {t : ℕ}
    (bound : ∀ i j, i≠r → j≠c → t≤v (g i j))
    (hit : ∃ i j, i≠r ∧ j≠c ∧ v (g i j)=t) :
    2*gaps g≤v (allRootSteps g)+t+2 := by
  let q := complementPair r
  have q1 : (indexPair q).1≠r := (omit_ne r).1
  have q2 : (indexPair q).2≠r := (omit_ne r).2
  have z : gaps g=v (SixGaps.gap g q) := by
    apply sum_gap_single
    intro s sq
    apply mixed_gap_zero (j:=c) hg
    rcases contains r s sq with l|u
    · rw [h,h,l]
      simp [show (indexPair s).2≠r by rw [←l]; exact (ordered s).ne.symm]
    · rw [h,h,u]
      simp [show (indexPair s).1≠r by rw [←u]; exact (ordered s).ne]
  obtain ⟨i,j,ir,jc,hit⟩ := hit
  obtain ⟨k,jk,kc⟩ : ∃ k : Fin 3, j≠k ∧ k≠c := by
    revert jc
    change j≠c → ∃ k : Fin 3, j≠k ∧ k≠c
    fin_cases j <;> fin_cases c <;> decide
  have val (l : Fin 3) (lc : l≠c) : t≤edgeDepth g q l :=
    le_min (bound _ _ q1 lc) (bound _ _ q2 lc)
  have eq : edgeDepth g q j=t := by
    apply le_antisymm _ (val j jc)
    rcases other_eq r i ir with l|u
    · exact (min_le_left _ _).trans (show v (g (indexPair q).1 j)≤t by simpa only [l] using hit.le)
    · exact (min_le_right _ _).trans (show v (g (indexPair q).2 j)≤t by simpa only [u] using hit.le)
  have e := edge_floor hg q j
  have f := edge_floor hg q k
  have o := open_upper hg (r:=q) (j:=c) (Or.inl (fun d => by simpa [q1] using (h _ _).mp d))
  rw [eq] at e
  have w := step_sum_le hg q
  rw [sum_reorder _ jc.symm kc.symm jk] at w
  rw [z]
  have vk := val k kc
  omega

theorem five_fit {g : Grid ℤ} (hg : SortedRootGrid g) (h : FiveSupport g) : Fits g := by
  obtain ⟨r,c,h⟩ := h
  let a := (indexPair (complementPair r)).1
  let b := (indexPair (complementPair r)).2
  let u := (indexPair (complementPair c)).1
  let w := (indexPair (complementPair c)).2
  have ar : a≠r := (omit_ne r).1
  have br : b≠r := (omit_ne r).2
  have uc : u≠c := (omit_ne c).1
  have wc : w≠c := (omit_ne c).2
  let t := min (min (v (g a u)) (v (g a w))) (min (v (g b u)) (v (g b w)))
  have low (i j : Fin 3) (ir : i≠r) (jc : j≠c) : t≤v (g i j) := by
    rcases other_eq r i ir with e|e <;> rcases other_eq c j jc with f|f <;> rw [e,f]
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hit : ∃ i j, i≠r ∧ j≠c ∧ v (g i j)=t := by
    have e : t=v (g a u) ∨ t=v (g a w) ∨ t=v (g b u) ∨ t=v (g b w) := by dsimp only [t]; omega
    rcases e with e|e|e|e
    · exact ⟨a,u,ar,uc,e.symm⟩
    · exact ⟨a,w,ar,wc,e.symm⟩
    · exact ⟨b,u,br,uc,e.symm⟩
    · exact ⟨b,w,br,wc,e.symm⟩
  have tp : 1≤t := by
    obtain ⟨i,j,ir,jc,e⟩ := hit
    rw [←e]
    exact depth_pos (hg.2.1 i j).ne' ((h i j).mpr (Or.inr ⟨ir,jc⟩))
  let q := complementPair r
  have strong (j : Fin 3) : t≤v (step g q j) := by
    by_cases jc : j=c
    · subst j
      have ea := edge_floor hg q u
      have la : t≤edgeDepth g q u := le_min (low a u ar uc) (low b u br uc)
      have ec := open_upper hg (r:=q) (j:=c) (Or.inl (fun d => by simpa [ar,q,a] using (h a c).mp d))
      omega
    · exact (le_min (low a j ar jc) (low b j br jc)).trans (edge_floor hg q j).1
  have kk : t+1≤v (minor g) := by
    apply depth_le (minor_pos_int hg).ne'
    rw [pow_add,pow_one]
    exact minor_credit q (fun j => depth_dvd (strong j)) (rect_three hg)
  obtain ⟨i,j,ir,jc,e⟩ := hit
  have B := five_axis (g:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) c r
    (fun i j => by simpa only [and_comm,SixGaps.transpose] using h j i)
    (fun i j ic jr => low j i jr ic) ⟨j,i,jc,ir,e⟩
  have A := five_axis hg r c h low ⟨i,j,ir,jc,e⟩
  apply fit_of_axes (a:=t+2) (b:=t+2) hg
  · simpa only [Nat.add_assoc] using A
  · simpa only [Nat.add_assoc] using B
  · have := det_one hg
    omega

#print axioms units_fit
#print axioms single_row_fit
#print axioms four_fit
#print axioms five_fit

end OMA.SemiMagicCubes.WholeSquareRamifiedNumerator
