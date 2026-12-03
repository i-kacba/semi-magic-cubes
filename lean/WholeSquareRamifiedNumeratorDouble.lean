import WholeSquareRamifiedNumeratorDigits

/-! Saturation across the two nonunit columns, including the critical depth. -/
namespace OMA.SemiMagicCubes.WholeSquareRamifiedNumerator

open ResearchClaims WholeSquareMixedMinor WholeSquareMixedDivisors
open WholeSquareRamifiedCofactor WholeSquareRamifiedNonunits
open WholeSquarePairContentHeight WholeSquareLineContentHeight
open WholeSquareInertDoubleLine (DoubleColumn)
open scoped BigOperators

local notation "v" => padicValInt 3

private theorem ordered_depths (d : Fin 3 → ℕ) :
    ∃ i j k, i≠j ∧ i≠k ∧ j≠k ∧ d i≤d j ∧ d j≤d k := by
  by_cases a : d 0≤d 1
  · by_cases b : d 1≤d 2
    · exact ⟨0,1,2,by decide,by decide,by decide,a,b⟩
    · by_cases c : d 0≤d 2
      · exact ⟨0,2,1,by decide,by decide,by decide,c,by omega⟩
      · exact ⟨2,0,1,by decide,by decide,by decide,by omega,a⟩
  · by_cases b : d 0≤d 2
    · exact ⟨1,0,2,by decide,by decide,by decide,by omega,b⟩
    · by_cases c : d 1≤d 2
      · exact ⟨1,2,0,by decide,by decide,by decide,c,by omega⟩
      · exact ⟨2,1,0,by decide,by decide,by decide,by omega,by omega⟩

private theorem enum_labels : ∀ i j k : Fin 3, i≠j → i≠k → j≠k → ∀ l, l=i ∨ l=j ∨ l=k := by
  decide +kernel

private theorem pair_labels : ∀ j k : Fin 3, j≠k → ∃ r : Fin 3,
    ((indexPair r).1=j ∧ (indexPair r).2=k) ∨ ((indexPair r).1=k ∧ (indexPair r).2=j) := by
  decide +kernel

private theorem distinct_pair : ∀ r : Fin 3, ∃ s : Fin 3, r≠s := by decide

private theorem pair_min_sum (d : Fin 3 → ℕ) {i j k : Fin 3} (ij : i≠j) (ik : i≠k)
    (jk : j≠k) (a : d i≤d j) (b : d j≤d k) :
    (∑ r : Fin 3, min (d (indexPair r).1) (d (indexPair r).2))=2*d i+d j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three,indexPair] <;> omega

theorem double_column_fit {g : Grid ℤ} (hg : SortedRootGrid g) {c : Fin 3}
    (h : DoubleColumn 3 g c) : Fits g := by
  let T := SixGaps.transpose g
  let s := complementPair c
  let a := (indexPair s).1
  let b := (indexPair s).2
  let d (i : Fin 3) := min (v (g i a)) (v (g i b))
  let μ (r : Fin 3) := min (d (indexPair r).1) (d (indexPair r).2)
  let C := v (SixGaps.gap T s)
  let e (r : Fin 3) := v (SixGaps.gap g r)
  let W (r : Fin 3) := ∑ j, v (step g r j)
  let H (i : Fin 3) := v (step T s i)
  have ht : SortedRootGrid T := AxialSearch.transpose_grid hg
  have ac : a≠c := (omit_ne c).1
  have bc : b≠c := (omit_ne c).2
  have ab : a≠b := (ordered s).ne
  have layout (i j : Fin 3) : (3:ℤ)∣g i j ↔ j≠c := by simpa using h i j
  have unit (i : Fin 3) : ¬ (3:ℤ)∣g i c := fun p => ((h i c).mp p) rfl
  obtain ⟨i,j,k,ij,ik,jk,ijv,jkv⟩ := ordered_depths d
  let t := d i
  let L := d j
  let M := d k
  have lo (l : Fin 3) : t≤d l := by
    rcases enum_labels i j k ij ik jk l with rfl|rfl|rfl
    · exact le_rfl
    · exact ijv
    · exact ijv.trans jkv
  have hi (l : Fin 3) : d l≤M := by
    rcases enum_labels i j k ij ik jk l with rfl|rfl|rfl
    · exact ijv.trans jkv
    · exact jkv
    · exact le_rfl
  have tpos : 1≤t := le_min (depth_pos (hg.2.1 i a).ne' ((h i a).mpr ac))
    (depth_pos (hg.2.1 i b).ne' ((h i b).mpr bc))
  have tL : t≤L := ijv
  have LM : L≤M := jkv
  have mulow (r : Fin 3) : t≤μ r := le_min (lo _) (lo _)
  have muhigh (r : Fin 3) : μ r≤M := (min_le_left _ _).trans (hi _)
  have sumμ : (∑ r, μ r)=2*t+L := pair_min_sum d ij ik jk ijv jkv
  have horizontal (l : Fin 3) : (C=3*d l ∧ H l=d l) ∨
      (3*d l+2≤C ∧ C=H l+2*d l+1 ∧ v (g l a)=v (g l b)) := edge_split ht s l
  have floorC : 3*M≤C := by have := horizontal k; omega
  have unit_step (r : Fin 3) : e r≤v (step g r c)+1 := by
    have t := (edge_floor hg r c).2.2
    have z : edgeDepth g r c=0 := by simp [edgeDepth,unit_depth_zero (unit _)]
    rw [z] at t
    simpa [e] using t
  have mu_eq (r : Fin 3) : μ r=min (edgeDepth g r a) (edgeDepth g r b) := by
    dsimp [μ,d,edgeDepth]
    omega
  have floorE (r : Fin 3) : 3*μ r≤e r := by
    have f := edge_floor hg r a
    rw [mu_eq]
    dsimp only [e]
    omega
  have all_steps (r l : Fin 3) : μ r≤v (step g r l) := by
    by_cases lc : l=c
    · subst l
      have a := unit_step r
      have p := floorE r
      omega
    · rw [mu_eq]
      rcases other_eq c l lc with rfl|rfl
      · exact (min_le_left _ _).trans (edge_floor hg r a).1
      · exact (min_le_right _ _).trans (edge_floor hg r b).1
  have mixed (r q : Fin 3) : (3:ℤ)^t∣(rect g r q).mixed := by
    rw [mixed_eq_steps]
    exact dvd_sub (depth_dvd ((mulow r).trans (all_steps r _)))
      (depth_dvd ((mulow r).trans (all_steps r _)))
  have K_of_h {x : ℕ} (hx : ∀ l, x≤H l) : t+x≤v (minor g) := by
    rw [←minor_transpose g]
    apply depth_le (minor_pos_int ht).ne'
    rw [add_comm,pow_add]
    exact minor_credit s (fun l => depth_dvd (hx l))
      (fun r q => by rw [mixed_transpose]; exact mixed q r)
  have D_of_v {r : Fin 3} {x : ℕ} (hx : ∀ l, x≤v (step g r l)) :
      t+x≤v (Matrix.of g).det := by
    obtain ⟨q,rq⟩ := distinct_pair r
    rw [add_comm]
    exact pair_det_depth hg rq hx (fun l => (mulow q).trans (all_steps q l))
  have Dbase : t+L≤v (Matrix.of g).det := by
    obtain ⟨r,h⟩ := pair_labels j k jk
    have f : μ r=L := by
      rcases h with ⟨x,y⟩|⟨x,y⟩
      · simp only [μ,x,y,min_eq_left jkv,L]
      · simp only [μ,x,y,min_eq_right jkv,L]
    exact D_of_v (fun l => f ▸ all_steps r l)
  have two_axis : gaps T=C := by
    apply sum_gap_single
    intro r rs
    apply mixed_gap_zero (j:=0) ht
    rcases contains c r rs with l|u
    · change ((3:ℤ)∣g 0 (indexPair r).1)≠((3:ℤ)∣g 0 (indexPair r).2)
      rw [layout,layout,l]
      simp [show (indexPair r).2≠c by rw [←l]; exact (ordered r).ne.symm]
    · change ((3:ℤ)∣g 0 (indexPair r).1)≠((3:ℤ)∣g 0 (indexPair r).2)
      rw [layout,layout,u]
      simp [show (indexPair r).1≠c by rw [←u]; exact (ordered r).ne]
  have wh : H i+H j+H k≤v (allRootSteps T) := by
    have w := step_sum_le ht s
    change (∑ l, H l)≤_ at w
    rwa [sum_reorder H ij ik jk] at w
  have loss (r : Fin 3) : 2*e r≤W r+μ r+2 := by
    have x := edge_floor hg r a
    have y := edge_floor hg r b
    have z := unit_step r
    rw [show W r=_ from sum_reorder _ ac.symm bc.symm ab,mu_eq]
    dsimp only [e]
    change v (SixGaps.gap g r)≤v (step g r c)+1 at z
    omega
  have good (r : Fin 3) (hyp : edgeDepth g r a=edgeDepth g r b ∨ e r=3*μ r) :
      2*e r≤W r+μ r+1 := by
    have x := edge_floor hg r a
    have y := edge_floor hg r b
    have z := unit_step r
    have f := edge_split hg r a
    have u := mu_eq r
    dsimp only at f
    rw [show W r=_ from sum_reorder _ ac.symm bc.symm ab]
    dsimp only [e] at *
    omega
  have balance {r : Fin 3} (h : 3*μ r<C) : edgeDepth g r a=edgeDepth g r b := by
    let l := (indexPair r).1
    let n := (indexPair r).2
    have upon (u : Fin 3) (q : 3*d u<C) : v (g u a)=d u ∧ v (g u b)=d u := by
      have p := horizontal u
      have e : v (g u a)=v (g u b) := by omega
      simp only [d,e,min_self, and_self]
    change 3*min (d l) (d n)<C at h
    change min (v (g l a)) (v (g n a))=min (v (g l b)) (v (g n b))
    by_cases ln : d l≤d n
    · rw [min_eq_left ln] at h
      obtain ⟨a',b'⟩ := upon l h
      rw [a',b',min_eq_left (ln.trans (min_le_left _ _)),min_eq_left (ln.trans (min_le_right _ _))]
    · have nl : d n≤d l := by omega
      rw [min_eq_right nl] at h
      obtain ⟨a',b'⟩ := upon n h
      rw [a',b',min_eq_right (nl.trans (min_le_left _ _)),min_eq_right (nl.trans (min_le_right _ _))]
  have total_loss {n : ℕ} (p : ∀ r, 2*e r≤W r+μ r+n) :
      2*gaps g≤v (allRootSteps g)+2*t+L+3*n := by
    have u := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => p r)
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,sumμ,
      show (∑ _ : Fin 3, n)=3*n by simp] at u
    change 2*gaps g≤(∑ r, W r)+(2*t+L)+3*n at u
    have z := (val_axis hg).2
    change v (allRootSteps g)=∑ r, W r at z
    omega
  have Vbase := total_loss loss
  have val : v (SixGaps.gapProduct g)=gaps g+C :=
    (ResidualGapProduct.val_gapProduct hg 3).trans (congrArg (gaps g + ·) two_axis)
  unfold Fits
  rw [val,val_steps hg]
  change 2*(gaps g+C)≤v (allRootSteps g)+v (allRootSteps T)+
    2*(v (minor g)+v (Matrix.of g).det)
  clear val two_axis sumμ
  by_cases wide : 3*M<C
  · have jump : 3*M+2≤C := by have := horizontal k; omega
    have F (l : Fin 3) : C=H l+2*d l+1 := by have := horizontal l; have := hi l; omega
    have K := K_of_h (x:=C-(2*M+1)) (fun l => by have := F l; have := hi l; omega)
    have V := total_loss (n:=1) (fun r => good r (Or.inl (balance (by have := muhigh r; omega))))
    have fi := F i
    have fj := F j
    have fk := F k
    change C=H i+2*t+1 at fi
    change C=H j+2*L+1 at fj
    change C=H k+2*M+1 at fk
    omega
  have eqC : C=3*M := by omega
  have hhigh (l : Fin 3) (h : d l=M) : H l=M := by have := horizontal l; omega
  have hlow (l : Fin 3) (h : d l<M) : C=H l+2*d l+1 := by have := horizontal l; omega
  have Kbase := K_of_h (x:=M) (fun l => by
    have h := hi l
    by_cases e : d l=M
    · exact (hhigh l e).ge
    · have := hlow l (by omega); omega)
  have hk : H k=M := hhigh k rfl
  by_cases exists_high : ∃ r, μ r=M ∧ 3*M<e r
  · obtain ⟨r,rr,er⟩ := exists_high
    have deep (l : Fin 3) : M+1≤v (step g r l) := by
      by_cases lc : l=c
      · subst l
        have := unit_step r
        omega
      · have d : M≤edgeDepth g r l := by
          have aa : M≤edgeDepth g r a := by rw [←rr,mu_eq]; exact min_le_left _ _
          have bb : M≤edgeDepth g r b := by rw [←rr,mu_eq]; exact min_le_right _ _
          rcases other_eq c l lc with eq|eq
          · rw [eq]; exact aa
          · rw [eq]; exact bb
        have f := edge_split hg r l
        have n := (edge_floor hg r l).1
        dsimp only [e] at er
        dsimp only at f
        omega
    have D := D_of_v deep
    have K : t+(M+1)≤v (minor g) := by
      apply depth_le (minor_pos_int hg).ne'
      rw [add_comm,pow_add]
      exact minor_credit r (fun l => depth_dvd (deep l)) mixed
    have jM : L=M := by
      by_contra hn
      have unique (l : Fin 3) (h : d l=M) : l=k := by
        rcases enum_labels i j k ij ik jk l with rfl|rfl|rfl
        · change t=M at h
          omega
        · change L=M at h
          contradiction
        · rfl
      have a := unique (indexPair r).1 (by have := hi (indexPair r).1; dsimp only [μ] at rr; omega)
      have b := unique (indexPair r).2 (by have := hi (indexPair r).2; dsimp only [μ] at rr; omega)
      exact (ordered r).ne (a.trans b.symm)
    have hj : H j=M := hhigh j jM
    by_cases tM : t=M
    · have hi : H i=M := hhigh i tM
      omega
    · have fi := hlow i (by change t<M; omega)
      change C=H i+2*t+1 at fi
      omega
  · have V := total_loss (n:=1) (fun r => good r (by
      by_cases rr : μ r=M
      · right
        have a := floorE r
        have b : ¬ 3*M<e r := fun f => exists_high ⟨r,rr,f⟩
        omega
      · exact Or.inl (balance (by have := muhigh r; omega))))
    have tsmall : t<M := by
      by_contra! h
      have all (l : Fin 3) : d l=M := by have := lo l; have := hi l; omega
      obtain ⟨r,deep⟩ := normalized_collision hg (ordered s)
        (fun l => (all l).symm.le.trans (min_le_left _ _))
        (fun l => (all l).symm.le.trans (min_le_right _ _))
        ((congrArg (padicValInt 3) (gap_at ht s 0)).symm.trans eqC)
      exact exists_high ⟨r,by simp [μ,all],deep⟩
    have fi := hlow i tsmall
    change C=H i+2*t+1 at fi
    by_cases jM : L=M
    · have fj : H j=M := hhigh j jM
      omega
    · have fj := hlow j (by change L<M; omega)
      change C=H j+2*L+1 at fj
      omega

#print axioms double_column_fit

end OMA.SemiMagicCubes.WholeSquareRamifiedNumerator
