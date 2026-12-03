import WholeSquareRectangleDefectLedger

/-! Any aligned pair with one shared cell gives a linear height bound. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleDefectLedger

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareRectangleDefectShape
open WholeSquareMixedCubicBand (lo hi)

theorem linear_height {P G M A B u v a b : ℤ}
    (gp : 0<G) (pp : 0<P) (cop : IsCoprime P G)
    (ap : 0<a) (bp : 0<b) (A0 : 1 ≤ A ∧ A ≤ M) (B0 : 1 ≤ B ∧ B ≤ M)
    (u0 : 0 ≤ u ∧ u ≤ M) (v0 : 0 ≤ v ∧ v ≤ M) (ne : u≠v)
    (eq : b*A*(P-G*v)=a*B*(P-G*u)) :
    G ≤ max a b*M ∧ P ≤ max a b*M^2 := by
  let D := max a b
  let U := b*A
  let V := a*B
  have up : 0<U := mul_pos bp (by omega)
  have vp : 0<V := mul_pos ap (by omega)
  have um : U ≤ D*M := mul_le_mul (le_max_right _ _) A0.2 (by omega) (by omega)
  have vm : V ≤ D*M := mul_le_mul (le_max_left _ _) B0.2 (by omega) (by omega)
  have E : (U-V)*P=G*(U*v-V*u) := by dsimp [U,V]; linear_combination eq
  have nz₁ : U-V≠0 := by
    intro same
    have e : U=V := sub_eq_zero.mp same
    have z : G*(U*(v-u))=0 := by linear_combination -E+P*same-G*u*e
    exact (mul_ne_zero gp.ne' (mul_ne_zero up.ne' (sub_ne_zero.mpr ne.symm))) z
  have nz₂ : U*v-V*u≠0 := by
    intro z
    rw [z,mul_zero] at E
    exact mul_ne_zero nz₁ pp.ne' E
  have gd : G ∣ U-V := cop.symm.dvd_of_dvd_mul_right (show G ∣ (U-V)*P from ⟨_,E⟩)
  have pd : P ∣ U*v-V*u := cop.dvd_of_dvd_mul_left
    (show P ∣ G*(U*v-V*u) by rw [←E]; exact dvd_mul_left _ _)
  have low {k n C : ℤ} (d : k ∣ n) (nz : n≠0) (lo : -C ≤ n) (hi : n ≤ C) : k ≤ C := by
    rcases lt_or_gt_of_ne nz with h|h
    · exact (Int.le_of_dvd (neg_pos.mpr h) (dvd_neg.mpr d)).trans (by omega)
    · exact (Int.le_of_dvd h d).trans hi
  have dm : 0 ≤ D*M := by omega
  have uv : U*v ≤ D*M^2 := by rw [pow_two,←mul_assoc]; exact mul_le_mul um v0.2 v0.1 dm
  have vu : V*u ≤ D*M^2 := by rw [pow_two,←mul_assoc]; exact mul_le_mul vm u0.2 u0.1 dm
  have un := mul_nonneg up.le v0.1
  have vn := mul_nonneg vp.le u0.1
  exact ⟨low (C:=D*M) gd nz₁ (by omega) (by omega),low (C:=D*M^2) pd nz₂ (by omega) (by omega)⟩

private theorem axis_cast {g : Grid ℤ} (hg : SortedRootGrid g) (e : Box) :
    (axisProduct g e : ℚ) = (rowGap g e.1 : ℚ)*(colGap g e.2 : ℚ) := by
  unfold axisProduct
  rw [←Int.cast_natCast,Int.natAbs_of_nonneg (mul_pos (row_pos hg e.1) (col_pos hg e.2)).le, Int.cast_mul]

private theorem root_cast {g : Grid ℤ} (hg : SortedRootGrid g) (e : Box) :
    (oppositeProduct g e : ℚ) =
      (g (upperRight e).1 (upperRight e).2 : ℚ)*g (lowerLeft e).1 (lowerLeft e).2 := by
  unfold oppositeProduct
  rw [←Int.cast_natCast,Int.natAbs_of_nonneg (mul_pos (hg.2.1 (upperRight e).1 (upperRight e).2)
    (hg.2.1 (lowerLeft e).1 (lowerLeft e).2)).le, Int.cast_mul]

/-- At the two shared-cell pairs in each row band, the second factor is
a ratio of individual roots. -/
theorem row_form {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    proportion g (i,0) (i,1) =
      ((colGap g 0:ℚ)/colGap g 1)*((g (hi i) 0:ℚ)/g (hi i) 1)^3 ∧
    proportion g (i,2) (i,1) =
      ((colGap g 2:ℚ)/colGap g 1)*((g (lo i) 2:ℚ)/g (lo i) 1)^3 := by
  have rn : (rowGap g i : ℚ)≠0 := by exact_mod_cast (row_pos hg i).ne'
  have hn : (colGap g 1 : ℚ)≠0 := by exact_mod_cast (col_pos hg 1).ne'
  have cell (i j : Fin 3) : (g i j : ℚ)≠0 := by exact_mod_cast (hg.2.1 i j).ne'
  constructor
  · rw [proportion_eq hg,axis_cast hg,axis_cast hg,root_cast hg,root_cast hg]
    change (((rowGap g i:ℚ)*colGap g 0)/((rowGap g i:ℚ)*colGap g 1))*
      (((g (lo i) 2:ℚ)*g (hi i) 0)/((g (lo i) 2:ℚ)*g (hi i) 1))^3 = _
    rw [mul_div_mul_left _ _ rn, mul_div_mul_left _ _ (cell (lo i) 2)]
  · rw [proportion_eq hg,axis_cast hg,axis_cast hg,root_cast hg,root_cast hg]
    change (((rowGap g i:ℚ)*colGap g 2)/((rowGap g i:ℚ)*colGap g 1))*
      (((g (lo i) 2:ℚ)*g (hi i) 0)/((g (lo i) 1:ℚ)*g (hi i) 0))^3 = _
    rw [mul_div_mul_left _ _ rn, mul_div_mul_right _ _ (cell (hi i) 0)]

private theorem col_gcd_dvd (g : Grid ℤ) (i : Fin 3) : gapGcd g ∣ colGap g i := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [gapGcd,Int.natAbs_natCast]
  exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))

private theorem col_gap_upper {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    colGap g i ≤ g 2 2 ^ 3-g 0 0 ^ 3 := by
  let mono : Monotone (fun z : ℤ => z^3) := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
  exact sub_le_sub
    (mono (((hg.2.2.1 0).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by decide))))
    (mono ((hg.2.2.1 0).monotone (by omega)))

private theorem rational_integers {q : ℚ} (p : 0<q) :
    0<q.num ∧ 0<(q.den:ℤ) ∧ (height q:ℤ)=max q.num (q.den:ℤ) := by
  have n := Rat.num_pos.mpr p
  refine ⟨n,by exact_mod_cast q.den_pos,?_⟩
  simp [height,Int.natAbs_of_nonneg n.le]

/-- Exact normalization of the two remaining gaps and cells on a row
band, with the increased lower bound and the shared-cell upper bound. -/
theorem row_budgets {g : Grid ℤ} (hg : g ∈ candidates) (i j : Fin 3) (jne : j≠1) :
    ∃ M : ℤ, 0<M ∧ gapGcd g*M=g 2 2 ^ 3-g 0 0 ^ 3 ∧
      gapGcd g ≤ (height (proportion g (i,j) (i,1)):ℤ)*M ∧
      g 2 2 ^ 3 ≤ (height (proportion g (i,j) (i,1)):ℤ)*M^2 ∧
      (height (proportion g (i,j) (i,1)):ℤ) ≤ M*g 2 2 ^ 3 := by
  let e : Box := (i,j)
  let f : Box := (i,1)
  have ef : e≠f := fun h => jne (congrArg Prod.snd h)
  obtain ⟨t⟩ := shape hg ef
  let G := t.G
  let M := t.M
  let P := g 2 2 ^ 3
  let A := colGap g j/G
  let B := colGap g 1/G
  let u := if j=0 then t.v else t.u
  let v := if j=0 then t.x else t.w
  let X := if j=0 then g (hi i) 0 else g (lo i) 2
  let Y := if j=0 then g (hi i) 1 else g (lo i) 1
  have gp : 0<G := t.G_pos
  have pp : 0<P := pow_pos (hg.1.2.1 2 2) 3
  have c (k : Fin 3) : G ∣ colGap g k := by
    change t.G ∣ colGap g k
    rw [t.G_eq]
    exact col_gcd_dvd g k
  have aa : G*A=colGap g j := Int.mul_ediv_cancel' (c j)
  have bb : G*B=colGap g 1 := Int.mul_ediv_cancel' (c 1)
  have lim (k : Fin 3) (s : ℤ) (h : G*s=colGap g k) : 1 ≤ s ∧ s ≤ M := by
    have p := pos_of_mul_pos_right (h ▸ col_pos hg.1 k) gp.le
    have l : G*s ≤ G*M := by rw [h]; exact (col_gap_upper hg.1 k).trans_eq t.width.symm
    exact ⟨by omega,(mul_le_mul_iff_right₀ gp).mp l⟩
  have ub : 0 ≤ u ∧ u ≤ M := by
    dsimp [u,M]
    split <;> first | exact t.v_bounds | exact t.u_bounds
  have vb : 0 ≤ v ∧ v ≤ M := by
    dsimp [v,M]
    split <;> first | exact t.x_bounds | exact t.w_bounds
  have pos (i j : Fin 3) : 0<g i j := hg.1.2.1 i j
  have top (i j : Fin 3) : g i j ≤ g 2 2 :=
    ((hg.1.2.2.1 i).monotone (by omega)).trans ((hg.1.2.2.2.1 2).monotone (by omega))
  have Xp : 0<X := by dsimp [X]; split <;> apply pos
  have Yp : 0<Y := by dsimp [Y]; split <;> apply pos
  have Xt : X ≤ g 2 2 := by dsimp [X]; split <;> apply top
  have Yt : Y ≤ g 2 2 := by dsimp [Y]; split <;> apply top
  have Xeq : P-G*v=X^3 := by
    dsimp [P,G,v,X]
    split
    · exact t.x_cube
    · exact t.w_cube
  have Yeq : P-G*u=Y^3 := by
    dsimp [P,G,u,Y]
    split
    · rename_i h
      have cv := t.v_cube
      change g 2 2 ^ 3-t.G*t.v=(g (hi i) (lo j))^3 at cv
      rwa [h] at cv
    · rename_i h
      have j2 : j=2 := by fin_cases j <;> simp_all
      have cu := t.u_cube
      change g 2 2 ^ 3-t.G*t.u=(g (lo i) (hi j))^3 at cu
      rwa [j2] at cu
  have uv : u≠v := by
    intro z
    have eq : Y^3=X^3 := by rw [←Yeq,←Xeq,z]
    have eq' := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective eq
    dsimp [X,Y] at eq'
    split at eq'
    · exact (ne_of_gt (hg.1.2.2.1 (hi i) (by decide : (0:Fin 3)<1))) eq'
    · exact (ne_of_lt (hg.1.2.2.1 (lo i) (by decide : (1:Fin 3)<2))) eq'
  have raw : proportion g (i,j) (i,1)=((colGap g j:ℚ)/colGap g 1)*((X:ℚ)/Y)^3 := by
    have r := row_form hg.1 i
    fin_cases j
    · exact r.1
    · exact (jne rfl).elim
    · exact r.2
  have Q : proportion g (i,j) (i,1)=((A:ℚ)/B)*((X:ℚ)/Y)^3 := by
    have a : (colGap g j:ℚ)=(G:ℚ)*A := by exact_mod_cast aa.symm
    have b : (colGap g 1:ℚ)=(G:ℚ)*B := by exact_mod_cast bb.symm
    rw [raw,a,b,mul_div_mul_left _ _ (by exact_mod_cast gp.ne')]
  let q := proportion g (i,j) (i,1)
  have qp : 0<q := by
    rw [show q=proportion g (i,j) (i,1) from rfl,Q]
    have A0 := (lim j A aa).1
    have B0 := (lim 1 B bb).1
    have ap : 0<(A:ℚ) := by exact_mod_cast (show 0<A by omega)
    have bp : 0<(B:ℚ) := by exact_mod_cast (show 0<B by omega)
    have xp : 0<(X:ℚ) := by exact_mod_cast Xp
    have yp : 0<(Y:ℚ) := by exact_mod_cast Yp
    positivity
  obtain ⟨an,bn,hn⟩ := rational_integers qp
  have eq : (q.den:ℤ)*A*(P-G*v)=q.num*B*(P-G*u) := by
    rw [Xeq,Yeq]
    apply Int.cast_injective (α:=ℚ)
    push_cast
    have e : (q.num:ℚ)/q.den=((A:ℚ)*(X:ℚ)^3)/((B:ℚ)*(Y:ℚ)^3) := calc
      _ = q := Rat.num_div_den q
      _ = _ := by change proportion g (i,j) (i,1)=_; rw [Q,div_pow,div_mul_div_comm]
    have Bp : 0<B := by have := (lim 1 B bb).1; omega
    have d1 : (B:ℚ)≠0 := by exact_mod_cast Bp.ne'
    have d2 : (Y:ℚ)≠0 := by exact_mod_cast Yp.ne'
    have d3 : (q.den:ℚ)≠0 := by exact_mod_cast q.den_ne_zero
    have h := (div_eq_div_iff d3 (mul_ne_zero d1 (pow_ne_zero _ d2))).mp e
    linear_combination -h
  have h := linear_height gp pp t.coprime an bn (lim j A aa) (lim 1 B bb) ub vb uv eq
  rw [←hn] at h
  have hcap : (height q:ℤ) ≤ M*P := by
    let a := (A*X^3).natAbs
    let b := (B*Y^3).natAbs
    have ap : 0<A*X^3 := mul_pos (by have := (lim j A aa).1; omega) (pow_pos Xp 3)
    have bp : 0<B*Y^3 := mul_pos (by have := (lim 1 B bb).1; omega) (pow_pos Yp 3)
    have ae : (a:ℤ)=A*X^3 := Int.natAbs_of_nonneg ap.le
    have be : (b:ℤ)=B*Y^3 := Int.natAbs_of_nonneg bp.le
    have eqQ : q=(a:ℚ)/b := by
      have a' : (a:ℚ)=(A:ℚ)*(X:ℚ)^3 := by exact_mod_cast ae
      have b' : (b:ℚ)=(B:ℚ)*(Y:ℚ)^3 := by exact_mod_cast be
      change proportion g (i,j) (i,1)=_
      rw [Q,a',b',div_pow,div_mul_div_comm]
    have bp' : 0<b := Int.natAbs_pos.mpr bp.ne'
    have id : height q * a.gcd b=max a b := by rw [eqQ,height_balance bp']
    have le : height q ≤ max a b := by
      rw [←id]
      exact Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_right _ bp')
    have z : (height q:ℤ) ≤ max (A*X^3) (B*Y^3) := by
      have e : (height q:ℤ) ≤ max (a:ℤ) (b:ℤ) := by exact_mod_cast le
      rwa [ae,be] at e
    exact z.trans (max_le
      (mul_le_mul (lim j A aa).2 (pow_le_pow_left₀ Xp.le Xt 3) (pow_nonneg Xp.le 3) t.M_pos.le)
      (mul_le_mul (lim 1 B bb).2 (pow_le_pow_left₀ Yp.le Yt 3) (pow_nonneg Yp.le 3) t.M_pos.le))
  refine ⟨M,t.M_pos,?_,?_,h.2,hcap⟩
  · rw [← t.G_eq]; exact t.width
  · rw [← t.G_eq]; exact h.1

theorem row_large_gcd {g : Grid ℤ} (hg : g ∈ candidates) (i j : Fin 3) (jne : j≠1)
    (large : g 2 2 ^ 2 ≤ gapGcd g) :
    g 2 2 < (height (proportion g (i,j) (i,1)):ℤ) := by
  obtain ⟨M,mp,wm,gl,_,_⟩ := row_budgets hg i j jne
  let Z := g 2 2
  have zp : 0<Z := hg.1.2.1 2 2
  have sm : M<Z := by
    by_contra! h
    have e : Z^2*Z ≤ gapGcd g*M := mul_le_mul large h zp.le (le_trans (sq_nonneg Z) large)
    rw [wm] at e
    have p := pow_pos (hg.1.2.1 0 0) 3
    dsimp [Z] at e
    nlinarith
  by_contra! h
  have e : (height (proportion g (i,j) (i,1)):ℤ)*M < Z^2 := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_right h mp.le).trans_lt (mul_lt_mul_of_pos_left sm zp)
  exact (not_lt_of_ge (large.trans gl)) e

private def transpose (g : Grid ℤ) : Grid ℤ := fun i j => g j i

private theorem transpose_mem {g : Grid ℤ} (hg : g ∈ candidates) : transpose g ∈ candidates :=
  ⟨AxialSearch.transpose_grid hg.1,fun p hp h => hg.2 p hp (fun i j => h j i)⟩

private theorem transpose_gcd (g : Grid ℤ) : gapGcd (transpose g)=gapGcd g := by
  unfold gapGcd
  congr 1
  exact Nat.gcd_comm _ _

private theorem transpose_proportion {g : Grid ℤ} (hg : SortedRootGrid g) (i j k l : Fin 3) :
    proportion (transpose g) (i,j) (k,l)=proportion g (j,i) (l,k) := by
  have ht : SortedRootGrid (transpose g) := AxialSearch.transpose_grid hg
  have a (i j : Fin 3) : axisProduct (transpose g) (i,j)=axisProduct g (j,i) := by
    unfold axisProduct rowGap colGap transpose
    congr 1
    exact mul_comm _ _
  have b (i j : Fin 3) : oppositeProduct (transpose g) (i,j)=oppositeProduct g (j,i) := by
    unfold oppositeProduct upperRight lowerLeft transpose
    congr 1
    exact mul_comm _ _
  rw [proportion_eq ht,proportion_eq hg,a,a,b,b]

theorem column_budgets {g : Grid ℤ} (hg : g ∈ candidates) (i j : Fin 3) (jne : j≠1) :
    ∃ M : ℤ, 0<M ∧ gapGcd g*M=g 2 2 ^ 3-g 0 0 ^ 3 ∧
      gapGcd g ≤ (height (proportion g (j,i) (1,i)):ℤ)*M ∧
      g 2 2 ^ 3 ≤ (height (proportion g (j,i) (1,i)):ℤ)*M^2 ∧
      (height (proportion g (j,i) (1,i)):ℤ) ≤ M*g 2 2 ^ 3 := by
  simpa only [transpose_gcd,transpose_proportion hg.1,transpose] using
    row_budgets (transpose_mem hg) i j jne

theorem column_large_gcd {g : Grid ℤ} (hg : g ∈ candidates) (i j : Fin 3) (jne : j≠1)
    (large : g 2 2 ^ 2 ≤ gapGcd g) :
    g 2 2 < (height (proportion g (j,i) (1,i)):ℤ) := by
  have h : (transpose g) 2 2 ^ 2 ≤ gapGcd (transpose g) := by rw [transpose_gcd]; exact large
  simpa only [transpose_proportion hg.1,transpose] using row_large_gcd (transpose_mem hg) i j jne h

#print axioms linear_height
#print axioms row_form
#print axioms row_budgets
#print axioms row_large_gcd
#print axioms column_budgets
#print axioms column_large_gcd

end OMA.SemiMagicCubes.WholeSquareRectangleDefectLedger
