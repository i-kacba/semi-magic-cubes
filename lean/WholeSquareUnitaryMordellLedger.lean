import WholeSquareUnitaryCubes

/-! Triangle relations in the common Mordell descent, and the complete
rectangle-product incidence map in the original order. -/
namespace OMA.SemiMagicCubes.WholeSquareUnitaryMordellLedger

open WholeSquareUnitaryCubes
open scoped BigOperators

def transpose (v : Table) : Table := fun i j => v j i

theorem trace_transpose (v : Table) (S : ℚ) (rows : ∀ i, ∑ j, v i j = S)
    (cols : ∀ j, ∑ i, v i j = S) (r c : I) :
    traceTerm (transpose v) c r = traceTerm v r c := by
  rw [chart_of_sums v S rows cols]
  fin_cases r <;> fin_cases c <;>
    simp [traceTerm,pairProduct,chart,transpose,first,second,third] <;> ring

theorem rectangle_transpose (v : Table) (r c : I) :
    rectangle (transpose v) c r = rectangle v r c := by
  unfold rectangle pairProduct transpose
  ring

theorem disc_transpose (v : Table) (S : ℚ) (rows : ∀ i, ∑ j, v i j = S)
    (cols : ∀ j, ∑ i, v i j = S) :
    disc (transpose v) = disc v := by
  have h := common_discriminant (transpose v) S cols rows 0 0
  rw [trace_transpose v S rows cols,rectangle_transpose] at h
  linarith only [h,common_discriminant v S rows cols 0 0]

section Kummer
variable {K : Type*} [Field K] [CharZero K]

def alpha (t s : K) : K := (t+s)/2

/-- The factor 8 relating the integral short model to these factors
is itself a cube. The product identity is valid also in the split case. -/
theorem triangle_product (a b c s : K)
    (h : s^2 + 4*a^3*b^3-(a^3+b^3-c^3)^2 = 0) :
    alpha (a^3+b^3-c^3) s * alpha (a^3+c^3-b^3) s *
      alpha (b^3+c^3-a^3) s = (-(a*b*c))^3 := by
  unfold alpha
  linear_combination ((a^3 + b^3 + c^3 + s)/8)*h

variable [Algebra ℚ K]

def mark (v : Table) (s : K) (r c : I) : K :=
  alpha (algebraMap ℚ K (traceTerm (cubes v) r c)) s

theorem row_product (v : Table) (S : ℚ) (rows : ∀ i, ∑ j, cubes v i j = S)
    (cols : ∀ j, ∑ i, cubes v i j = S) (s : K)
    (hs : s^2 = -algebraMap ℚ K (disc (cubes v))) (r : I) :
    ∏ c, mark v s r c =
      (-(∏ j, algebraMap ℚ K (pairProduct v r j)))^3 := by
  let a := algebraMap ℚ K (pairProduct v r 0)
  let b := algebraMap ℚ K (pairProduct v r 1)
  let c := algebraMap ℚ K (pairProduct v r 2)
  have L (j : I) : algebraMap ℚ K (pairProduct (cubes v) r j) =
      (algebraMap ℚ K (pairProduct v r j))^3 := by
    unfold pairProduct cubes
    simp only [map_mul,map_pow]
    ring
  have h := congrArg (algebraMap ℚ K) (common_discriminant (cubes v) S rows cols r 0)
  change algebraMap ℚ K
      ((pairProduct (cubes v) r 0+pairProduct (cubes v) r 1-pairProduct (cubes v) r 2)^2+
        disc (cubes v)) =
    algebraMap ℚ K (4*(pairProduct (cubes v) r 0*pairProduct (cubes v) r 1)) at h
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,L] at h
  change (a^3+b^3-c^3)^2 + algebraMap ℚ K (disc (cubes v)) = 4*(a^3*b^3) at h
  have ht : s^2 + 4*a^3*b^3 - (a^3+b^3-c^3)^2=0 := by
    linear_combination hs-h
  simp only [Fin.prod_univ_three,mark]
  change alpha (algebraMap ℚ K
      (pairProduct (cubes v) r 0+pairProduct (cubes v) r 1-pairProduct (cubes v) r 2)) s *
    alpha (algebraMap ℚ K
      (pairProduct (cubes v) r 0+pairProduct (cubes v) r 2-pairProduct (cubes v) r 1)) s *
    alpha (algebraMap ℚ K
      (pairProduct (cubes v) r 1+pairProduct (cubes v) r 2-pairProduct (cubes v) r 0)) s =
    (-(a*b*c))^3
  simp only [map_add,map_sub,L]
  change alpha (a^3+b^3-c^3) s * alpha (a^3+c^3-b^3) s *
    alpha (b^3+c^3-a^3) s = (-(a*b*c))^3
  exact triangle_product a b c s ht

theorem column_product (v : Table) (S : ℚ) (rows : ∀ i, ∑ j, cubes v i j = S)
    (cols : ∀ j, ∑ i, cubes v i j = S) (s : K)
    (hs : s^2 = -algebraMap ℚ K (disc (cubes v))) (c : I) :
    ∏ r, mark v s r c =
      (-(∏ i, algebraMap ℚ K (pairProduct (transpose v) c i)))^3 := by
  have ht : s^2 = -algebraMap ℚ K (disc (cubes (transpose v))) := by
    change s^2 = -algebraMap ℚ K (disc (transpose (cubes v)))
    rw [disc_transpose _ S rows cols]
    exact hs
  rw [←row_product (transpose v) S cols rows s ht c]
  apply Finset.prod_congr rfl
  intro r _
  unfold mark
  change alpha (algebraMap ℚ K (traceTerm (cubes v) r c)) s =
    alpha (algebraMap ℚ K (traceTerm (transpose (cubes v)) c r)) s
  rw [trace_transpose _ S rows cols]

end Kummer

/-- Row and column sums give the five remaining entries from a 2-by-2 block.
This applies to the actual classes in the isogeny quotient. -/
theorem four_generate {A : Type*} [AddCommGroup A] (x : I → I → A)
    (rows : ∀ i, ∑ j, x i j = 0) (cols : ∀ j, ∑ i, x i j = 0) (i j : I) :
    x i j ∈ AddSubgroup.closure ({x 0 0,x 0 1,x 1 0,x 1 1} : Set A) := by
  let G := AddSubgroup.closure ({x 0 0,x 0 1,x 1 0,x 1 1} : Set A)
  change x i j ∈ G
  have m00 : x 0 0 ∈ G := AddSubgroup.subset_closure (by simp)
  have m01 : x 0 1 ∈ G := AddSubgroup.subset_closure (by simp)
  have m10 : x 1 0 ∈ G := AddSubgroup.subset_closure (by simp)
  have m11 : x 1 1 ∈ G := AddSubgroup.subset_closure (by simp)
  have row (i : I) (a : x i 0 ∈ G) (b : x i 1 ∈ G) : x i 2 ∈ G := by
    have e : x i 0 + x i 1 + x i 2 = 0 := by simpa [Fin.sum_univ_three] using rows i
    rw [show x i 2 = -(x i 0 + x i 1) by
      calc
        x i 2 = -(x i 0 + x i 1) + (x i 0 + x i 1 + x i 2) := by abel
        _ = _ := by rw [e,add_zero]]
    exact G.neg_mem (G.add_mem a b)
  have col (j : I) (a : x 0 j ∈ G) (b : x 1 j ∈ G) : x 2 j ∈ G := by
    have e : x 0 j + x 1 j + x 2 j = 0 := by simpa [Fin.sum_univ_three] using cols j
    rw [show x 2 j = -(x 0 j + x 1 j) by
      calc
        x 2 j = -(x 0 j + x 1 j) + (x 0 j + x 1 j + x 2 j) := by abel
        _ = _ := by rw [e,add_zero]]
    exact G.neg_mem (G.add_mem a b)
  have m20 := col 0 m00 m10
  have m21 := col 1 m01 m11
  fin_cases i <;> fin_cases j
  · exact m00
  · exact m01
  · exact row 0 m00 m01
  · exact m10
  · exact m11
  · exact row 1 m10 m11
  · exact m20
  · exact m21
  · exact row 2 m20 m21

/-- In a nonzero row-and-column zero-sum matrix, a nonzero entry
forces at least three other entries. This applies at every split place. -/
theorem four_nonzero {A : Type*} [AddCommGroup A] (x : I → I → A)
    (rows : ∀ i, ∑ j, x i j = 0) (cols : ∀ j, ∑ i, x i j = 0)
    (i j : I) (hn : x i j ≠ 0) :
    ∃ i' j' j'', i'≠i ∧ j'≠j ∧ j''≠j ∧
      x i j'≠0 ∧ x i' j≠0 ∧ x i' j''≠0 := by
  have another (y : I → A) (s : (∑ k, y k)=0) (k : I) (nz : y k≠0) :
      ∃ l, l≠k ∧ y l≠0 := by
    by_contra! h
    have eq : (∑ l, y l)=y k :=
      Finset.sum_eq_single k (fun l _ lk => h l lk) (fun kn => (kn (Finset.mem_univ _)).elim)
    exact nz (eq.symm.trans s)
  obtain ⟨j',hj',nj'⟩ := another (x i) (rows i) j hn
  obtain ⟨i',hi',ni'⟩ := another (fun i => x i j) (cols j) i hn
  obtain ⟨j'',hj'',nj''⟩ := another (x i') (rows i') j ni'
  exact ⟨i', j', j'', hi', hj', hj'', nj', ni', nj''⟩

/-- The product matrix recovers the omitted root to the fourth power.
The row and column factors are double products and the total is a fourth power. -/
theorem recover_root (v : Table) (r c : I) :
    (v (third r) (third c))^4 * (∏ j, rectangle v r j)^2 *
      (∏ i, rectangle v i c)^2 =
    (rectangle v r c)^4 * (∏ i, ∏ j, rectangle v i j) := by
  fin_cases r <;> fin_cases c <;>
    simp [Fin.prod_univ_three,rectangle,pairProduct,first,second,third] <;> ring

private theorem corner_choices :
    ∀ i j : I, ∃ r c : I, (i=first r ∨ i=second r) ∧ (j=first c ∨ j=second c) := by
  decide +kernel

/-- Every positive integral root is bounded by an actual abscissa divided by four. -/
theorem root_le_rectangle (v : Table) (one : ∀ i j, 1 ≤ v i j) (i j : I) :
    ∃ r c, v i j ≤ rectangle v r c := by
  obtain ⟨r,c,hi,hj⟩ := corner_choices i j
  refine ⟨r,c,?_⟩
  let a := v (first r) (first c)
  let b := v (first r) (second c)
  let p := v (second r) (first c)
  let q := v (second r) (second c)
  have ap : 1≤a := one _ _
  have bp : 1≤b := one _ _
  have pp : 1≤p := one _ _
  have qp : 1≤q := one _ _
  have mul_bound {x y z w : ℚ} (x1 : 1≤x) (y1 : 1≤y) (z1 : 1≤z) (w1 : 1≤w) :
      x ≤ x*y*(z*w) := by
    have x0 : 0 ≤ x := zero_le_one.trans x1
    exact (le_mul_of_one_le_right x0 y1).trans
      (le_mul_of_one_le_right (mul_nonneg x0 (zero_le_one.trans y1)) (one_le_mul_of_one_le_of_one_le z1 w1))
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact mul_bound ap pp bp qp
  · change b ≤ a*p*(b*q)
    convert mul_bound bp qp ap pp using 1
    ring
  · change p ≤ a*p*(b*q)
    convert mul_bound pp ap bp qp using 1
    ring
  · change q ≤ a*p*(b*q)
    convert mul_bound qp bp ap pp using 1
    ring

/-- At a split place the two factors have total order $3w$. If their
orders differ, the lower one is the order of the square root of $-J$.
A nontrivial local cube class then has the stated necessary budget. -/
theorem split_valuation {u v w k : ℕ} (norm : u+v=3*w)
    (difference : u≠v → min u v = k) (noncube : u%3≠0) :
    min u v = k ∧ k%3≠0 ∧ 2*k<3*w := by
  have ne : u≠v := by omega
  have h := difference ne
  rcases lt_or_gt_of_ne ne with a|a
  · rw [min_eq_left a.le] at h ⊢
    omega
  · rw [min_eq_right a.le] at h ⊢
    omega

def weight (r c : I) : ℕ :=
  ∑ ij : I × I, if ij.1 ≠ third r ∧ ij.2 ≠ third c then 2^(3*ij.1.val+ij.2.val) else 0

/-- The nine Kummer characters have distinct four-cell supports. -/
theorem distinct_weights : Function.Injective (fun rc : I × I => weight rc.1 rc.2) := by
  decide +kernel

/-- Each of the four reference rectangles has a private cell relative to
the other three. Its two valuation branches distinguish their descent classes. -/
theorem private_cells :
    ∀ r c u v : Fin 2,
      (((r.succ = first u.castSucc ∨ r.succ = second u.castSucc) ∧
        (c.succ = first v.castSucc ∨ c.succ = second v.castSucc))) ↔
        r=u ∧ c=v := by
  decide +kernel

/-- At the generic cell-zero divisor the common $J$ is a unit.
This checks a value table on one divisor. Row and column permutation
carry it to the other eight. -/
theorem cell_divisor_test :
    chart 8 0 1 2 3 0 0 = 0 ∧ disc (chart 8 0 1 2 3) = -324 := by
  decide +kernel

/-- A line of value tables where the discriminant has two simple zeros. -/
theorem nonsquare_line (u : ℚ) :
    disc (chart 3 1 1 u 1) = -4*u^2+8*u-1 := by
  change 4*(1*u)*(1*1)-(1*u+1*1-(3-1-1)*(3-u-1))^2 = _
  ring

#print axioms trace_transpose
#print axioms rectangle_transpose
#print axioms disc_transpose
#print axioms triangle_product
#print axioms row_product
#print axioms column_product
#print axioms four_generate
#print axioms four_nonzero
#print axioms recover_root
#print axioms root_le_rectangle
#print axioms split_valuation
#print axioms distinct_weights
#print axioms private_cells
#print axioms cell_divisor_test
#print axioms nonsquare_line

end OMA.SemiMagicCubes.WholeSquareUnitaryMordellLedger
