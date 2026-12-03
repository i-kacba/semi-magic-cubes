import WholeSquareInertDoubleLineProduct
import WholeSquareTwoAgreementResidual

/-! The exact inert contribution of a double line to the two-agreement cofactor. -/
namespace OMA.SemiMagicCubes.WholeSquareDoubleLineCofactorBudget

open ResearchClaims WholeSquareMixedVandermonde WholeSquareTwoAgreementResidual
open WholeSquarePairContentHeight WholeSquareRectangleContent WholeSquareInertDoubleLine

private theorem other_label : ∀ a b : Fin 3, ∃ l : Fin 3, l ≠ a ∧ l ≠ b := by decide

private theorem no_column_incidence {p : ℕ} {g : Grid ℤ} (hg : SortedRootGrid g)
    {c : Fin 3} (h : DoubleColumn p g c) (r j : Fin 3) : p ∉ pairPrimes g r j := by
  intro inc
  obtain ⟨_,_,hd,_,units⟩ := (mem_pairPrimes hg r j p).mp inc
  obtain ⟨l,lj,lc⟩ := other_label j c
  exact (units l lj).1 ((h _ l).mpr lc)

private theorem no_row_incidence {p : ℕ} {g : Grid ℤ} (hg : SortedRootGrid g)
    {c : Fin 3} (h : DoubleColumn p g c) (r j : Fin 3) :
    p ∉ pairPrimes (SixGaps.transpose g) r j := by
  intro inc
  obtain ⟨_,_,hd,_,units⟩ := (mem_pairPrimes (AxialSearch.transpose_grid hg) r j p).mp inc
  have nc := (h j (indexPair r).1).mp hd
  obtain ⟨l,lj⟩ := exists_ne j
  exact (units l lj).1 ((h l _).mpr nc)

private theorem no_column_block {p : ℕ} {g : Grid ℤ} (hg : SortedRootGrid g)
    {c : Fin 3} (h : DoubleColumn p g c) (q : Fin 3 × Fin 3) : p ∉ blockPrimes g q := by
  intro inc
  have block := ((mem_blockPrimes hg q p).mp inc).2.2
  obtain ⟨l,lq,lc⟩ := other_label q.2 c
  exact block.outsideRow l lq ((h q.1 l).mpr lc)

private theorem no_row_block {p : ℕ} {g : Grid ℤ} (hg : SortedRootGrid g)
    {r : Fin 3} (h : DoubleColumn p (SixGaps.transpose g) r) (q : Fin 3 × Fin 3) :
    p ∉ blockPrimes g q := by
  intro inc
  have block := ((mem_blockPrimes hg q p).mp inc).2.2
  obtain ⟨k,kq,kr⟩ := other_label q.1 r
  exact block.outsideCol k kq ((h q.2 k).mpr kr)

variable {p : ℕ} [hp : Fact p.Prime]
local notation "w" => padicValInt p
local notation "π" => (p : ℤ)

private theorem not_dvd_pow {q n : ℕ} (hq : q.Prime) (ne : p ≠ q) :
    ¬ π ∣ (q : ℤ)^n := by
  intro d
  have pq : p ∣ q := by exact_mod_cast
    ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow d)
  exact ne ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp pq)

private theorem incidence_not_dvd {g : Grid ℤ} (hg : SortedRootGrid g)
    (col : ∀ r j, p ∉ pairPrimes g r j)
    (row : ∀ r j, p ∉ pairPrimes (SixGaps.transpose g) r j) :
    ¬ π ∣ incidenceProduct g := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) (hn : ∀ r j, p ∉ pairPrimes f r j) :
      ¬ π ∣ ∏ r, pairContent f r := by
    unfold pairContent
    apply (Nat.prime_iff_prime_int.mp hp.out).not_dvd_finsetProd
    intro r _
    apply (Nat.prime_iff_prime_int.mp hp.out).not_dvd_finsetProd
    intro j _
    apply (Nat.prime_iff_prime_int.mp hp.out).not_dvd_finsetProd
    intro q hq
    exact not_dvd_pow ((mem_pairPrimes hf r j q).mp hq).1 (fun e => hn r j (e ▸ hq))
  unfold incidenceProduct
  exact fun d => ((Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd d).elim
    (axis hg col) (axis (f := SixGaps.transpose g) (AxialSearch.transpose_grid hg) row)

private theorem budget_not_dvd {g : Grid ℤ} (hg : SortedRootGrid g)
    (hn : ∀ q, p ∉ blockPrimes g q) : ¬ π ∣ budget g := by
  unfold budget blockProduct
  apply (Nat.prime_iff_prime_int.mp hp.out).not_dvd_finsetProd
  intro q _
  apply (Nat.prime_iff_prime_int.mp hp.out).not_dvd_finsetProd
  intro l hl
  exact not_dvd_pow ((mem_blockPrimes hg q l).mp hl).1 (fun e => hn q (e ▸ hl))

private theorem split_credit_not_dvd {g : Grid ℤ} {S : Finset ℕ}
    (hs : Eligible g S) (hi : p % 3 = 2) : ¬ π ∣ DeterminantCredit.credit S g := by
  unfold DeterminantCredit.credit
  apply (Nat.prime_iff_prime_int.mp hp.out).not_dvd_finsetProd
  intro q hq
  exact not_dvd_pow (hs q hq).1 (fun e => by have h := (hs q hq).2.1; omega)

private theorem inert_budgets_not_dvd {g : Grid ℤ} (hg : SortedRootGrid g)
    (layout : (∃ c, DoubleColumn p g c) ∨ (∃ r, DoubleColumn p (SixGaps.transpose g) r)) :
    (¬ π ∣ incidenceProduct g) ∧ (¬ π ∣ budget g) := by
  rcases layout with ⟨c,h⟩ | ⟨r,h⟩
  · exact ⟨incidence_not_dvd hg (no_column_incidence hg h) (no_row_incidence hg h),
      budget_not_dvd hg (no_column_block hg h)⟩
  · have ht := AxialSearch.transpose_grid hg
    exact ⟨incidence_not_dvd hg (no_row_incidence (g := SixGaps.transpose g) ht h)
      (no_column_incidence (g := SixGaps.transpose g) ht h),
      budget_not_dvd hg (no_row_block hg h)⟩

private theorem depth_le {z : ℤ} (hz : z ≠ 0) {n : ℕ} (d : π^n ∣ z) : n ≤ w z :=
  ((padicValInt_dvd_iff _ _).mp d).resolve_left hz

private theorem val_gcd {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (Int.gcd x y : ℤ) = min (w x) (w y) := by
  have hc : (Int.gcd x y : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left y hx).ne'
  apply le_antisymm
  · exact le_min (depth_le hx ((padicValInt_dvd (Int.gcd x y : ℤ)).trans (Int.gcd_dvd_left _ _)))
      (depth_le hy ((padicValInt_dvd (Int.gcd x y : ℤ)).trans (Int.gcd_dvd_right _ _)))
  · apply depth_le hc
    exact Int.dvd_coe_gcd ((pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd x))
      ((pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd y))

/-- All previously extracted inert factors are credited in the actual cofactor. -/
theorem cofactor_dvd_beyond_rectangles {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    cofactor g S ∣ beyondRectangles g := by
  let A := WholeSquareInertFourArms.extracted g * rectangleFactor g
  let B := beyondRectangles g
  have eq : A * B = residual g := by
    rw [← WholeSquareInertFourArms.factor hg, ← rectangle_factor g]
    exact mul_assoc _ _ _
  have a0 : A ≠ 0 := fun h => (residual_pos hg).ne' (by rw [← eq, h, zero_mul])
  have dv : A ∣ multiplier g S := by
    have rect : rectangleFactor g ∣ budget g :=
      (Int.gcd_dvd_right _ _).trans (residual_rectanglePart_dvd_budget hg)
    have all := mul_dvd_mul (WholeSquareInertFourArms.extracted_dvd_incidence hg) rect
    unfold multiplier
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left all _) _
  obtain ⟨k, hk⟩ := Int.dvd_coe_gcd (eq ▸ dvd_mul_right A B) dv
  have fac : cofactor g S * (Int.gcd (residual g) (multiplier g S) : ℤ) = residual g :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  rw [hk, ← eq] at fac
  exact ⟨k, (mul_left_cancel₀ a0 (show A * (cofactor g S * k) = A * B by
    calc
      _ = cofactor g S * (A * k) := by ring
      _ = _ := fac)).symm⟩

theorem cofactor_inert_support {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) (S : Finset ℕ) (hi : p % 3 = 2)
    (hd : π ∣ cofactor g S) :
    (∃ c, DoubleColumn p g c) ∨ (∃ r, DoubleColumn p (SixGaps.transpose g) r) :=
  beyond_only_double hg prim hp.out hi (hd.trans (cofactor_dvd_beyond_rectangles hg S))

/-- The non-determinant factors of the two-agreement multiplier are p-units
at a double line, so the exact loss subtracts the determinant valuation. -/
theorem cofactor_valuation {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) (hi : p % 3 = 2)
    (layout : (∃ c, DoubleColumn p g c) ∨ (∃ r, DoubleColumn p (SixGaps.transpose g) r)) :
    w (cofactor g S) = w (residual g) - w (Matrix.of g).det := by
  obtain ⟨inc,rect⟩ := inert_budgets_not_dvd hg layout
  have sp := split_credit_not_dvd (p := p) hs hi
  have inz : incidenceProduct g ≠ 0 := fun h => inc (h ▸ dvd_zero _)
  have rnz : budget g ≠ 0 := fun h => rect (h ▸ dvd_zero _)
  have snz : DeterminantCredit.credit S g ≠ 0 := fun h => sp (h ▸ dvd_zero _)
  have detz := (RootDeterminant.det_pos_int hg).ne'
  have multz : multiplier g S ≠ 0 := mul_ne_zero detz (mul_ne_zero (mul_ne_zero inz rnz) snz)
  have vm : w (multiplier g S) = w (Matrix.of g).det := by
    unfold multiplier
    rw [padicValInt.mul detz (mul_ne_zero (mul_ne_zero inz rnz) snz),
      padicValInt.mul (mul_ne_zero inz rnz) snz, padicValInt.mul inz rnz,
      padicValInt.eq_zero_of_not_dvd inc, padicValInt.eq_zero_of_not_dvd rect,
      padicValInt.eq_zero_of_not_dvd sp]
    omega
  let A : ℤ := Int.gcd (residual g) (multiplier g S)
  have Az : A ≠ 0 := by
    change (Int.gcd (residual g) (multiplier g S) : ℤ) ≠ 0
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left (multiplier g S) (residual_pos hg).ne').ne'
  have fac : cofactor g S * A = residual g := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have E0 : cofactor g S ≠ 0 := fun h => (residual_pos hg).ne' (by rw [← fac,h,zero_mul])
  have va : w A = min (w (residual g)) (w (Matrix.of g).det) := by
    have e := val_gcd (p := p) (residual_pos hg).ne' multz
    change w A = min (w (residual g)) (w (multiplier g S)) at e
    rwa [vm] at e
  have e := congrArg (padicValInt p) fac
  rw [padicValInt.mul E0 Az, va] at e
  omega

open WholeSquareRamifiedNonunits (complementPair)

omit hp in
private theorem double_column_det_credit {g : Grid ℤ} {c : Fin 3} :
    π^(2*commonDepth p g c) ∣ (Matrix.of g).det := by
  let t := commonDepth p g c
  let s := complementPair c
  let f (j : Fin 3) := if j=c then (1:ℤ) else π^t
  have labels : ∀ j : Fin 3, j ≠ c → j = (indexPair s).1 ∨ j = (indexPair s).2 := by
    intro j h
    fin_cases c <;> fin_cases j <;> first | decide | exact (h rfl).elim
  have d (i j : Fin 3) : f j ∣ g i j := by
    by_cases h : j=c
    · simp [f,h]
    have low : t ≤ rowDepth p g c i := by
      obtain rfl | rfl | rfl : i=0 ∨ i=1 ∨ i=2 := by omega
      all_goals unfold t commonDepth; omega
    rw [show f j=π^t from if_neg h]
    apply (pow_dvd_pow _ _).trans (padicValInt_dvd (g i j))
    rcases labels j h with h | h
    · rw [h]; exact low.trans (min_le_left _ _)
    · rw [h]; exact low.trans (min_le_right _ _)
  let A : Matrix (Fin 3) (Fin 3) ℤ := fun i j => g i j / f j
  have repr : Matrix.of g = Matrix.of (fun i j => f j*A i j) := by
    ext i j
    exact (Int.mul_ediv_cancel' (d i j)).symm
  have prod : (∏ j, f j)=π^(2*t) := by
    fin_cases c <;> simp +decide [f,Fin.prod_univ_three,pow_mul,pow_two,mul_pow]
  rw [repr,Matrix.det_mul_row,prod]
  exact dvd_mul_right _ _

/-- Subtracting the minimum determinant credit improves the (2M-t) term
to (2M-3t) for the actual cofactor. -/
theorem cofactor_double_column_bound {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) (hi : p % 3 = 2) {c : Fin 3} (h : DoubleColumn p g c) :
    w (cofactor g S) ≤ w (unitSpacings g c)+2*maximalDepth p g c-3*commonDepth p g c := by
  rw [cofactor_valuation hg hs hi (Or.inl ⟨c,h⟩)]
  have r := residual_valuation_bound hg hi h
  have d := depth_le (RootDeterminant.det_pos_int hg).ne'
    (double_column_det_credit (p := p) (g := g) (c := c))
  omega

theorem cofactor_double_row_bound {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) (hi : p % 3 = 2) {r : Fin 3} (h : DoubleColumn p (SixGaps.transpose g) r) :
    w (cofactor g S) ≤ w (unitSpacings (SixGaps.transpose g) r)+
      2*maximalDepth p (SixGaps.transpose g) r-3*commonDepth p (SixGaps.transpose g) r := by
  rw [cofactor_valuation hg hs hi (Or.inr ⟨r,h⟩)]
  have rbound := residual_valuation_bound_rows hg hi (r := r) (fun i j => h j i)
  have dvd := double_column_det_credit (p := p) (g := SixGaps.transpose g) (c := r)
  change π^(2*commonDepth p (SixGaps.transpose g) r) ∣ (Matrix.transpose (Matrix.of g)).det at dvd
  rw [Matrix.det_transpose] at dvd
  have d := depth_le (RootDeterminant.det_pos_int hg).ne' dvd
  omega

#print axioms cofactor_valuation
#print axioms cofactor_dvd_beyond_rectangles
#print axioms cofactor_inert_support
#print axioms cofactor_double_column_bound
#print axioms cofactor_double_row_bound


open NonunitGapDeterminant WholeSquareLineContentHeight

private def step (g : Grid ℤ) (r j : Fin 3) : ℤ :=
  g (indexPair r).2 j - g (indexPair r).1 j

private theorem ordered (r : Fin 3) : (indexPair r).1 < (indexPair r).2 := by decide +revert

private theorem step_pos {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    0 < step g r j := sub_pos.mpr (hg.2.2.2.1 j (ordered r))

private theorem axis_prod (g : Grid ℤ) :
    (∏ r : Fin 3, ∏ j : Fin 3, step g r j) = allRootSteps g := by
  rw [Fin.prod_univ_three]
  rfl

omit hp in
private theorem steps_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < rootSteps g := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) : 0 < allRootSteps f := by
    rw [← axis_prod]
    exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => step_pos hf i j
  exact mul_pos (axis hg) (axis (AxialSearch.transpose_grid hg))

private theorem val_product {ι : Type} (S : Finset ι) (f : ι → ℤ)
    (nz : ∀ i ∈ S, f i ≠ 0) :
    (∏ i ∈ S, f i) ≠ 0 ∧ w (∏ i ∈ S, f i) = ∑ i ∈ S, w (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ind =>
    have i0 := nz i (Finset.mem_insert_self _ _)
    have h := ind (fun j hj => nz j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValInt.mul i0 h.1, h.2]
    exact ⟨mul_ne_zero i0 h.1,rfl⟩

private theorem val_axis {g : Grid ℤ} (hg : SortedRootGrid g) :
    allRootSteps g ≠ 0 ∧ w (allRootSteps g) = ∑ r : Fin 3, ∑ j : Fin 3, w (step g r j) := by
  rw [← axis_prod]
  have each (r) := val_product (p := p) Finset.univ (step g r) (fun j _ => (step_pos hg r j).ne')
  obtain ⟨nz,v⟩ := val_product (p := p) Finset.univ (fun r => ∏ j, step g r j) (fun r _ => (each r).1)
  exact ⟨nz,v.trans (Finset.sum_congr rfl fun r _ => (each r).2)⟩

private theorem root_step_floor {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {c : Fin 3} (h : DoubleColumn p g c) :
    2*w (unitSpacings g c)+4*maximalDepth p g c ≤ w (rootSteps g)+4*commonDepth p g c ∧
      3*commonDepth p g c ≤ w (unitSpacings g c) := by
  let T := SixGaps.transpose g
  let s := complementPair c
  let a := (indexPair s).1
  let b := (indexPair s).2
  let d := rowDepth p g c
  let t := commonDepth p g c
  let M := maximalDepth p g c
  let V := w (unitSpacings g c)
  let μ (r : Fin 3) := min (d (indexPair r).1) (d (indexPair r).2)
  have labels (f : Fin 3 → ℕ) : ∑ j, f j = f c+f a+f b := by
    fin_cases c <;> simp [Fin.sum_univ_three, a,b,s,complementPair,indexPair] <;> omega
  have dv (r j : Fin 3) := min_le_diff (p := p)
    (fun e => (ordered r).ne (hg.1 e).1 : g (indexPair r).1 j ≠ g (indexPair r).2 j)
  have vert (r : Fin 3) : 2*w (step g r c) ≤ (∑ j, w (step g r j)) + μ r := by
    let i := (indexPair r).1
    let k := (indexPair r).2
    let α := min (w (g i a)) (w (g k a))
    let β := min (w (g i b)) (w (g k b))
    have ea := row_diff_eq (p := p) hi hg (ordered r).ne a
    have eb := row_diff_eq (p := p) hi hg (ordered r).ne b
    have ec := row_diff_eq (p := p) hi hg (ordered r).ne c
    have uni (l : Fin 3) : rootVal p g l c = 0 :=
      padicValInt.eq_zero_of_not_dvd (fun hd => (h l c).mp hd rfl)
    rw [uni,uni,min_self,mul_zero,add_zero] at ec
    change w (step g r c) = _ at ec
    change w (step g r a) + 2*α = _ at ea
    change w (step g r b) + 2*β = _ at eb
    rw [← ec] at ea eb
    have la : α ≤ w (step g r a) := dv r a
    have lb : β ≤ w (step g r b) := dv r b
    have hm : μ r = min α β := by
      change min (min (w (g i a)) (w (g i b))) (min (w (g k a)) (w (g k b))) = min α β
      dsimp only [α,β]
      omega
    rw [labels, hm]
    omega
  have Vval : V = ∑ r, w (step g r c) :=
    (val_product (p := p) Finset.univ (fun r => step g r c) (fun r _ => (step_pos hg r c).ne')).2
  have W := val_axis (p := p) hg
  have X := val_axis (p := p) (g := T) (AxialSearch.transpose_grid hg)
  have vfloor : 2*V ≤ w (allRootSteps g) + (2*t+M) := by
    have sμ : (∑ r, μ r) ≤ 2*t+M := by
      rw [Fin.sum_univ_three]
      change min (d 0) (d 1) + min (d 0) (d 2) + min (d 1) (d 2) ≤
        2*min (d 0) (min (d 1) (d 2))+max (d 0) (max (d 1) (d 2))
      omega
    have z := Finset.sum_le_sum (s := Finset.univ) (fun r _ => vert r)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Vval, ← W.2] at z
    omega
  let C := colGapVal p g a b
  have hh (i : Fin 3) : w (step T s i)+2*d i=C :=
    col_diff_eq (p := p) hi hg (ordered s).ne i
  have dh (i : Fin 3) : d i ≤ w (step T s i) :=
    min_le_diff (p := p) (fun e => (ordered s).ne (hg.1 e).2 : g i a ≠ g i b)
  have H (i : Fin 3) : 3*d i ≤ C := by have := dh i; have := hh i; omega
  have CB : 3*M ≤ C := by
    have := H 0; have := H 1; have := H 2
    change 3*max (d 0) (max (d 1) (d 2)) ≤ C
    omega
  have dhSum : (∑ i, d i) ≤ t+2*M := by
    rw [Fin.sum_univ_three]
    change d 0+d 1+d 2 ≤ min (d 0) (min (d 1) (d 2))+2*max (d 0) (max (d 1) (d 2))
    omega
  have hfloor : 5*M ≤ w (allRootSteps T)+2*t := by
    have hhSum : (∑ i, w (step T s i))+2*(∑ i, d i)=3*C := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have := hh 0; have := hh 1; have := hh 2
      omega
    have one : (∑ i, w (step T s i)) ≤ w (allRootSteps T) := by
      rw [X.2]
      exact Finset.single_le_sum (f := fun r => ∑ j : Fin 3, w (step T r j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ s)
    omega
  have wr : w (rootSteps g) = w (allRootSteps g)+w (allRootSteps T) := padicValInt.mul W.1 X.1
  have vmin : 3*t ≤ V := by
    rw [Vval]
    apply le_trans _ (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 3)))
    exact depth_le (step_pos hg 0 c).ne' (unit_spacings_credit hg hi h 0)
  exact ⟨by omega,vmin⟩

/-- Two copies of the actual stripped contribution fit in the step product,
with two more copies of the common root depth available at that prime. -/
theorem cofactor_double_column_step_credit {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) (hi : p % 3 = 2) {c : Fin 3} (h : DoubleColumn p g c) :
    2*w (cofactor g S)+2*commonDepth p g c ≤ w (rootSteps g) := by
  have b := cofactor_double_column_bound hg hs hi h
  obtain ⟨f,v⟩ := root_step_floor hg hi h
  omega

theorem cofactor_double_row_step_credit {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) (hi : p % 3 = 2) {r : Fin 3} (h : DoubleColumn p (SixGaps.transpose g) r) :
    2*w (cofactor g S)+2*commonDepth p (SixGaps.transpose g) r ≤ w (rootSteps g) := by
  have b := cofactor_double_row_bound hg hs hi h
  obtain ⟨f,v⟩ := root_step_floor (g := SixGaps.transpose g) (AxialSearch.transpose_grid hg) hi h
  have e : rootSteps (SixGaps.transpose g) = rootSteps g := mul_comm _ _
  rw [e] at f
  omega

private noncomputable def inertPrimes (g : Grid ℤ) (S : Finset ℕ) : Finset ℕ :=
  (cofactor g S).natAbs.primeFactors.filter (fun p => p % 3 = 2)

/-- The product of the actual inert prime powers remaining in E. -/
noncomputable def inertPart (g : Grid ℤ) (S : Finset ℕ) : ℤ :=
  ∏ p ∈ inertPrimes g S, (p : ℤ)^padicValInt p (cofactor g S)

private theorem mem_inertPrimes {g : Grid ℤ} {S : Finset ℕ} {p : ℕ}
    (h : p ∈ inertPrimes g S) : p.Prime ∧ p % 3 = 2 ∧ (p : ℤ) ∣ cofactor g S := by
  obtain ⟨m,hi⟩ := Finset.mem_filter.mp h
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp m
  exact ⟨pr,hi,Int.natAbs_dvd_natAbs.mp (by simpa using d)⟩

theorem inert_part_dvd {g : Grid ℤ} {S : Finset ℕ} : inertPart g S ∣ cofactor g S := by
  apply DeterminantCredit.combine_primes _ (fun _ h => (mem_inertPrimes h).1)
  intro p h
  let : Fact p.Prime := ⟨(mem_inertPrimes h).1⟩
  exact padicValInt_dvd _

/-- Both double-line orientations use the existing global product at weight
four, with no overlap with the incidence, rectangular or selected split terms. -/
theorem cofactor_joint_steps {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    ((DeterminantCredit.credit S g)^4 * ((incidenceProduct g)^7 * (budget g)^4)) *
      (inertPart g S)^4 ∣ (rootSteps g)^2 := by
  let A := (DeterminantCredit.credit S g)^4 * ((incidenceProduct g)^7 * (budget g)^4)
  have old : A ∣ (rootSteps g)^2 := WholeSquareTwoAgreements.joint_steps hg S hs
  have credit {p : ℕ} (h : p ∈ inertPrimes g S) :
      IsCoprime A (p : ℤ) ∧ (p : ℤ)^(2*padicValInt p (cofactor g S)) ∣ rootSteps g := by
    obtain ⟨pr,hi,hd⟩ := mem_inertPrimes h
    let : Fact p.Prime := ⟨pr⟩
    have lay := cofactor_inert_support hg prim S hi hd
    obtain ⟨i,r⟩ := inert_budgets_not_dvd hg lay
    have split := split_credit_not_dvd (p := p) hs hi
    have pp := Nat.prime_iff_prime_int.mp pr
    have cops {z : ℤ} (h : ¬ (p : ℤ) ∣ z) : IsCoprime z (p : ℤ) :=
      (pp.coprime_iff_not_dvd.mpr h).symm
    refine ⟨(cops split).pow_left.mul_left ?_, ?_⟩
    · exact (cops i).pow_left.mul_left (cops r).pow_left
    · rcases lay with ⟨c,h⟩ | ⟨r,h⟩
      · have le := cofactor_double_column_step_credit hg hs hi h
        exact (pow_dvd_pow _ (show 2*padicValInt p (cofactor g S) ≤ padicValInt p (rootSteps g) by omega)).trans
          (padicValInt_dvd _)
      · have le := cofactor_double_row_step_credit hg hs hi h
        exact (pow_dvd_pow _ (show 2*padicValInt p (cofactor g S) ≤ padicValInt p (rootSteps g) by omega)).trans
          (padicValInt_dvd _)
  have cp : IsCoprime A ((inertPart g S)^4) := by
    apply IsCoprime.pow_right
    apply IsCoprime.prod_right
    intro p h
    exact (credit h).1.pow_right
  have new : (inertPart g S)^4 ∣ (rootSteps g)^2 := by
    unfold inertPart
    rw [← Finset.prod_pow]
    simp only [← pow_mul]
    apply DeterminantCredit.combine_primes _ (fun _ h => (mem_inertPrimes h).1)
    intro p h
    have e := pow_dvd_pow_of_dvd (credit h).2 2
    rw [← pow_mul, show 2*padicValInt p (cofactor g S)*2 =
      padicValInt p (cofactor g S)*4 by omega] at e
    exact e
  exact cp.mul_dvd old new

theorem cofactor_joint_delta {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    ((DeterminantCredit.credit S g)^4 * ((incidenceProduct g)^7 * (budget g)^4)) *
      (inertPart g S)^4 < (SixGaps.gapProduct g)^2 :=
  (Int.le_of_dvd (pow_pos (steps_pos hg) 2) (cofactor_joint_steps hg prim hs)).trans_lt
    (pow_lt_pow_left₀ (rootSteps_lt_delta hg) (steps_pos hg).le (by decide))

#print axioms cofactor_double_column_step_credit
#print axioms cofactor_double_row_step_credit
#print axioms inert_part_dvd
#print axioms cofactor_joint_steps
#print axioms cofactor_joint_delta

end OMA.SemiMagicCubes.WholeSquareDoubleLineCofactorBudget
