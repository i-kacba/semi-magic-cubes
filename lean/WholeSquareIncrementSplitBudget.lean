import WholeSquareAdaptiveRectangle
import WholeSquareOneLineGridHeight
import NonunitGapDeterminant
import EdgeProductThreeValuation

/-! A split-prime budget for ordinary increment products at every pivot. -/
namespace OMA.SemiMagicCubes.WholeSquareIncrementSplitBudget

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareParallelStepHeight (stepGcd numerator weight)
open WholeSquareOneLineHeight (otherPart splitPart other_pos split_pos parts_product other_support)
open WholeSquareNineCornerCharts (left right)
open WholeSquareRectangleWidth (rectangle grid_rectangle)
open WholeSquareAdaptiveRectangle (chartWeight crossing_product)
open WholeSquareOuterSlopeAllCharts (coverFactor)

/-- At a nonsplit prime, one edge step carries at least one third of the cube-gap depth. -/
theorem nonsplit_step {p : ℕ} [pr : Fact p.Prime] (hs : p % 3 ≠ 1)
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) :
    padicValInt p (b^3-a^3) ≤ 3*padicValInt p (b-a) := by
  have hm := NonunitGapDeterminant.min_le_diff (p:=p) ab
  by_cases hi : p % 3 = 2
  · have eq := NonunitGapDeterminant.diff_val hi ha hb ab
    omega
  · have dp : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have e : p = 3 := by rcases (Nat.dvd_prime pr.out).mp dp with h|h <;> omega
    subst p
    have eq := cube_sub_val hb ha ab.symm
    have sl := sameLead_le_one b a
    by_cases h : sameLead b a = 1
    · have step := le_val_of_dvd (sub_ne_zero.mpr ab.symm) ((key hb ha).2.2 h)
      rw [min_comm] at step eq
      omega
    · rw [min_comm] at eq
      omega

private theorem gcd_depth {p : ℕ} [pr : Fact p.Prime] {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Int.gcd a b).factorization p = min (padicValInt p a) (padicValInt p b) := by
  rw [Int.gcd_def,Nat.factorization_gcd (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb)]
  simp only [Finsupp.inf_apply,Nat.factorization_def _ pr.out]
  rfl

private theorem step_scale (h k : ℤ) : stepGcd h k * numerator h k = h := by
  unfold numerator
  exact Int.mul_ediv_cancel' (Int.gcd_dvd_left h k)

private theorem numerator_pos {h : ℤ} (hp : 0<h) (k : ℤ) : 0<numerator h k := by
  have gp : 0<stepGcd h k := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left k hp.ne')
  exact pos_of_mul_pos_right ((step_scale h k).symm ▸ hp) gp.le

noncomputable def splitGap (H : ℤ) : ℤ := splitPart H.natAbs

private theorem splitGap_pos (H : ℤ) : 0 < splitGap H := Int.natCast_pos.mpr (split_pos _)

/-- The cube of a reduced ordinary increment numerator is below the split part of its gap. -/
theorem numerator_cube {a b c d : ℤ} (ap : 0<a) (cp : 0<c) (ab : a<b) (cd : c<d)
    (eq : b^3-a^3=d^3-c^3) : (numerator (b-a) (d-c))^3 < splitGap (b^3-a^3) := by
  let H := b^3-a^3
  let n := H.natAbs
  let G := Int.gcd (b-a) (d-c)
  have hp : 0<H := sub_pos.mpr (pow_lt_pow_left₀ ab ap.le (by decide))
  have hn : n≠0 := Int.natAbs_ne_zero.mpr hp.ne'
  have hG := (Int.gcd_pos_of_ne_zero_left (d-c) (sub_ne_zero.mpr ab.ne')).ne'
  have nd : otherPart n ∣ n := ⟨splitPart n,parts_product (Nat.pos_of_ne_zero hn)⟩
  have vd : otherPart n ∣ G^3 := by
    apply (Nat.factorization_le_iff_dvd (other_pos n).ne' (pow_ne_zero _ hG)).mp
    intro p
    by_cases pr : p.Prime
    · let : Fact p.Prime := ⟨pr⟩
      by_cases hs : p%3=1
      · have d : ¬ p∣otherPart n := fun h => (other_support n p pr h) hs
        rw [Nat.factorization_eq_zero_of_not_dvd d]
        exact Nat.zero_le _
      · have va := nonsplit_step hs ap.ne' (ap.trans ab).ne' ab.ne
        have vb := nonsplit_step hs cp.ne' (cp.trans cd).ne' cd.ne
        rw [←eq] at vb
        have v := ((Nat.factorization_le_iff_dvd (other_pos n).ne' hn).mpr nd) p
        change _ ≤ H.natAbs.factorization p at v
        rw [Nat.factorization_def H.natAbs pr] at v
        change _ ≤ padicValInt p H at v
        rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
          gcd_depth (sub_ne_zero.mpr ab.ne') (sub_ne_zero.mpr cd.ne')]
        change padicValInt p H ≤ _ at va vb
        omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ pr]
      exact Nat.zero_le _
  have le : (otherPart n : ℤ) ≤ (G:ℤ)^3 := by
    exact_mod_cast Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hG) _) vd
  have ge : (G:ℤ)*numerator (b-a) (d-c)=b-a := step_scale _ _
  have parts : H=(otherPart n:ℤ)*(splitGap H) := calc
    H = (n:ℤ) := (Int.natAbs_of_nonneg hp.le).symm
    _ = _ := by
      change (n:ℤ)=(otherPart n:ℤ)*(splitPart n:ℤ)
      exact_mod_cast parts_product (Nat.pos_of_ne_zero hn)
  have m := numerator_pos (sub_pos.mpr ab) (d-c)
  apply (mul_lt_mul_iff_right₀ (Int.natCast_pos.mpr (other_pos n))).mp
  calc
    _ ≤ (G:ℤ)^3*(numerator (b-a) (d-c))^3 := mul_le_mul_of_nonneg_right le (pow_nonneg m.le _)
    _ = (b-a)^3 := by rw [←mul_pow,ge]
    _ < H := by unfold H; nlinarith only [mul_pos (mul_pos ap (ap.trans ab)) (sub_pos.mpr ab)]
    _ = _ := parts

/-- For a rectangle the two numerators require the split parts of its two cube spans. -/
theorem rectangle_cube {a b c d : ℤ} (ap : 0<a) (ab : a<b) (ac : a<c) (bd : b<d) (cd : c<d)
    (eq : a^3+d^3=b^3+c^3) :
    (weight a b c d)^3 < splitGap (b^3-a^3)*splitGap (c^3-a^3) := by
  have w := numerator_cube ap (ap.trans ac) ab cd (by linarith only [eq])
  have v := numerator_cube ap (ap.trans ab) ac bd (by linarith only [eq])
  unfold weight
  rw [mul_pow]
  exact (mul_lt_mul_of_pos_right w (pow_pos (numerator_pos (sub_pos.mpr ac) (d-b)) _)).trans
    (mul_lt_mul_of_pos_left v (splitGap_pos _))

def hSpan (g : Grid ℤ) (j : Fin 3) : ℤ := g 0 (right j)^3-g 0 (left j)^3
def vSpan (g : Grid ℤ) (i : Fin 3) : ℤ := g (right i) 0^3-g (left i) 0^3

private theorem chart_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    0 < chartWeight (rectangle g i j) := by
  have o := (grid_rectangle hg i j).1
  exact mul_pos (numerator_pos (sub_pos.mpr o.2.1) _) (numerator_pos (sub_pos.mpr o.2.2.1) _)

theorem chart_cube {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    (chartWeight (rectangle g i j))^3 < splitGap (hSpan g j)*splitGap (vSpan g i) := by
  obtain ⟨o,eq⟩ := grid_rectangle hg i j
  have b := rectangle_cube o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2.1 eq
  change (chartWeight (rectangle g i j))^3 <
    splitGap (g (left i) (right j)^3-g (left i) (left j)^3)*
    splitGap (g (right i) (left j)^3-g (left i) (left j)^3) at b
  have h : g (left i) (right j)^3-g (left i) (left j)^3=hSpan g j := by
    unfold hSpan
    linarith only [AxialSearch.rectangle hg (left i) 0 (left j) (right j)]
  have v : g (right i) (left j)^3-g (left i) (left j)^3=vSpan g i := by
    unfold vSpan
    linarith only [AxialSearch.rectangle hg (left i) (right i) (left j) 0]
  simpa only [h,v] using b

def pairWeight (g : Grid ℤ) (i j k l : Fin 3) : ℤ :=
  chartWeight (rectangle g i j)*chartWeight (rectangle g k l)

noncomputable def pairBudget (g : Grid ℤ) (i j k l : Fin 3) : ℤ :=
  splitGap (hSpan g j)*splitGap (hSpan g l)*(splitGap (vSpan g i)*splitGap (vSpan g k))

/-- Both matchings at a pivot have the same four-span split budget. -/
theorem pair_cube {g : Grid ℤ} (hg : SortedRootGrid g) (i j k l : Fin 3) :
    (pairWeight g i j k l)^3 < pairBudget g i j k l := by
  unfold pairWeight pairBudget
  rw [mul_pow]
  calc
    _ < (splitGap (hSpan g j)*splitGap (vSpan g i))*(splitGap (hSpan g l)*splitGap (vSpan g k)) :=
      (mul_lt_mul_of_pos_right (chart_cube hg i j) (pow_pos (chart_pos hg k l) _)).trans
      (mul_lt_mul_of_pos_left (chart_cube hg k l) (mul_pos (splitGap_pos _) (splitGap_pos _)))
    _ = _ := by ring

/-- Any pair's four split parts bound the height of the full primitive grid. -/
theorem crossing_split_height {g : Grid ℤ} (hg : g ∈ candidates) {i j k l u v : Fin 3}
    (ik : i≠k) (jl : j≠l) (ui : u≠i) (uk : u≠k) (vj : v≠j) (vl : v≠l) :
    (g 2 2)^3 < 512*pairBudget g i j k l := by
  obtain ⟨q,qp,_,lower⟩ := crossing_product hg ik jl ui uk vj vl
  have wpos : 0<pairWeight g i j k l := mul_pos (chart_pos hg.1 i j) (chart_pos hg.1 k l)
  have f : coverFactor i j k l ≤ 2 := by unfold coverFactor; split <;> decide
  have top : g 2 2 < 8*pairWeight g i j k l := by
    have a := mul_le_mul_of_nonneg_left (show 1≤q by omega) (hg.1.2.1 2 2).le
    rw [mul_one] at a
    have b := mul_le_mul_of_nonneg_right f wpos.le
    change g 2 2*q < 4*coverFactor i j k l*chartWeight (rectangle g i j)*chartWeight (rectangle g k l) at lower
    rw [show 4*coverFactor i j k l*chartWeight (rectangle g i j)*chartWeight (rectangle g k l) =
      4*(coverFactor i j k l*pairWeight g i j k l) by unfold pairWeight; ring] at lower
    linarith only [a,b,lower]
  have h := pow_lt_pow_left₀ top (hg.1.2.1 2 2).le (by decide : 3≠0)
  nlinarith only [h,pair_cube hg.1 i j k l]

noncomputable def pivotBudget (g : Grid ℤ) (r c : Fin 3) : ℤ :=
  pairBudget g (left r) (left c) (right r) (right c)

/-- The larger of the two products at any of the nine pivots obeys the common split budget. -/
theorem pivot_cube {g : Grid ℤ} (hg : SortedRootGrid g) (r c : Fin 3) :
    (max (pairWeight g (left r) (left c) (right r) (right c))
      (pairWeight g (left r) (right c) (right r) (left c)))^3 < pivotBudget g r c := by
  have e : pairBudget g (left r) (right c) (right r) (left c)=pivotBudget g r c := by
    unfold pivotBudget pairBudget
    ring
  have a := pair_cube hg (left r) (left c) (right r) (right c)
  have b := (pair_cube hg (left r) (right c) (right r) (left c)).trans_eq e
  rcases le_total (pairWeight g (left r) (left c) (right r) (right c))
      (pairWeight g (left r) (right c) (right r) (left c)) with h|h
  · rwa [max_eq_right h]
  · rw [max_eq_left h]
    exact a

/-- The split budget at each pivot supplies a primitive height inequality. -/
theorem pivot_height {g : Grid ℤ} (hg : g ∈ candidates) (r c : Fin 3) :
    (g 2 2)^3 < 512*pivotBudget g r c := by
  have dif (i : Fin 3) : left i≠right i := by fin_cases i <;> decide
  have fl (i : Fin 3) : i≠left i := by fin_cases i <;> decide
  have fr (i : Fin 3) : i≠right i := by fin_cases i <;> decide
  exact crossing_split_height hg (dif r) (dif c) (fl r) (fr r) (fl c) (fr c)

/-- Each rectangle weight occurs four times among the eighteen products. -/
theorem all_pivot_products (w : Fin 3 → Fin 3 → ℤ) :
    (∏ r, ∏ c, ((w (left r) (left c)*w (right r) (right c))*
      (w (left r) (right c)*w (right r) (left c)))) = (∏ i, ∏ j, w i j)^4 := by
  have l0 : left 0=1 := by decide
  have l1 : left 1=0 := by decide
  have l2 : left 2=0 := by decide
  have r0 : right 0=2 := by decide
  have r1 : right 1=2 := by decide
  have r2 : right 2=1 := by decide
  simp only [Fin.prod_univ_three,l0,l1,l2,r0,r1,r2]
  ring

#print axioms nonsplit_step
#print axioms numerator_cube
#print axioms pair_cube
#print axioms crossing_split_height
#print axioms pivot_cube
#print axioms pivot_height
#print axioms all_pivot_products

end OMA.SemiMagicCubes.WholeSquareIncrementSplitBudget
