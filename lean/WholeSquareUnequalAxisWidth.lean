import WholeSquareUnequalAxisMinor
import WholeSquareGapRemainder

/-! The remaining row pair and a width bound in the two separate units. -/
namespace OMA.SemiMagicCubes.WholeSquareUnequalAxisWidth

open ResearchClaims PrimitiveRoots WholeSquareMixedDistortion WholeSquareRootStepProduct
open WholeSquareCoupledSecants WholeSquareUnequalAxisMinor

private theorem unit_row_area {p : ℕ} (hp : p.Prime) {g : Grid ℤ} (hg : SortedRootGrid g)
    {r : ℕ} (row : RowSteps g ((p:ℤ)^r)) (i j : Fin 3)
    (unit : ¬ (p:ℤ)∣g i 0 ∨ ¬ (p:ℤ)∣g j 0) : (p:ℤ)^(3*r)∣rowArea g i j := by
  let P := (p:ℤ)^r
  obtain ⟨u,hu⟩ := row i 0 1
  obtain ⟨v,hv⟩ := row i 0 2
  obtain ⟨x,hx⟩ := row j 0 1
  obtain ⟨y,hy⟩ := row j 0 2
  have a₁ : g i 1=g i 0+P*u := by linarith only [hu]
  have a₂ : g i 2=g i 0+P*v := by linarith only [hv]
  have b₁ : g j 1=g j 0+P*x := by linarith only [hx]
  have b₂ : g j 2=g j 0+P*y := by linarith only [hy]
  have e₁ := AxialSearch.rectangle hg i j 1 0
  have e₂ := AxialSearch.rectangle hg i j 2 0
  rw [a₁,b₁] at e₁
  rw [a₂,b₂] at e₂
  have pw := pair_power (r:=r) (s:=0) hp (Nat.zero_le r)
    (a:=g i 0) (b:=g j 0) (u:=u) (v:=v) (x:=x) (y:=y)
    (by simp) (by simp) (by simpa only [zero_add,pow_one] using unit)
    (by linarith only [e₁]) (by linarith only [e₂])
  have d : P∣u*y-v*x := by simpa only [Nat.sub_zero] using pw
  have e : rowArea g i j=P^2*(u*y-v*x) := by
    unfold rowArea WholeSquareSecantArea.area
    rw [a₁,a₂,b₁,b₂]
    ring
  rw [e, show (p:ℤ)^(3*r)=P^2*P by dsimp only [P]; rw [←pow_mul,←pow_add]; congr 1; omega]
  exact mul_dvd_mul_left _ d

def otherRows (i : Fin 3) : Fin 3 × Fin 3 := ![((1:Fin 3),2),(0,2),(0,1)] i

/-- With one unit row, the full third power is exactly the third-power
condition on the other two rows. -/
theorem third_iff_other_rows {p : ℕ} (hp : p.Prime) {g : Grid ℤ} (hg : SortedRootGrid g)
    {r : ℕ} (row : RowSteps g ((p:ℤ)^r)) (i : Fin 3) (unit : ¬ (p:ℤ)∣g i 0) :
    (p:ℤ)^(3*r)∣mixedDet g ↔ (p:ℤ)^(3*r)∣rowArea g (otherRows i).1 (otherRows i).2 := by
  have K : mixedDet g=rowArea g 0 1+rowArea g 1 2-rowArea g 0 2 := by
    linarith only [row_area_sum g]
  fin_cases i
  · change _ ↔ (p:ℤ)^(3*r)∣rowArea g 1 2
    have a := unit_row_area hp hg row 0 1 (Or.inl unit)
    have b := unit_row_area hp hg row 0 2 (Or.inl unit)
    constructor
    · intro d
      have e := dvd_sub (dvd_add d b) a
      rwa [show mixedDet g+rowArea g 0 2-rowArea g 0 1=rowArea g 1 2 by rw [K]; ring] at e
    · intro d
      rw [K]
      exact dvd_sub (dvd_add a d) b
  · change _ ↔ (p:ℤ)^(3*r)∣rowArea g 0 2
    have a := unit_row_area hp hg row 0 1 (Or.inr unit)
    have b := unit_row_area hp hg row 1 2 (Or.inl unit)
    constructor
    · intro d
      have e := dvd_sub (dvd_add a b) d
      rwa [show rowArea g 0 1+rowArea g 1 2-mixedDet g=rowArea g 0 2 by rw [K]; ring] at e
    · intro d
      rw [K]
      exact dvd_sub (dvd_add a b) d
  · change _ ↔ (p:ℤ)^(3*r)∣rowArea g 0 1
    have a := unit_row_area hp hg row 0 2 (Or.inr unit)
    have b := unit_row_area hp hg row 1 2 (Or.inr unit)
    constructor
    · intro d
      have e := dvd_sub (dvd_add d a) b
      rwa [show mixedDet g+rowArea g 0 2-rowArea g 1 2=rowArea g 0 1 by rw [K]; ring] at e
    · intro d
      rw [K]
      exact dvd_sub (dvd_add d b) a

theorem exists_unit_row {p : ℕ} (hp : p.Prime) {g : Grid ℤ} (prim : Primitive g)
    {r : ℕ} (rp : 0<r) (row : RowSteps g ((p:ℤ)^r)) : ∃ i, ¬ (p:ℤ)∣g i 0 := by
  by_contra! h
  apply prim p hp
  intro i j
  have d := dvd_add ((dvd_pow_self (p:ℤ) rp.ne').trans (row i 0 j)) (h i)
  simpa only [sub_add_cancel] using d

/-- At the two primes where cubing is linear on the residue field, even
an entirely nonunit scaled row pair retains one additional digit. -/
theorem scaled_pair_small_prime {p : ℕ} (hp : p=2 ∨ p=3) {x y : Fin 3 → ℤ}
    (h : ∀ j, (x j)^3-(x 0)^3=(y j)^3-(y 0)^3) :
    (p:ℤ)∣WholeSquareSecantArea.area x y := by
  let X (i : Fin 3) : ZMod p := x i
  let Y (i : Fin 3) : ZMod p := y i
  have lin : ∀ a : ZMod p, a^3=a := by rcases hp with rfl|rfl <;> decide +kernel
  have e (i : Fin 3) : X i-X 0=Y i-Y 0 := by
    have w := congrArg (fun z : ℤ => (z:ZMod p)) (h i)
    simpa only [Int.cast_sub,Int.cast_pow,lin,X,Y] using w
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  unfold WholeSquareSecantArea.area
  push_cast
  change (X 1-X 0)*(Y 2-Y 1)-(X 2-X 1)*(Y 1-Y 0)=0
  have eq : Y 2-Y 1=X 2-X 1 := by linear_combination e 1-e 2
  rw [eq,←e 1]
  ring

private theorem outside_square {g : Grid ℤ} (hg : SortedRootGrid g) :
    0<outside g ∧ 4*mixedDet g≤outside g^2 := by
  let a := mixed g 0 0
  let b := mixed g 0 1
  let c := mixed g 1 0
  let d := mixed g 1 1
  have pos (i j : Fin 2) : 0 < mixed g i j :=
    mixed_difference_pos _ _ _ _ (hg.2.1 _ _)
      (hg.2.2.1 i.castSucc j.castSucc_lt_succ) (hg.2.2.2.1 j.castSucc i.castSucc_lt_succ)
      (by linarith only [AxialSearch.rectangle hg i.castSucc i.succ j.castSucc j.succ])
  have sy := mixed_sum g
  change a+b+c+d=outside g at sy
  have q : 0<a+d := add_pos (pos 0 0) (pos 1 1)
  have s : a+d≤outside g := by linarith only [sy,pos 0 1,pos 1 0]
  refine ⟨q.trans_le s,?_⟩
  change 4*(a*d-b*c)≤outside g^2
  nlinarith only [pow_le_pow_left₀ q.le s 2,sq_nonneg (a-d),mul_pos (pos 0 1) (pos 1 0)]

/-- The height bound uses the whole width measured independently in both
integer units. A positive additional factor in the minor survives in it. -/
theorem width_of_credit {g : Grid ℤ} (hg : SortedRootGrid g) {R S F : ℤ} (rp : 0<R) (sp : 0<S)
    (row : RowSteps g R) (col : ColSteps g S) (dvd : (R*S)^2*F∣mixedDet g) :
    (g 2 2)^2*F < (((g 2 2-g 0 0)/R)*((g 2 2-g 0 0)/S))^2 := by
  let Z := g 2 2
  let W := Z-g 0 0
  let X := hor g
  let Y := ver g
  let δ := outside g
  have zp : 0<Z := hg.2.1 2 2
  have xp : 0<X := sub_pos.mpr (hg.2.2.1 0 (by decide))
  have yp : 0<Y := sub_pos.mpr (hg.2.2.2.1 0 (by decide))
  obtain ⟨dp,upper⟩ := outside_square hg
  have k := Int.le_of_dvd (mixed_det_positive hg) dvd
  have lower : (Z^2*F)*(R*S)^2 < (X*Y)^2 := by
    have h := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left k (by decide : (0:ℤ)≤4)).trans upper)
      (sq_nonneg Z)
    have g := pow_lt_pow_left₀ (outer_mixed_upper hg) (mul_nonneg zp.le dp.le) (by decide : 2≠0)
    nlinarith only [h,g]
  have eq : (X*Y)^2=((X/R)*(Y/S))^2*(R*S)^2 := by
    calc
      _ = ((X/R*R)*(Y/S*S))^2 := by
        rw [Int.ediv_mul_cancel (show R∣X from row 0 0 2),Int.ediv_mul_cancel (show S∣Y from col 0 0 2)]
      _ = _ := by ring
  rw [eq] at lower
  have cut := lt_of_mul_lt_mul_right lower (sq_nonneg (R*S))
  have wh : X≤W := by
    dsimp [X,hor,W,Z]
    linarith only [hg.2.2.2.1 2 (by decide : (0:Fin 3)<2)]
  have wv : Y≤W := by
    dsimp [Y,ver,W,Z]
    linarith only [hg.2.2.1 2 (by decide : (0:Fin 3)<2)]
  have xy : (X/R)*(Y/S)≤(W/R)*(W/S) :=
    mul_le_mul (Int.ediv_le_ediv rp wh) (Int.ediv_le_ediv sp wv)
      (Int.ediv_nonneg yp.le sp.le) (Int.ediv_nonneg (xp.le.trans wh) rp.le)
  exact cut.trans_le (pow_le_pow_left₀
    (mul_nonneg (Int.ediv_nonneg xp.le rp.le) (Int.ediv_nonneg yp.le sp.le)) xy 2)

theorem coprime_width {g : Grid ℤ} (hg : SortedRootGrid g) {R S : ℤ} (rp : 0<R) (sp : 0<S)
    (cop : IsCoprime R S) (row : RowSteps g R) (col : ColSteps g S) :
    (g 2 2)^2*(retained g R*retained (fun i j => g j i) S) <
      (((g 2 2-g 0 0)/R)*((g 2 2-g 0 0)/S))^2 :=
  width_of_credit hg rp sp row col (coprime_axes_dvd hg rp sp cop row col)

private theorem retained_positive (g : Grid ℤ) {P : ℤ} (pp : 0<P) : 0<retained g P := by
  have e : retained g P*(Int.gcd P (rowLoss g):ℤ)=P := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  exact pos_of_mul_pos_left (e.symm ▸ pp) (by positivity)

/-- Remove the overlap of each third factor with the opposite square
already present in the baseline. The lcm counts any shared credit once. -/
def extra (g : Grid ℤ) (R S : ℤ) : ℤ :=
  ((WholeSquareGapRemainder.remainder (retained g R) (S^2)).natAbs.lcm
    (WholeSquareGapRemainder.remainder (retained (fun i j => g j i) S) (R^2)).natAbs : ℕ)

theorem axes_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {R S : ℤ} (rp : 0<R) (sp : 0<S) (row : RowSteps g R) (col : ColSteps g S) :
    (R*S)^2*extra g R S∣mixedDet g := by
  let f : Grid ℤ := fun i j => g j i
  obtain ⟨k,hk⟩ := mixed_divisibility hg prim row col
  have h := axis_dvd hg rp row
  have v := axis_dvd (AxialSearch.transpose_grid hg) sp col
  rw [hk,mul_pow,mul_assoc] at h
  rw [mixedDet_transpose,hk,show (R*S)^2*k=S^2*(R^2*k) by ring] at v
  have dh := WholeSquareGapRemainder.complementary_dvd (retained_positive g rp)
    ((mul_dvd_mul_iff_left (pow_ne_zero 2 rp.ne')).mp h)
  have dv := WholeSquareGapRemainder.complementary_dvd (retained_positive f sp)
    ((mul_dvd_mul_iff_left (pow_ne_zero 2 sp.ne')).mp v)
  have both : extra g R S∣k := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [extra,Int.natAbs_natCast] using
      Nat.lcm_dvd (Int.natAbs_dvd_natAbs.mpr dh) (Int.natAbs_dvd_natAbs.mpr dv)
  rw [hk]
  exact mul_dvd_mul_left _ both

/-- A single bound on the entire grid for arbitrary axis divisors. -/
theorem axes_width {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {R S : ℤ} (rp : 0<R) (sp : 0<S) (row : RowSteps g R) (col : ColSteps g S) :
    (g 2 2)^2*extra g R S < (((g 2 2-g 0 0)/R)*((g 2 2-g 0 0)/S))^2 :=
  width_of_credit hg rp sp row col (axes_dvd hg prim rp sp row col)

#print axioms third_iff_other_rows
#print axioms exists_unit_row
#print axioms scaled_pair_small_prime
#print axioms width_of_credit
#print axioms coprime_width
#print axioms axes_dvd
#print axioms axes_width

end OMA.SemiMagicCubes.WholeSquareUnequalAxisWidth
