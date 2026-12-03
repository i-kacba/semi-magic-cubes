import WholeSquareTieReadingProfile
import WholeSquarePhysicalScale
import WholeSquareNormGapLcm

/-! The exact gap content visible in the nine reduced complement numerators. -/
namespace OMA.SemiMagicCubes.WholeSquareProfileContentInverse

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (lo hi ratio)
open WholeSquareRectangleDefectShape (rowGap colGap)
open WholeSquareRectangleDefectLedger (axisProduct oppositeProduct diagonalProduct defect)
open WholeSquareTieReadingProfile (modulus modulus_dvd_iff)
open WholeSquarePhysicalScale (rowScale colScale crossGcd)
open WholeSquareArrangementCross (lineContent)

abbrev I := Fin 3

def min3 (w : I → ℕ) : ℕ := min (w 0) (min (w 1) (w 2))
def max3 (w : I → ℕ) : ℕ := max (w 0) (max (w 1) (w 2))

private theorem min3_le (w : I → ℕ) (i : I) : min3 w ≤ w i := by
  fin_cases i <;> simp [min3]

private theorem le_max3 (w : I → ℕ) (i : I) : w i ≤ max3 w := by
  fin_cases i <;> simp [max3]

private theorem min3_hit (w : I → ℕ) : ∃ i, w i = min3 w := by
  by_cases a : w 0 ≤ min (w 1) (w 2)
  · exact ⟨0, (min_eq_left a).symm⟩
  by_cases b : w 1 ≤ w 2
  · exact ⟨1, by rw [min3, min_eq_right (not_le.mp a).le, min_eq_left b]⟩
  · exact ⟨2, by rw [min3, min_eq_right (not_le.mp a).le, min_eq_right (not_le.mp b).le]⟩

private theorem max3_hit (w : I → ℕ) : ∃ i, w i = max3 w := by
  by_cases a : max (w 1) (w 2) ≤ w 0
  · exact ⟨0, (max_eq_left a).symm⟩
  by_cases b : w 1 ≤ w 2
  · exact ⟨2, by rw [max3, max_eq_right (not_le.mp a).le, max_eq_right b]⟩
  · exact ⟨1, by rw [max3, max_eq_right (not_le.mp a).le, max_eq_left (not_le.mp b).le]⟩

private theorem pair_index : ∀ i j : I, i ≠ j →
    ∃ k : I, (lo k = i ∧ hi k = j) ∨ (lo k = j ∧ hi k = i) := by decide

def swap (x : Grid ℕ) : Grid ℕ := fun i j => x j i

def GapLaw (step : I → ℕ) (x : Grid ℕ) : Prop :=
  ∀ i j, 3 * min (x i (lo j)) (x i (hi j)) ≤ step j ∧
    (x i (lo j) ≠ x i (hi j) → step j = 3 * min (x i (lo j)) (x i (hi j)))

abbrev lineDepth (x : Grid ℕ) (i : I) : ℕ := min3 (x i)
abbrev lineMax (x : Grid ℕ) : ℕ := max3 (lineDepth x)

def credit (x : Grid ℕ) (i j : I) : ℕ :=
  min (x (lo i) (lo j) + x (hi i) (hi j)) (x (lo i) (hi j) + x (hi i) (lo j))

def numeratorDepth (x : Grid ℕ) (v h : I → ℕ) (i j : I) : ℕ :=
  v i + h j - 3 * credit x i j

private theorem credit_swap (x : Grid ℕ) (i j : I) : credit (swap x) j i = credit x i j := by
  simp only [credit, swap]
  rw [add_comm (x (hi i) (lo j))]

private theorem choose_gap {x : Grid ℕ} {h : I → ℕ} (H : GapLaw h x)
    {i j k : I} (hne : x i j ≠ x i k) :
    ∃ l, h l = 3 * min (x i j) (x i k) ∧ min (x i (lo l)) (x i (hi l)) = min (x i j) (x i k) := by
  obtain ⟨l,⟨a,b⟩|⟨a,b⟩⟩ := pair_index j k (fun e => hne (congrArg (x i) e))
  · have step := (H i l).2 (by simpa only [a,b] using hne)
    exact ⟨l, by simpa only [a,b] using step, by rw [a,b]⟩
  · refine ⟨l, ?_, by rw [a,b,min_comm]⟩
    simpa only [a,b,min_comm] using (H i l).2 (by simpa only [a,b] using hne.symm)

private theorem content_le_gap {x : Grid ℕ} {h : I → ℕ} (H : GapLaw h x) :
    3 * lineMax x ≤ min3 h := by
  obtain ⟨i,hi'⟩ := max3_hit (lineDepth x)
  obtain ⟨j,hj⟩ := min3_hit h
  have a := min3_le (x i) (lo j)
  have b := min3_le (x i) (hi j)
  change 3*max3 (lineDepth x) ≤ min3 h
  rw [← hi', ← hj]
  exact (Nat.mul_le_mul_left 3 (le_min a b)).trans (H i j).1

private theorem row_uniform {x : Grid ℕ} {h : I → ℕ} (H : GapLaw h x)
    {i : I} (small : 3 * lineDepth x i < min3 h) : ∀ j, x i j = lineDepth x i := by
  obtain ⟨k,hk⟩ := min3_hit (x i)
  intro j
  by_contra diff
  have xne : x i j ≠ x i k := by simpa only [hk] using diff
  obtain ⟨l,hl,_⟩ := choose_gap H xne
  have le := min3_le (x i) j
  rw [hk, show min (x i j) (min3 (x i)) = min3 (x i) from min_eq_right le] at hl
  have bound := min3_le h l
  change 3 * min3 (x i) < min3 h at small
  omega

private theorem hit_line_min {x : Grid ℕ} {h : I → ℕ} (H : GapLaw h x)
    {i : I} (maximal : lineDepth x i = lineMax x) :
    ∃ j, h j = min3 h ∧ min (x i (lo j)) (x i (hi j)) = lineDepth x i := by
  by_cases uniform : ∀ j, x i j = lineDepth x i
  · obtain ⟨j,hj⟩ := min3_hit h
    exact ⟨j,hj,by rw [uniform,uniform,min_self]⟩
  push Not at uniform
  obtain ⟨j,hj⟩ := uniform
  obtain ⟨k,hk⟩ := min3_hit (x i)
  have xne : x i j ≠ x i k := by simpa only [hk] using hj
  obtain ⟨l,step,ends⟩ := choose_gap H xne
  have le := min3_le (x i) j
  rw [hk,min_eq_right le] at step ends
  refine ⟨l,?_,ends⟩
  have low := content_le_gap H
  have up := min3_le h l
  change x i k = lineDepth x i at hk
  change h l = 3 * lineDepth x i at step
  omega

/-- The selected row content removes exactly its cube depth from the
common numerator. A row containing a unit is uniform at these places. -/
private theorem row_dominant {x : Grid ℕ} {v h : I → ℕ}
    (H : GapLaw h x) (V : GapLaw v (swap x)) (unit : ∃ i j, x i j = 0)
    (deep : 0 < lineMax x) :
    lineMax (swap x) = 0 ∧ min3 v = 0 ∧
      (∀ i j, min3 h - 3*lineMax x ≤ numeratorDepth x v h i j) ∧
      ∃ i j, numeratorDepth x v h i j = min3 h - 3*lineMax x := by
  obtain ⟨r, hr⟩ := max3_hit (lineDepth x)
  change lineDepth x r = lineMax x at hr
  obtain ⟨u,c,unit⟩ := unit
  have hu : lineDepth x u = 0 := by
    have b := min3_le (x u) c
    change lineDepth x u ≤ x u c at b
    omega
  have ha := content_le_gap H
  have uniform := row_uniform H (i := u) (by omega)
  have uz (j : I) : x u j = 0 := (uniform j).trans hu
  have ec : lineMax (swap x) = 0 := by
    obtain ⟨j,hj⟩ := max3_hit (lineDepth (swap x))
    have b := min3_le (swap x j) u
    change lineDepth (swap x) j ≤ x u j at b
    rw [uz] at b
    change lineDepth (swap x) j = lineMax (swap x) at hj
    omega
  have rne : r ≠ u := by intro eq; rw [eq,hu] at hr; omega
  have rn (j : I) : x r j ≠ 0 := by
    have b := min3_le (x r) j
    change lineDepth x r ≤ x r j at b
    omega
  have pair : ∃ i, v i = 0 ∧ ∀ j,
      credit x i j = min (x r (lo j)) (x r (hi j)) := by
    obtain ⟨i,⟨il,ih⟩|⟨il,ih⟩⟩ := pair_index r u rne
    · have step := (V 0 i).2 (by simpa only [swap,il,ih,uz] using rn 0)
      exact ⟨i, by simpa [swap,il,ih,uz] using step,
        fun j => by simp [credit,il,ih,uz]⟩
    · have step := (V 0 i).2 (by simpa only [swap,il,ih,uz] using (Ne.symm (rn 0)))
      exact ⟨i, by simpa [swap,il,ih,uz] using step,
        fun j => by simp [credit,il,ih,uz,min_comm]⟩
  obtain ⟨i,vi,cross⟩ := pair
  have bv : min3 v = 0 := by have b := min3_le v i; omega
  refine ⟨ec,bv,?_,?_⟩
  · intro k l
    by_cases eq : min3 h = 3 * lineMax x
    · simp [eq]
    have unif (t j : I) : x t j = lineDepth x t :=
      row_uniform H (i := t) (by have b : lineDepth x t ≤ lineMax x := le_max3 (lineDepth x) t; omega) j
    have low := (V (lo l) k).1
    change 3 * min (x (lo k) (lo l)) (x (hi k) (lo l)) ≤ v k at low
    rw [unif (lo k),unif (hi k)] at low
    have u₁ := le_max3 (lineDepth x) (lo k)
    have u₂ := le_max3 (lineDepth x) (hi k)
    have hh := min3_le h l
    unfold numeratorDepth credit
    simp only [unif, min_self]
    rw [←min_add_max (lineDepth x (lo k)) (lineDepth x (hi k))]
    have b : max (lineDepth x (lo k)) (lineDepth x (hi k)) ≤ lineMax x := max_le u₁ u₂
    omega
  · obtain ⟨j,hj,ends⟩ := hit_line_min H hr
    exact ⟨i,j,by simp [numeratorDepth,vi,hj,cross,ends,hr]⟩

/-- Exact minimum of all nine reduced numerator depths, including the
whole-line correction on each axis. -/
theorem least_numerator_depth {x : Grid ℕ} {v h : I → ℕ}
    (H : GapLaw h x) (V : GapLaw v (swap x)) (unit : ∃ i j, x i j = 0) :
    let m := min3 v + min3 h - 3*(lineMax x + lineMax (swap x))
    (∀ i j, m ≤ numeratorDepth x v h i j) ∧ ∃ i j, numeratorDepth x v h i j = m := by
  dsimp only
  by_cases dr : 0 < lineMax x
  · obtain ⟨dc,b,low,i,j,hit⟩ := row_dominant H V unit dr
    simpa only [dc,b,zero_add,add_zero] using ⟨low,⟨i,j,hit⟩⟩
  by_cases dc : 0 < lineMax (swap x)
  · have su : ∃ i j, swap x i j = 0 := by obtain ⟨i,j,e⟩ := unit; exact ⟨j,i,e⟩
    have hs : swap (swap x) = x := rfl
    obtain ⟨dr,a,low,j,i,hit⟩ := row_dominant V (hs.symm ▸ H) su dc
    rw [hs] at dr
    simp only [dr,a,zero_add,add_zero]
    have turn (i j : I) : numeratorDepth (swap x) h v j i = numeratorDepth x v h i j := by
      rw [numeratorDepth,numeratorDepth,credit_swap,add_comm (h j)]
    exact ⟨fun i j => (turn i j) ▸ low j i,⟨i,j,(turn i j) ▸ hit⟩⟩
  have zr : lineMax x = 0 := by omega
  have zc : lineMax (swap x) = 0 := by omega
  have kill {y : Grid ℕ} {a : I → ℕ} (A : GapLaw a y) (m : lineMax y = 0)
      (nz : 0 < min3 a) : ∀ i j, y i j = 0 := by
    intro i j
    have le : lineDepth y i ≤ lineMax y := le_max3 (lineDepth y) i
    have z : lineDepth y i = 0 := by omega
    have c := row_uniform A (i := i) (by omega) j
    exact c.trans z
  simp only [zr,zc,add_zero,mul_zero,Nat.sub_zero]
  obtain ⟨i,hi'⟩ := min3_hit v
  obtain ⟨j,hj⟩ := min3_hit h
  by_cases nz : 0 < min3 h ∨ 0 < min3 v
  · have zero (r c : I) : x r c = 0 := by
      rcases nz with hpos|vpos
      · exact kill H zr hpos r c
      · exact kill V zc vpos c r
    simp only [numeratorDepth,credit,zero,add_zero,min_self,mul_zero,Nat.sub_zero]
    exact ⟨fun r c => Nat.add_le_add (min3_le v r) (min3_le h c),⟨i,j,by rw [hi',hj]⟩⟩
  · have vz : min3 v = 0 := by omega
    have hz : min3 h = 0 := by omega
    exact ⟨fun _ _ => by simp [vz,hz], i,j,by simp [numeratorDepth,hi',hj,vz,hz]⟩

abbrev depth (p n : ℕ) := n.factorization p

private theorem depth_mul (p : ℕ) {a b : ℕ} (a0 : 0 < a) (b0 : 0 < b) :
    depth p (a*b) = depth p a + depth p b := by
  simp only [depth, Nat.factorization_mul a0.ne' b0.ne', Finsupp.add_apply]

private theorem depth_cube (p n : ℕ) : depth p (n^3) = 3*depth p n := by
  simp only [depth, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

private theorem depth_dvd {p : ℕ} (hp : p.Prime) {x : ℤ} (xn : x ≠ 0) (k : ℕ) :
    (p:ℤ)^k ∣ x ↔ k ≤ depth p x.natAbs := by
  rw [← Int.natCast_pow]
  exact Int.dvd_natAbs.symm.trans (Int.natCast_dvd_natCast.trans
    (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr xn)))

private theorem cube_difference_depth {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (xz : x ≠ 0) (yz : y ≠ 0) (diff : y^3-x^3 ≠ 0) :
    let a := depth p x.natAbs
    let b := depth p y.natAbs
    let d := depth p (y^3-x^3).natAbs
    3*min a b ≤ d ∧ (a ≠ b → d = 3*min a b) := by
  dsimp only
  let a := depth p x.natAbs
  let b := depth p y.natAbs
  let d := depth p (y^3-x^3).natAbs
  have xd (k : ℕ) : (p:ℤ)^k ∣ x^3 ↔ k ≤ 3*a := by
    rw [depth_dvd hp (pow_ne_zero _ xz),Int.natAbs_pow,depth_cube]
  have yd (k : ℕ) : (p:ℤ)^k ∣ y^3 ↔ k ≤ 3*b := by
    rw [depth_dvd hp (pow_ne_zero _ yz),Int.natAbs_pow,depth_cube]
  have lower : 3*min a b ≤ d := (depth_dvd hp diff _).mp
    (dvd_sub ((yd _).mpr (Nat.mul_le_mul_left _ (min_le_right _ _)))
      ((xd _).mpr (Nat.mul_le_mul_left _ (min_le_left _ _))))
  refine ⟨lower,fun ne => le_antisymm ?_ lower⟩
  by_contra! h
  rcases lt_or_gt_of_ne ne with ab | ba
  · rw [min_eq_left ab.le] at h
    have dy := (yd (3*a+1)).mpr (by omega)
    have dd := (depth_dvd hp diff (3*a+1)).mpr (by omega)
    have dx : (p:ℤ)^(3*a+1) ∣ x^3 := by simpa using dvd_sub dy dd
    have impossible := (xd _).mp dx
    omega
  · rw [min_eq_right ba.le] at h
    have dx := (xd (3*b+1)).mpr (by omega)
    have dd := (depth_dvd hp diff (3*b+1)).mpr (by omega)
    have dy : (p:ℤ)^(3*b+1) ∣ y^3 := by simpa using dvd_add dd dx
    have impossible := (yd _).mp dy
    omega

def rootDepth (p : ℕ) (g : Grid ℤ) : Grid ℕ := fun i j => depth p (g i j).natAbs
def verticalDepth (p : ℕ) (g : Grid ℤ) : I → ℕ := fun i => depth p (rowGap g i).natAbs
def horizontalDepth (p : ℕ) (g : Grid ℤ) : I → ℕ := fun j => depth p (colGap g j).natAbs

private theorem horizontal_law {g : Grid ℤ} (hg : g∈candidates) {p : ℕ} (hp : p.Prime) :
    GapLaw (horizontalDepth p g) (rootDepth p g) := by
  intro i j
  have eq : colGap g j = g i (hi j)^3-g i (lo j)^3 := by
    unfold colGap
    linarith only [AxialSearch.rectangle hg.1 i 0 (hi j) (lo j)]
  have n := (WholeSquareRectangleDefectLedger.col_pos hg.1 j).ne'
  have cmp := cube_difference_depth hp (hg.1.2.1 i (lo j)).ne' (hg.1.2.1 i (hi j)).ne' (eq ▸ n)
  dsimp only at cmp
  rw [←eq] at cmp
  exact cmp

private theorem vertical_law {g : Grid ℤ} (hg : g∈candidates) {p : ℕ} (hp : p.Prime) :
    GapLaw (verticalDepth p g) (swap (rootDepth p g)) := by
  exact horizontal_law (WholeSquareSixShiftShared.transposed hg) hp

private theorem primitive_unit {g : Grid ℤ} (hg : g∈candidates) {p : ℕ} (hp : p.Prime) :
    ∃ i j, rootDepth p g i j = 0 := by
  by_contra! all
  apply hg.2 p hp
  intro i j
  have h := (hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr (hg.1.2.1 i j).ne')).mpr
    (Nat.one_le_iff_ne_zero.mpr (all i j))
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)

private theorem ratio_reduction {n d : ℕ} (dp : 0 < d) :
    let q := (n:ℚ)/d
    q.num.natAbs * n.gcd d = n ∧ q.den * n.gcd d = d := by
  let q := (n:ℚ)/d
  let k := n.gcd d
  have den : q.den*k=d := by
    rw [show q=mkRat (n:ℤ) d by simp [q,Rat.mkRat_eq_div],Rat.den_mkRat,
      if_neg dp.ne',Int.natAbs_natCast]
    rw [Nat.gcd_comm d n]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right n d)
  have eq : (q.num:ℚ)*(k:ℚ) = (n:ℚ) := calc
    _ = (q*(q.den:ℚ))*(k:ℚ) := by rw [Rat.mul_den_eq_num]
    _ = _ := by
      rw [mul_assoc, ←Nat.cast_mul, den]
      exact div_mul_cancel₀ _ (by exact_mod_cast dp.ne')
  have e : q.num*(k:ℤ)=(n:ℤ) := by exact_mod_cast eq
  exact ⟨by simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs e, den⟩

private theorem diag_pos {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    0 < diagonalProduct g (i,j) :=
  Int.natAbs_pos.mpr (mul_pos (hg.1.2.1 _ _) (hg.1.2.1 _ _)).ne'

private theorem root_ratio {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    ratio g i j = (diagonalProduct g (i,j):ℚ)/oppositeProduct g (i,j) := by
  have num : ((diagonalProduct g (i,j):ℕ):ℤ) = g (lo i) (lo j)*g (hi i) (hi j) :=
    Int.natAbs_of_nonneg (mul_pos (hg.1.2.1 _ _) (hg.1.2.1 _ _)).le
  have den : ((oppositeProduct g (i,j):ℕ):ℤ) = g (lo i) (hi j)*g (hi i) (lo j) :=
    Int.natAbs_of_nonneg (mul_pos (hg.1.2.1 _ _) (hg.1.2.1 _ _)).le
  have nq : (diagonalProduct g (i,j):ℚ) = (g (lo i) (lo j):ℚ)*g (hi i) (hi j) := by exact_mod_cast num
  have dq : (oppositeProduct g (i,j):ℚ) = (g (lo i) (hi j):ℚ)*g (hi i) (lo j) := by exact_mod_cast den
  rw [nq,dq]
  rfl

private theorem depth_credit {g : Grid ℤ} (hg : g∈candidates) (p : ℕ) (i j : I) :
    depth p ((diagonalProduct g (i,j)).gcd (oppositeProduct g (i,j))) = credit (rootDepth p g) i j := by
  change ((diagonalProduct g (i,j)).gcd (oppositeProduct g (i,j))).factorization p = _
  rw [Nat.factorization_gcd (diag_pos hg i j).ne' (WholeSquareRectangleDefectLedger.oppositeProduct_pos hg.1 (i,j)).ne',
    Finsupp.inf_apply]
  have nz (i j : I) : 0 < (g i j).natAbs := Int.natAbs_pos.mpr (hg.1.2.1 i j).ne'
  unfold diagonalProduct oppositeProduct credit rootDepth
  simp only [WholeSquareRectangleDefectShape.upperRight,WholeSquareRectangleDefectShape.lowerLeft, Int.natAbs_mul]
  change min (depth p ((g (lo i) (lo j)).natAbs*(g (hi i) (hi j)).natAbs))
    (depth p ((g (lo i) (hi j)).natAbs*(g (hi i) (lo j)).natAbs)) = _
  rw [depth_mul p (nz _ _) (nz _ _),depth_mul p (nz _ _) (nz _ _)]

private theorem numerator_pos {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    0 < (defect g (i,j)).num.natAbs := by
  unfold defect
  exact Int.natAbs_pos.mpr (Rat.num_pos.mpr (sub_pos.mpr (pow_lt_one₀
    (WholeSquareMixedCubicBand.ratio_range hg i j).1.le
    (WholeSquareMixedCubicBand.ratio_range hg i j).2 (by decide)))).ne'

theorem actual_numerator_depth {g : Grid ℤ} (hg : g∈candidates) (p : ℕ) (i j : I) :
    depth p (defect g (i,j)).num.natAbs =
      numeratorDepth (rootDepth p g) (verticalDepth p g) (horizontalDepth p g) i j := by
  have ap := WholeSquareRectangleDefectLedger.axisProduct_pos hg.1 (i,j)
  have bp := WholeSquareRectangleDefectLedger.oppositeProduct_pos hg.1 (i,j)
  have cpos := Nat.gcd_pos_of_pos_left (oppositeProduct g (i,j)) (diag_pos hg i j)
  have num := (ratio_reduction (n := axisProduct g (i,j)) (pow_pos bp 3)).1
  rw [Nat.cast_pow, ← WholeSquareRectangleDefectLedger.defect_ratio hg.1 (i,j),
    WholeSquareRectangleDefectLedger.individual_content hg.1] at num
  have dnum := congrArg (depth p) num
  have a : axisProduct g (i,j) = (rowGap g i).natAbs * (colGap g j).natAbs := Int.natAbs_mul _ _
  rw [depth_mul p (numerator_pos hg i j) (pow_pos cpos 3), depth_cube, depth_credit hg, a,
    depth_mul p (Int.natAbs_pos.mpr (WholeSquareRectangleDefectLedger.row_pos hg.1 i).ne')
      (Int.natAbs_pos.mpr (WholeSquareRectangleDefectLedger.col_pos hg.1 j).ne')] at dnum
  unfold numeratorDepth verticalDepth horizontalDepth
  omega

def commonNumerator (g : Grid ℤ) := modulus (fun i j => (ratio g i j)^3)

theorem common_numerator_depth {g : Grid ℤ} (hg : g∈candidates) {p : ℕ} (hp : p.Prime) :
    depth p (commonNumerator g) = min3 (verticalDepth p g)+min3 (horizontalDepth p g) -
      3*(lineMax (rootDepth p g)+lineMax (swap (rootDepth p g))) := by
  obtain ⟨low,i,j,hit⟩ := least_numerator_depth (horizontal_law hg hp) (vertical_law hg hp) (primitive_unit hg hp)
  let k := min3 (verticalDepth p g)+min3 (horizontalDepth p g) -
      3*(lineMax (rootDepth p g)+lineMax (swap (rootDepth p g)))
  have np := WholeSquareTieReadingProfile.modulus_pos hg
  apply le_antisymm
  · have d : commonNumerator g ∣ (defect g (i,j)).num.natAbs :=
      (modulus_dvd_iff _ _).mp (dvd_refl _) i j
    have le := (Nat.factorization_le_iff_dvd np.ne' (numerator_pos hg i j).ne').mpr d p
    change depth p (commonNumerator g) ≤ depth p (defect g (i,j)).num.natAbs at le
    rwa [actual_numerator_depth hg, hit] at le
  · apply (hp.pow_dvd_iff_le_factorization np.ne').mp
    apply (modulus_dvd_iff _ _).mpr
    intro r c
    change p^k ∣ (defect g (r,c)).num.natAbs
    apply (hp.pow_dvd_iff_le_factorization (numerator_pos hg r c).ne').mpr
    change k ≤ depth p (defect g (r,c)).num.natAbs
    rw [actual_numerator_depth hg]
    exact low r c

def lcm3 (a : I → ℕ) := (a 0).lcm ((a 1).lcm (a 2))
def rowLCM (g : Grid ℤ) := lcm3 (rowScale g)
def colLCM (g : Grid ℤ) := lcm3 (colScale g)
def verticalContent (g : Grid ℤ) := lineContent fun i => (rowGap g i).natAbs
def horizontalContent (g : Grid ℤ) := lineContent fun j => (colGap g j).natAbs

private theorem depth_content (p : ℕ) (a : I → ℕ) (pos : ∀ i, 0 < a i) :
    depth p (lineContent a) = min3 (fun i => depth p (a i)) := by
  rw [lineContent, depth, Nat.factorization_gcd (pos 0).ne' (Nat.gcd_pos_of_pos_left _ (pos 1)).ne',
    Nat.factorization_gcd (pos 1).ne' (pos 2).ne', Finsupp.inf_apply, Finsupp.inf_apply]
  rfl

private theorem lcm3_pos (a : I → ℕ) (pos : ∀ i, 0 < a i) : 0 < lcm3 a :=
  Nat.pos_of_ne_zero (Nat.lcm_ne_zero (pos 0).ne' (Nat.lcm_ne_zero (pos 1).ne' (pos 2).ne'))

private theorem depth_lcm3 (p : ℕ) (a : I → ℕ) (pos : ∀ i, 0 < a i) :
    depth p (lcm3 a) = max3 (fun i => depth p (a i)) := by
  rw [lcm3, depth, Nat.factorization_lcm (pos 0).ne' (Nat.lcm_ne_zero (pos 1).ne' (pos 2).ne'),
    Nat.factorization_lcm (pos 1).ne' (pos 2).ne', Finsupp.sup_apply, Finsupp.sup_apply]
  rfl

private theorem root_pos {g : Grid ℤ} (hg : g∈candidates) (i j : I) : 0 < (g i j).natAbs :=
  Int.natAbs_pos.mpr (hg.1.2.1 i j).ne'

private theorem factors_pos {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    0 < rowScale g i ∧ 0 < colScale g j ∧ 0 < crossGcd g i j := by
  have pos := root_pos hg i j
  rw [WholeSquarePhysicalScale.cell_factors hg.1 hg.2 i j] at pos
  simp only [Nat.pos_iff_ne_zero,mul_ne_zero_iff] at pos ⊢
  exact ⟨pos.1.1,pos.1.2,pos.2⟩

private theorem row_depth {g : Grid ℤ} (hg : g∈candidates) (p : ℕ) (i : I) :
    depth p (rowScale g i) = lineDepth (rootDepth p g) i := depth_content p _ (root_pos hg i)

private theorem col_depth {g : Grid ℤ} (hg : g∈candidates) (p : ℕ) (j : I) :
    depth p (colScale g j) = lineDepth (swap (rootDepth p g)) j := depth_content p _ (fun i => root_pos hg i j)

/-- The nine reduced numerators detect the product of the two gap
contents after stripping the full cube of the line lcms. -/
theorem exact_common_modulus {g : Grid ℤ} (hg : g∈candidates) :
    commonNumerator g * (rowLCM g * colLCM g)^3 = verticalContent g * horizontalContent g := by
  have rp (i : I) := (factors_pos hg i 0).1
  have cp (j : I) := (factors_pos hg 0 j).2.1
  have rv (i : I) := Int.natAbs_pos.mpr (WholeSquareRectangleDefectLedger.row_pos hg.1 i).ne'
  have cv (j : I) := Int.natAbs_pos.mpr (WholeSquareRectangleDefectLedger.col_pos hg.1 j).ne'
  have rvpos : 0 < verticalContent g := Nat.gcd_pos_of_pos_left _ (rv 0)
  have cvpos : 0 < horizontalContent g := Nat.gcd_pos_of_pos_left _ (cv 0)
  have rpos : 0 < rowLCM g := lcm3_pos _ rp
  have cpos : 0 < colLCM g := lcm3_pos _ cp
  have npos : 0 < commonNumerator g := WholeSquareTieReadingProfile.modulus_pos hg
  have lhs := mul_pos npos (pow_pos (mul_pos rpos cpos) 3)
  have rhs := mul_pos rvpos cvpos
  have both (p : ℕ) (hp : p.Prime) :
      depth p (commonNumerator g * (rowLCM g * colLCM g)^3) =
      depth p (verticalContent g * horizontalContent g) := by
    rw [depth_mul p npos (pow_pos (mul_pos rpos cpos) 3), depth_cube, depth_mul p rpos cpos,
      depth_mul p rvpos cvpos]
    rw [show depth p (verticalContent g) = min3 (verticalDepth p g) from depth_content p _ rv,
      show depth p (horizontalContent g) = min3 (horizontalDepth p g) from depth_content p _ cv]
    have rd : depth p (rowLCM g) = lineMax (rootDepth p g) := by
      rw [rowLCM,depth_lcm3 p _ rp]
      congr 1
      exact funext (row_depth hg p)
    have cd : depth p (colLCM g) = lineMax (swap (rootDepth p g)) := by
      rw [colLCM,depth_lcm3 p _ cp]
      congr 1
      exact funext (col_depth hg p)
    rw [rd,cd,common_numerator_depth hg hp]
    have a := content_le_gap (horizontal_law hg hp)
    have b := content_le_gap (vertical_law hg hp)
    omega
  apply Nat.dvd_antisymm
  · exact (Nat.factorization_prime_le_iff_dvd lhs.ne' rhs.ne').mp fun p hp => (both p hp).le
  · exact (Nat.factorization_prime_le_iff_dvd rhs.ne' lhs.ne').mp fun p hp => (both p hp).ge

def profileBudget (g : Grid ℤ) := Finset.univ.lcm fun k : I×I =>
    (ratio g k.1 k.2).num.natAbs * (ratio g k.1 k.2).den

private theorem profile_num_pos {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    0 < (ratio g i j).num.natAbs :=
  Int.natAbs_pos.mpr (Rat.num_pos.mpr (WholeSquareMixedCubicBand.ratio_range hg i j).1).ne'

private theorem budget_pos {g : Grid ℤ} (hg : g∈candidates) : 0 < profileBudget g :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun k _ =>
    (mul_pos (profile_num_pos hg k.1 k.2) (ratio g k.1 k.2).den_pos).ne')

private theorem depth_ratio_balance {g : Grid ℤ} (hg : g∈candidates) (p : ℕ) (i j : I) :
    depth p (ratio g i j).num.natAbs + rootDepth p g (lo i) (hi j) + rootDepth p g (hi i) (lo j) =
      depth p (ratio g i j).den + rootDepth p g (lo i) (lo j) + rootDepth p g (hi i) (hi j) := by
  have a := diag_pos hg i j
  have b := WholeSquareRectangleDefectLedger.oppositeProduct_pos hg.1 (i,j)
  have c := Nat.gcd_pos_of_pos_left (oppositeProduct g (i,j)) a
  obtain ⟨n,d⟩ := ratio_reduction (n := diagonalProduct g (i,j)) b
  rw [← root_ratio hg i j] at n d
  have ne := congrArg (depth p) n
  have de := congrArg (depth p) d
  rw [depth_mul p (profile_num_pos hg i j) c] at ne
  rw [depth_mul p (ratio g i j).den_pos c] at de
  have da : depth p (diagonalProduct g (i,j)) = rootDepth p g (lo i) (lo j) + rootDepth p g (hi i) (hi j) := by
    simp only [diagonalProduct,rootDepth,Int.natAbs_mul]
    exact depth_mul p (root_pos hg _ _) (root_pos hg _ _)
  have db : depth p (oppositeProduct g (i,j)) = rootDepth p g (lo i) (hi j) + rootDepth p g (hi i) (lo j) := by
    simp only [oppositeProduct,rootDepth,WholeSquareRectangleDefectShape.upperRight,
      WholeSquareRectangleDefectShape.lowerLeft,Int.natAbs_mul]
    exact depth_mul p (root_pos hg _ _) (root_pos hg _ _)
  rw [da] at ne
  rw [db] at de
  omega

private theorem core_depth {g : Grid ℤ} (hg : g∈candidates) (p : ℕ) (i j : I) :
    rootDepth p g i j = lineDepth (rootDepth p g) i + lineDepth (swap (rootDepth p g)) j +
      depth p (crossGcd g i j) := by
  have c := congrArg (depth p) (WholeSquarePhysicalScale.cell_factors hg.1 hg.2 i j)
  obtain ⟨rp,cp,kp⟩ := factors_pos hg i j
  rw [depth_mul p (mul_pos rp cp) kp, depth_mul p rp cp, row_depth hg, col_depth hg] at c
  exact c

/-- A prime depth of a cell left after extracting both full line contents
is visible in the reduced numerator or denominator of some rectangle. -/
theorem residual_depth_visible {g : Grid ℤ} (hg : g∈candidates) (p : ℕ) (i j : I) :
    ∃ r c, depth p (crossGcd g i j) ≤
      depth p (ratio g r c).num.natAbs + depth p (ratio g r c).den := by
  let x := rootDepth p g
  obtain ⟨l,hl⟩ := min3_hit (x i)
  obtain ⟨k,hk⟩ := min3_hit (swap x j)
  change x i l = lineDepth x i at hl
  change x k j = lineDepth (swap x) j at hk
  have cell := core_depth hg p i j
  change x i j = lineDepth x i + lineDepth (swap x) j + depth p (crossGcd g i j) at cell
  by_cases ri : i = k
  · subst k
    exact ⟨0,0,by omega⟩
  by_cases cj : j = l
  · subst l
    exact ⟨0,0,by omega⟩
  obtain ⟨r,⟨rl,rh⟩|⟨rl,rh⟩⟩ := pair_index i k ri <;>
    obtain ⟨c,⟨cl,ch⟩|⟨cl,ch⟩⟩ := pair_index j l cj
  all_goals
    refine ⟨r,c,?_⟩
    have b := depth_ratio_balance hg p r c
    change depth p (ratio g r c).num.natAbs + x (lo r) (hi c) + x (hi r) (lo c) =
      depth p (ratio g r c).den + x (lo r) (lo c) + x (hi r) (hi c) at b
    rw [rl,rh,cl,ch] at b
    omega

theorem core_dvd_profileBudget {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    crossGcd g i j ∣ profileBudget g := by
  apply (Nat.factorization_prime_le_iff_dvd (factors_pos hg i j).2.2.ne' (budget_pos hg).ne').mp
  intro p _
  obtain ⟨r,c,h⟩ := residual_depth_visible hg p i j
  have a := profile_num_pos hg r c
  have b := (ratio g r c).den_pos
  have d : (ratio g r c).num.natAbs * (ratio g r c).den ∣ profileBudget g :=
    Finset.dvd_lcm (Finset.mem_univ (r,c))
  rw [← depth_mul p a b] at h
  exact h.trans ((Nat.factorization_le_iff_dvd (mul_pos a b).ne' (budget_pos hg).ne').mpr d p)

private theorem dvd_lcm3 (a : I → ℕ) (i : I) : a i ∣ lcm3 a := by
  fin_cases i
  · exact Nat.dvd_lcm_left ..
  · exact (Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_right ..)
  · exact (Nat.dvd_lcm_right ..).trans (Nat.dvd_lcm_right ..)

theorem cell_dvd_profile_contents {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    (g i j).natAbs ∣ rowLCM g * colLCM g * profileBudget g := by
  rw [WholeSquarePhysicalScale.cell_factors hg.1 hg.2 i j]
  exact mul_dvd_mul (mul_dvd_mul (dvd_lcm3 (rowScale g) i) (dvd_lcm3 (colScale g) j))
    (core_dvd_profileBudget hg i j)

private theorem content_dvd (a : I → ℕ) (i : I) : lineContent a ∣ a i := by
  unfold lineContent
  fin_cases i
  · exact Nat.gcd_dvd_left ..
  · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..)
  · exact (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)

private theorem primitive_column_scales {g : Grid ℤ} (hg : g∈candidates) :
    lineContent (colScale g) = 1 := by
  by_contra no
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd no
  apply hg.2 p hp
  intro i j
  have d := pd.trans (content_dvd (colScale g) j)
  have t : p ∣ (g i j).natAbs := by
    rw [WholeSquarePhysicalScale.cell_factors hg.1 hg.2]
    exact (d.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr t)

/-- Bounding the line content lcm on one axis suffices for an explicit
height bound at fixed profile, with arbitrary content on the opposite axis. -/
theorem height_from_row_contents {g : Grid ℤ} (hg : g∈candidates) :
    (g 2 2).natAbs ≤ (rowLCM g * profileBudget g)^3 := by
  let K := rowLCM g * profileBudget g
  let y (i j : I) := rowScale g i * crossGcd g i j
  let V := (rowGap g 1).natAbs
  let a (j : I) := (((y 2 j : ℤ)^3 - (y 0 j : ℤ)^3)).natAbs
  have yb (i j : I) : y i j ≤ K := by
    exact Nat.le_of_dvd (mul_pos (lcm3_pos _ (fun i => (factors_pos hg i 0).1)) (budget_pos hg))
      (mul_dvd_mul (dvd_lcm3 (rowScale g) i) (core_dvd_profileBudget hg i j))
  have ycast (i j : I) : g i j = (colScale g j:ℤ) * (y i j:ℤ) := by
    have n' : (g i j).natAbs = colScale g j * y i j := by rw [WholeSquarePhysicalScale.cell_factors hg.1 hg.2]; simp only [y]; ring
    have cast : ((g i j).natAbs:ℤ) = (colScale g j:ℤ)*(y i j:ℤ) := by exact_mod_cast n'
    rwa [Int.natAbs_of_nonneg (hg.1.2.1 i j).le] at cast
  have id (j : I) : (colScale g j:ℤ)^3 * ((y 2 j:ℤ)^3-(y 0 j:ℤ)^3) = rowGap g 1 := by
    have e : rowGap g 1 = g 2 j^3-g 0 j^3 := by
      change g 2 0^3 - g 0 0^3 = _
      linarith only [AxialSearch.rectangle hg.1 0 2 0 j]
    rw [e,ycast 2 j,ycast 0 j]
    ring
  have vp := WholeSquareRectangleDefectLedger.row_pos hg.1 1
  have dpos (j : I) : 0 < (y 2 j:ℤ)^3-(y 0 j:ℤ)^3 := by
    have ep : 0 < (colScale g j:ℤ) := by exact_mod_cast (factors_pos hg 0 j).2.1
    by_contra! le
    have h := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ep.le 3) le
    rw [id] at h
    exact vp.not_ge h
  have facts (j : I) : colScale g j ^ 3 * a j = V := by
    have h := congrArg Int.natAbs (id j)
    rwa [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h
  have limit (j : I) : a j ≤ K^3 := by
    have b : (y 2 j:ℤ) ≤ (K:ℤ) := by exact_mod_cast yb 2 j
    have p : (0:ℤ) ≤ (y 2 j:ℤ) := by positivity
    have h := (sub_le_self ((y 2 j:ℤ)^3) (by positivity : 0≤(y 0 j:ℤ)^3)).trans
      (pow_le_pow_left₀ p b 3)
    have ha : (a j:ℤ) = (y 2 j:ℤ)^3-(y 0 j:ℤ)^3 := Int.natAbs_of_nonneg (dpos j).le
    rw [←ha] at h
    exact_mod_cast h
  have lp : lcm3 a = V := WholeSquareNormGapLcm.three_gap_contents
    (factors_pos hg 0 0).2.1 (factors_pos hg 0 1).2.1 (factors_pos hg 0 2).2.1
    (facts 0) (facts 1) (facts 2) (primitive_column_scales hg)
  have dv : V ∣ a 0*a 1*a 2 := by
    rw [←lp,lcm3]
    apply Nat.lcm_dvd
    · exact (dvd_mul_right (a 0) (a 1)).trans (dvd_mul_right _ _)
    · apply Nat.lcm_dvd
      · exact (dvd_mul_left (a 1) (a 0)).trans (dvd_mul_right _ _)
      · exact dvd_mul_left _ _
  have apos (j : I) : 0 < a j := Int.natAbs_pos.mpr (dpos j).ne'
  have lp' : colScale g 2^3*a 2 ≤ a 0*a 1*a 2 := by
    rw [facts]
    exact Nat.le_of_dvd (mul_pos (mul_pos (apos 0) (apos 1)) (apos 2)) dv
  have ep : colScale g 2^3 ≤ (K^2)^3 := calc
    _ ≤ a 0*a 1 := Nat.le_of_mul_le_mul_right lp' (Int.natAbs_pos.mpr (dpos 2).ne')
    _ ≤ K^3*K^3 := Nat.mul_le_mul (limit 0) (limit 1)
    _ = _ := by ring
  have ep' : colScale g 2 ≤ K^2 :=
    (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (3:ℕ) ≠ 0)).mp ep
  calc
    (g 2 2).natAbs = colScale g 2*y 2 2 := by rw [ycast,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    _ ≤ K^2*K := Nat.mul_le_mul ep' (yb 2 2)
    _ = K^3 := by ring

private theorem transpose_budget (g : Grid ℤ) :
    profileBudget (WholeSquareMixedCubicBand.transpose g) = profileBudget g := by
  have d (g : Grid ℤ) : profileBudget (WholeSquareMixedCubicBand.transpose g) ∣ profileBudget g := by
    apply Finset.lcm_dvd
    rintro ⟨i,j⟩ _
    rw [WholeSquareSixShiftShared.ratio_transpose]
    exact Finset.dvd_lcm (Finset.mem_univ (j,i))
  apply Nat.dvd_antisymm (d g)
  exact d (WholeSquareMixedCubicBand.transpose g)

theorem height_from_col_contents {g : Grid ℤ} (hg : g∈candidates) :
    (g 2 2).natAbs ≤ (colLCM g * profileBudget g)^3 := by
  have bound := height_from_row_contents (WholeSquareSixShiftShared.transposed hg)
  rw [transpose_budget] at bound
  exact bound

private theorem row_cube_dvd_horizontal_content {g : Grid ℤ} (hg : g∈candidates) :
    rowLCM g ^ 3 ∣ horizontalContent g := by
  have rp (i : I) := (factors_pos hg i 0).1
  have a (i : I) := Int.natAbs_pos.mpr (WholeSquareRectangleDefectLedger.col_pos hg.1 i).ne'
  have ap : 0 < horizontalContent g := Nat.gcd_pos_of_pos_left _ (a 0)
  have dp : 0 < rowLCM g := lcm3_pos _ rp
  apply (Nat.factorization_prime_le_iff_dvd (pow_pos dp 3).ne' ap.ne').mp
  intro p hp
  have h : depth p (horizontalContent g) = min3 (horizontalDepth p g) := depth_content p _ a
  have r : depth p (rowLCM g) = lineMax (rootDepth p g) := by
    rw [rowLCM,depth_lcm3 p _ rp]
    congr 1
    exact funext (row_depth hg p)
  change depth p (rowLCM g ^ 3) ≤ depth p (horizontalContent g)
  rw [depth_cube,r,h]
  exact content_le_gap (horizontal_law hg hp)

/-- An absolute bound for the smaller numerical axis content suffices on
a fixed profile. The gcd of the two axes is a different quantity. -/
theorem height_from_smaller_axis_content {g : Grid ℤ} (hg : g∈candidates) :
    (g 2 2).natAbs ≤ (profileBudget g)^3 * min (horizontalContent g) (verticalContent g) := by
  have hp : 0 < horizontalContent g := Nat.gcd_pos_of_pos_left _
    (Int.natAbs_pos.mpr (WholeSquareRectangleDefectLedger.col_pos hg.1 0).ne')
  have vp : 0 < verticalContent g := Nat.gcd_pos_of_pos_left _
    (Int.natAbs_pos.mpr (WholeSquareRectangleDefectLedger.row_pos hg.1 0).ne')
  rw [← Nat.mul_min_mul_left]
  apply le_min
  · have e := height_from_row_contents hg
    rw [mul_pow,mul_comm (rowLCM g ^ 3)] at e
    exact e.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hp (row_cube_dvd_horizontal_content hg)))
  · have e := height_from_col_contents hg
    rw [mul_pow,mul_comm (colLCM g ^ 3)] at e
    have d : colLCM g ^ 3 ∣ verticalContent g := row_cube_dvd_horizontal_content (WholeSquareSixShiftShared.transposed hg)
    exact e.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd vp d))

/-- At the valuation profile of a single good branch above row zero,
all nine alternating root depths and numerator depths vanish even with
arbitrary depth in the other two row contents. -/
theorem row_branch_invisible (k : ℕ) :
    let x : Grid ℕ := fun i _ => if i = 0 then 0 else k
    let v : I → ℕ := fun i => if i = 0 then 3*k else 0
    let h : I → ℕ := fun _ => 3*k
    lineMax x = k ∧ lineMax (swap x) = 0 ∧ min3 v = 0 ∧ min3 h = 3*k ∧
      ∀ i j, x (lo i) (lo j)+x (hi i) (hi j) = x (lo i) (hi j)+x (hi i) (lo j) ∧
        numeratorDepth x v h i j = 0 := by
  dsimp only
  refine ⟨by simp [lineMax,lineDepth,min3,max3], by simp [lineMax,lineDepth,swap,min3,max3],
    by simp [min3], by simp [min3], fun i j => ⟨rfl, ?_⟩⟩
  fin_cases i <;> simp [lo,hi,numeratorDepth,credit,Fin.reduceFinMk]
  omega

#print axioms height_from_smaller_axis_content
#print axioms height_from_row_contents
#print axioms height_from_col_contents
#print axioms row_branch_invisible
#print axioms exact_common_modulus
#print axioms residual_depth_visible
#print axioms core_dvd_profileBudget
#print axioms cell_dvd_profile_contents
#print axioms least_numerator_depth
#print axioms actual_numerator_depth
#print axioms common_numerator_depth

end OMA.SemiMagicCubes.WholeSquareProfileContentInverse
