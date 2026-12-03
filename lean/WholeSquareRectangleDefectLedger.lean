import WholeSquareRectangleDefectShape

/-! Exact cancellation of the defect proportion for every pair of rectangles. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleDefectLedger

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (lo hi mixed ratio)
open WholeSquareRectangleDefectShape (Box gapGcd rowGap colGap upperRight lowerLeft)

def defect (g : Grid ℤ) (e : Box) : ℚ := 1 - ratio g e.1 e.2 ^ 3
def proportion (g : Grid ℤ) (e f : Box) : ℚ := defect g e / defect g f
def height (q : ℚ) : ℕ := max q.num.natAbs q.den

def axisProduct (g : Grid ℤ) (e : Box) : ℕ :=
  (rowGap g e.1 * colGap g e.2).natAbs

def oppositeProduct (g : Grid ℤ) (e : Box) : ℕ :=
  (g (upperRight e).1 (upperRight e).2 * g (lowerLeft e).1 (lowerLeft e).2).natAbs

private theorem ordered (i : Fin 3) : lo i < hi i := by fin_cases i <;> decide

theorem row_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) : 0 < rowGap g i :=
  sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) (hg.2.2.2.1 0 (ordered i)))

theorem col_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) : 0 < colGap g i :=
  sub_pos.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) (hg.2.2.1 0 (ordered i)))

theorem axisProduct_pos {g : Grid ℤ} (hg : SortedRootGrid g) (e : Box) :
    0 < axisProduct g e := Int.natAbs_pos.mpr (mul_pos (row_pos hg e.1) (col_pos hg e.2)).ne'

theorem oppositeProduct_pos {g : Grid ℤ} (hg : SortedRootGrid g) (e : Box) :
    0 < oppositeProduct g e := Int.natAbs_pos.mpr
      (mul_pos (hg.2.1 (upperRight e).1 (upperRight e).2) (hg.2.1 (lowerLeft e).1 (lowerLeft e).2)).ne'

private theorem rect {g : Grid ℤ} (hg : SortedRootGrid g) (i k j l : Fin 3) :
    (g i j : ℚ)^3+(g k l : ℚ)^3=(g k j : ℚ)^3+(g i l : ℚ)^3 := by
  exact_mod_cast AxialSearch.rectangle hg i k j l

theorem defect_ratio {g : Grid ℤ} (hg : SortedRootGrid g) (e : Box) :
    defect g e = (axisProduct g e : ℚ)/(oppositeProduct g e : ℚ)^3 := by
  let i := lo e.1
  let k := hi e.1
  let j := lo e.2
  let l := hi e.2
  have n : ((g i l : ℚ)*g k j) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast (hg.2.1 i l).ne') (by exact_mod_cast (hg.2.1 k j).ne')
  have d := WholeSquareCanonicalFibres.rectangle_det ((add_comm _ _).trans (rect hg i k j l))
  have h : (g i l : ℚ)^3-(g i j : ℚ)^3=(g 0 l : ℚ)^3-(g 0 j : ℚ)^3 := by
    linarith only [rect hg i 0 j l]
  have v : (g k j : ℚ)^3-(g i j : ℚ)^3=(g k 0 : ℚ)^3-(g i 0 : ℚ)^3 := by
    linarith only [rect hg i k j 0]
  have A : ((axisProduct g e : ℕ):ℤ)=rowGap g e.1*colGap g e.2 :=
    Int.natAbs_of_nonneg (mul_pos (row_pos hg e.1) (col_pos hg e.2)).le
  have B : ((oppositeProduct g e : ℕ):ℤ)=g i l*g k j :=
    Int.natAbs_of_nonneg (mul_pos (hg.2.1 i l) (hg.2.1 k j)).le
  have A' : (axisProduct g e : ℚ) =
      ((g k 0 : ℚ)^3-(g i 0 : ℚ)^3)*((g 0 l : ℚ)^3-(g 0 j : ℚ)^3) := by
    exact_mod_cast A
  have B' : (oppositeProduct g e : ℚ)=(g i l : ℚ)*g k j := by exact_mod_cast B
  rw [A',B']
  change 1-(((g i j : ℚ)*g k l)/((g i l : ℚ)*g k j))^3 = _
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero 3 n)).mpr
  rw [sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 3 n),d,h,v,mul_comm]

theorem proportion_eq {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Box) :
    proportion g e f = ((axisProduct g e : ℚ)/axisProduct g f)*
      ((oppositeProduct g f : ℚ)/oppositeProduct g e)^3 := by
  unfold proportion
  rw [defect_ratio hg e,defect_ratio hg f,div_pow]
  have a : (axisProduct g f : ℚ)≠0 := by exact_mod_cast (axisProduct_pos hg f).ne'
  have e0 : (oppositeProduct g e : ℚ)≠0 := by exact_mod_cast (oppositeProduct_pos hg e).ne'
  have f0 : (oppositeProduct g f : ℚ)≠0 := by exact_mod_cast (oppositeProduct_pos hg f).ne'
  field_simp [a,e0,f0]

theorem shape_proportion {g : Grid ℤ} (hg : SortedRootGrid g) {e f : Box}
    (t : WholeSquareRectangleDefectShape.Shape g e f) :
    proportion g e f = ((t.r:ℚ)/t.s)*((oppositeProduct g f : ℚ)/oppositeProduct g e)^3 := by
  have axis (e : Box) : (axisProduct g e : ℚ)=mixed g e.1 e.2 := by
    have e' : (axisProduct g e:ℤ)=rowGap g e.1*colGap g e.2 :=
      Int.natAbs_of_nonneg (mul_pos (row_pos hg e.1) (col_pos hg e.2)).le
    unfold mixed WholeSquareMixedCubicBand.verticalGap WholeSquareMixedCubicBand.horizontalGap
    unfold rowGap colGap at e'
    exact_mod_cast e'
  have gn : (t.G:ℚ)≠0 := by exact_mod_cast t.G_pos.ne'
  rw [proportion_eq hg,axis,axis,←t.r_mixed,←t.s_mixed,mul_div_mul_left _ _ (pow_ne_zero 2 gn)]

/-- Divide both entries of one positive rational fraction by their full gcd. -/
theorem reduce_fraction {n d : ℕ} (dp : 0<d) :
    ((n:ℚ)/d)=((n/n.gcd d:ℕ):ℚ)/(d/n.gcd d:ℕ) := by
  have k : (n.gcd d : ℚ)≠0 := by exact_mod_cast (Nat.gcd_pos_of_pos_right _ dp).ne'
  have E : (((n/n.gcd d:ℕ):ℚ)*(n.gcd d:ℚ))=(n:ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
  have F : (((d/n.gcd d:ℕ):ℚ)*(n.gcd d:ℚ))=(d:ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right n d)
  rw [←E,←F,mul_div_mul_right _ _ k]

theorem height_balance {n d : ℕ} (dp : 0<d) :
    height ((n:ℚ)/d) * n.gcd d = max n d := by
  let q : ℚ := (n:ℚ)/d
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
  have num : q.num.natAbs*k=n := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs e
  change max q.num.natAbs q.den*k = _
  rw [max_mul_of_nonneg _ _ (show 0≤k by omega),num,den]

private theorem gcd_cross {a b c d : ℕ} (az : a≠0) (bz : b≠0) (cz : c≠0) (dz : d≠0)
    (ab : a.Coprime b) (cd : c.Coprime d) :
    (a*c^3).gcd (b*d^3)=(a.gcd (d^3))*(b.gcd (c^3)) := by
  have x0 := mul_ne_zero az (pow_ne_zero 3 cz)
  have y0 := mul_ne_zero bz (pow_ne_zero 3 dz)
  have r0 : a.gcd (d^3)≠0 := Nat.gcd_ne_zero_left az
  have s0 : b.gcd (c^3)≠0 := Nat.gcd_ne_zero_left bz
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left x0) (mul_ne_zero r0 s0)
  intro p
  have A := congrArg (fun z : ℕ => z.factorization p) ab.gcd_eq_one
  have B := congrArg (fun z : ℕ => z.factorization p) cd.gcd_eq_one
  rw [Nat.factorization_gcd az bz,Finsupp.inf_apply] at A
  rw [Nat.factorization_gcd cz dz,Finsupp.inf_apply] at B
  simp at A B
  rw [Nat.factorization_gcd x0 y0,Finsupp.inf_apply,
    Nat.factorization_mul az (pow_ne_zero _ cz),Nat.factorization_mul bz (pow_ne_zero _ dz),
    Nat.factorization_mul r0 s0,Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_gcd az (pow_ne_zero _ dz),Nat.factorization_gcd bz (pow_ne_zero _ cz),
    Finsupp.inf_apply,Finsupp.inf_apply]
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  omega

/-- After removing the two same-kind gcds, only the two crossed gcds
between an axial factor and the opposite residual cube remain. -/
theorem split_height {a b c d : ℕ} (ap : 0<a) (bp : 0<b) (cp : 0<c) (dp : 0<d)
    (ab : a.Coprime b) (cd : c.Coprime d) :
    height (((a:ℚ)/b)*((c:ℚ)/d)^3) * ((a.gcd (d^3))*(b.gcd (c^3))) =
      max (a*c^3) (b*d^3) := by
  rw [←gcd_cross ap.ne' bp.ne' cp.ne' dp.ne' ab cd,div_pow,div_mul_div_comm]
  have ac : ((a*c^3:ℕ):ℚ) = (a:ℚ)*(c:ℚ)^3 := by push_cast; rfl
  have bd : ((b*d^3:ℕ):ℚ) = (b:ℚ)*(d:ℚ)^3 := by push_cast; rfl
  rw [← ac,← bd]
  exact height_balance (mul_pos bp (pow_pos dp 3))

def axisPart (g : Grid ℤ) (e f : Box) : ℕ :=
  axisProduct g e / (axisProduct g e).gcd (axisProduct g f)

def rootPart (g : Grid ℤ) (e f : Box) : ℕ :=
  oppositeProduct g e / (oppositeProduct g e).gcd (oppositeProduct g f)

def crossCancel (g : Grid ℤ) (e f : Box) : ℕ :=
  (axisPart g e f).gcd (rootPart g e f ^ 3) *
    (axisPart g f e).gcd (rootPart g f e ^ 3)

/-- Every ordered choice of two boxes has the same exact height balance,
with the cube-root factors of the two opposite diagonals reduced first. -/
theorem all_pairs {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Box) :
    height (proportion g e f) * crossCancel g e f =
      max (axisPart g e f * rootPart g f e ^ 3) (axisPart g f e * rootPart g e f ^ 3) := by
  let a := axisProduct g e
  let b := axisProduct g f
  let c := oppositeProduct g f
  let d := oppositeProduct g e
  have ap : 0<a := axisProduct_pos hg e
  have bp : 0<b := axisProduct_pos hg f
  have cp : 0<c := oppositeProduct_pos hg f
  have dp : 0<d := oppositeProduct_pos hg e
  rw [proportion_eq hg e f,reduce_fraction bp,reduce_fraction dp]
  unfold crossCancel axisPart rootPart
  change height (((a/a.gcd b:ℕ):ℚ)/(b/a.gcd b:ℕ) *
      (((c/c.gcd d:ℕ):ℚ)/(d/c.gcd d:ℕ))^3) *
      ((a/a.gcd b).gcd ((d/d.gcd c)^3)* (b/b.gcd a).gcd ((c/c.gcd d)^3)) =
    max ((a/a.gcd b)*(c/c.gcd d)^3) ((b/b.gcd a)*(d/d.gcd c)^3)
  rw [Nat.gcd_comm b a,Nat.gcd_comm d c]
  exact split_height (Nat.div_gcd_pos_of_pos_left _ ap) (Nat.div_gcd_pos_of_pos_right _ bp)
    (Nat.div_gcd_pos_of_pos_left _ cp) (Nat.div_gcd_pos_of_pos_right _ dp)
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ ap))
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ cp))

def diagonalProduct (g : Grid ℤ) (e : Box) : ℕ :=
  (g (lo e.1) (lo e.2)*g (hi e.1) (hi e.2)).natAbs

private theorem product_difference {g : Grid ℤ} (hg : SortedRootGrid g) (e : Box) :
    axisProduct g e + diagonalProduct g e ^ 3 = oppositeProduct g e ^ 3 := by
  let i := lo e.1
  let k := hi e.1
  let j := lo e.2
  let l := hi e.2
  have den : (oppositeProduct g e:ℚ) = (g i l:ℚ)*g k j := by
    have e : (oppositeProduct g e:ℤ)=g i l*g k j :=
      Int.natAbs_of_nonneg (mul_pos (hg.2.1 i l) (hg.2.1 k j)).le
    exact_mod_cast e
  have num : (diagonalProduct g e:ℚ) = (g i j:ℚ)*g k l := by
    have e : (diagonalProduct g e:ℤ)=g i j*g k l :=
      Int.natAbs_of_nonneg (mul_pos (hg.2.1 i j) (hg.2.1 k l)).le
    exact_mod_cast e
  have ratio_eq : ratio g e.1 e.2 = (diagonalProduct g e:ℚ)/(oppositeProduct g e:ℚ) := by
    rw [num,den]
    rfl
  have hn : (oppositeProduct g e:ℚ)≠0 := by exact_mod_cast (oppositeProduct_pos hg e).ne'
  have formula := defect_ratio hg e
  unfold defect at formula
  rw [ratio_eq,div_pow] at formula
  have h := (eq_div_iff (pow_ne_zero 3 hn)).mp formula
  rw [sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 3 hn)] at h
  have z : (axisProduct g e:ℚ)+(diagonalProduct g e:ℚ)^3=(oppositeProduct g e:ℚ)^3 := by
    linear_combination -h
  exact_mod_cast z

/-- Only common factors of the two opposite diagonals of an individual
rectangle can support a final crossed cancellation at that rectangle. -/
theorem individual_content {g : Grid ℤ} (hg : SortedRootGrid g) (e : Box) :
    (axisProduct g e).gcd (oppositeProduct g e ^ 3) =
      ((diagonalProduct g e).gcd (oppositeProduct g e))^3 := by
  rw [←Nat.pow_gcd_pow]
  let a := axisProduct g e
  let b := diagonalProduct g e ^ 3
  let c := oppositeProduct g e ^ 3
  have e : a+b=c := product_difference hg e
  change a.gcd c=b.gcd c
  apply Nat.dvd_antisymm
  · have x := Nat.gcd_dvd_left a c
    have y := Nat.gcd_dvd_right a c
    exact Nat.dvd_gcd (show a.gcd c∣b by rw [show b=c-a by omega]; exact Nat.dvd_sub y x) y
  · have x := Nat.gcd_dvd_left b c
    have y := Nat.gcd_dvd_right b c
    exact Nat.dvd_gcd (show b.gcd c∣a by rw [show a=c-b by omega]; exact Nat.dvd_sub y x) y

theorem crossed_content_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Box) :
    crossCancel g e f ∣ ((diagonalProduct g e).gcd (oppositeProduct g e))^3 *
      ((diagonalProduct g f).gcd (oppositeProduct g f))^3 := by
  rw [←individual_content hg e,←individual_content hg f]
  have dvd (e f : Box) : (axisPart g e f).gcd (rootPart g e f ^ 3) ∣
      (axisProduct g e).gcd (oppositeProduct g e ^ 3) := by
    apply Nat.dvd_gcd
    · exact (Nat.gcd_dvd_left _ _).trans ⟨_,(Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩
    · exact (Nat.gcd_dvd_right _ _).trans (pow_dvd_pow_of_dvd
        ⟨_,(Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩ 3)
  exact mul_dvd_mul (dvd e f) (dvd f e)

theorem retained_root_height {g : Grid ℤ} (hg : SortedRootGrid g) (e f : Box) :
    max (rootPart g f e ^ 3) (rootPart g e f ^ 3) ≤
      height (proportion g e f) *
        (((diagonalProduct g e).gcd (oppositeProduct g e))^3 *
          ((diagonalProduct g f).gcd (oppositeProduct g f))^3) := by
  have axis (e f : Box) : 1≤axisPart g e f :=
    Nat.div_gcd_pos_of_pos_left _ (axisProduct_pos hg e)
  have r (e : Box) : 0<((diagonalProduct g e).gcd (oppositeProduct g e)) :=
    Nat.gcd_pos_of_pos_right _ (oppositeProduct_pos hg e)
  calc
    _ ≤ max (axisPart g e f * rootPart g f e ^ 3) (axisPart g f e * rootPart g e f ^ 3) := by
      exact max_le_max (le_mul_of_one_le_left (by omega) (axis e f))
        (le_mul_of_one_le_left (by omega) (axis f e))
    _ = height (proportion g e f)*crossCancel g e f := (all_pairs hg e f).symm
    _ ≤ _ := Nat.mul_le_mul_left _
      (Nat.le_of_dvd (mul_pos (pow_pos (r e) 3) (pow_pos (r f) 3)) (crossed_content_dvd hg e f))

/-- The non-axis factors eligible for cancellation are coprime to the common
cube-gap modulus, including all of its prime powers. -/
theorem root_credits_coprime {g : Grid ℤ} (hg : g ∈ candidates) (e f : Box) :
    (gapGcd g).natAbs.Coprime
      (((oppositeProduct g e).gcd (oppositeProduct g f))^3*crossCancel g e f) := by
  have box (b : Box) : IsCoprime (gapGcd g) (oppositeProduct g b:ℤ) := by
    let l : Fin 3 := if b.1=0 then 1 else 0
    have ne : b≠(l,b.2) := by
      intro h
      have r : b.1=l := congrArg Prod.fst h
      by_cases z : b.1=0 <;> simp [l,z] at r
    obtain ⟨t⟩ := WholeSquareRectangleDefectShape.shape hg ne
    rw [← t.G_eq]
    have aux {x u : ℤ} (eq : g 2 2 ^ 3-t.G*u=x^3) : IsCoprime t.G x := by
      apply RationalGapDenominator.isCoprime_of_primes
      intro p hp P X
      have C : (p:ℤ) ∣ g 2 2 ^ 3 := by
        rw [show g 2 2 ^ 3=t.G*u+x^3 by linarith only [eq]]
        exact dvd_add (P.mul_right _) (dvd_pow X (by decide : 3≠0))
      exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (t.coprime.isUnit_of_dvd' C P)
    unfold oppositeProduct
    rw [Int.natAbs_of_nonneg (mul_pos (hg.1.2.1 (upperRight b).1 (upperRight b).2)
      (hg.1.2.1 (lowerLeft b).1 (lowerLeft b).2)).le]
    exact (aux t.u_cube).mul_right (aux t.v_cube)
  have cp₁ : (gapGcd g).natAbs.Coprime (oppositeProduct g e) := by
    simpa only [Int.gcd,Int.natAbs_natCast] using Int.isCoprime_iff_gcd_eq_one.mp (box e)
  have cp₂ : (gapGcd g).natAbs.Coprime (oppositeProduct g f) := by
    simpa only [Int.gcd,Int.natAbs_natCast] using Int.isCoprime_iff_gcd_eq_one.mp (box f)
  have e₁ : rootPart g e f ∣ oppositeProduct g e := by
    exact ⟨_,(Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩
  have e₂ : rootPart g f e ∣ oppositeProduct g f := by
    exact ⟨_,(Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩
  unfold crossCancel
  exact ((cp₁.of_dvd_right (Nat.gcd_dvd_left _ _)).pow_right 3).mul_right
    (((cp₁.of_dvd_right e₁).pow_right 3).of_dvd_right (Nat.gcd_dvd_right _ _) |>.mul_right
      (((cp₂.of_dvd_right e₂).pow_right 3).of_dvd_right (Nat.gcd_dvd_right _ _)))

#print axioms defect_ratio
#print axioms proportion_eq
#print axioms shape_proportion
#print axioms height_balance
#print axioms split_height
#print axioms all_pairs
#print axioms individual_content
#print axioms crossed_content_dvd
#print axioms retained_root_height
#print axioms root_credits_coprime

end OMA.SemiMagicCubes.WholeSquareRectangleDefectLedger
