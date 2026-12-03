import WholeSquareTwoRectangleLines
import WholeSquareRectangleGapClasses

/-! The signed monomial on a full block and its isolated complementary
card, with the exact mixed cube class of every physical ratio. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedCubicBlockRatios

open ResearchClaims WholeSquareCanonicalFibres WholeSquarePairedRectangleMenus
open WholeSquareNineCornerCharts (left right)
open WholeSquareRectangleGapClasses (direct indirect gap signed_rectangle_gap)
open scoped BigOperators

abbrev I := Fin 3
abbrev Cell := I × I
abbrev Five := Fin 5

private def rationalGrid (g : Grid ℤ) : Grid ℚ := fun i j => g i j

def ratio (g : Grid ℤ) (p : Cell) : ℚ :=
  direct (rationalGrid g) p.1 p.2 / indirect (rationalGrid g) p.1 p.2

/-- The selected indices are the isolated card followed by the four cards
of the complementary block. -/
def mark (i j : I) : Five → Cell :=
  ![(i,j),(left i,left j),(left i,right j),(right i,left j),(right i,right j)]

theorem marks_injective : ∀ i j, Function.Injective (mark i j) := by decide

private def lowSign (i : I) : ℤ := if i=2 then -1 else 1
private def highSign (i : I) : ℤ := if i=0 then -1 else 1

def signs (i j : I) : Five → ℤ :=
  ![-1,lowSign j*lowSign i,highSign j*lowSign i,lowSign j*highSign i,highSign j*highSign i]

theorem signs_cases : ∀ i j k, signs i j k=1 ∨ signs i j k= -1 := by decide

private def axis (i : I) : Perm :=
  ![Equiv.swap 0 1 * Equiv.swap 1 2,Equiv.swap 1 2,1] i

private theorem axis_entries : ∀ i, axis i 0=left i ∧ axis i 1=right i ∧ axis i 2=i := by decide

private theorem rat_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    0<rationalGrid g i j := by
  dsimp [rationalGrid]
  exact_mod_cast hg.2.1 i j

theorem ratio_interval {g : Grid ℤ} (hg : SortedRootGrid g) (p : Cell) :
    0<ratio g p ∧ ratio g p<1 := by
  let a := rationalGrid g (left p.1) (left p.2)
  let b := rationalGrid g (left p.1) (right p.2)
  let c := rationalGrid g (right p.1) (left p.2)
  let d := rationalGrid g (right p.1) (right p.2)
  have e : d^3+a^3=c^3+b^3 := by
    dsimp [a,b,c,d,rationalGrid]
    exact_mod_cast (AxialSearch.rectangle hg (right p.1) (left p.1) (right p.2) (left p.2)).trans (add_comm _ _)
  have ab : a<b := by
    dsimp [a,b,rationalGrid]
    exact_mod_cast hg.2.2.1 (left p.1) (WholeSquareRectangleGapClasses.left_lt_right p.2)
  have ac : a<c := by
    dsimp [a,c,rationalGrid]
    exact_mod_cast hg.2.2.2.1 (left p.2) (WholeSquareRectangleGapClasses.left_lt_right p.1)
  have h := ordered_rectangle (a:=a) (b:=b) (c:=c) (d:=d)
    (rat_pos hg _ _) (rat_pos hg _ _) (rat_pos hg _ _) (rat_pos hg _ _) ab ac e
  exact ⟨h.1,h.2.1⟩

theorem ratio_hit {g : Grid ℤ} (hg : SortedRootGrid g) {T : Set ℚ} {p : Cell}
    (mem : ratio g p ∈ T) : rectangleIn T g p.1 p.2 := by
  obtain ⟨u0,u1,u2⟩ := axis_entries p.1
  obtain ⟨v0,v1,v2⟩ := axis_entries p.2
  refine ⟨axis p.1,axis p.2,u2,v2,ratio g p,⟨mem,ratio_interval hg p⟩,Or.inl ?_⟩
  simp only [crossRatio,ratio,direct,indirect,rationalGrid,u0,u1,v0,v1]

private theorem column_cocycle {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) :
    ratio g (i,1)=ratio g (i,0)*ratio g (i,2) := by
  have hn (i j : I) := (rat_pos hg i j).ne'
  let u := left i
  let v := right i
  let q := rationalGrid g
  change (q u 0*q v 2)/(q u 2*q v 0)=
    (q u 1*q v 2)/(q u 2*q v 1)*((q u 0*q v 1)/(q u 1*q v 0))
  dsimp only [q]
  field_simp [hn]

private theorem row_cocycle {g : Grid ℤ} (hg : SortedRootGrid g) (j : I) :
    ratio g (1,j)=ratio g (0,j)*ratio g (2,j) := by
  have hn (i j : I) := (rat_pos hg i j).ne'
  let u := left j
  let v := right j
  let q := rationalGrid g
  change (q 0 u*q 2 v)/(q 0 v*q 2 u)=
    (q 1 u*q 2 v)/(q 1 v*q 2 u)*((q 0 u*q 1 v)/(q 0 v*q 1 u))
  dsimp only [q]
  field_simp [hn]

private theorem expand_axis {F : I → ℚ} (hn : ∀ i, F i≠0)
    (eq : F 1=F 0*F 2) (i : I) :
    F i=(F (left i))^(lowSign i)*(F (right i))^(highSign i) := by
  fin_cases i
  · change F 0=F 1^(1:ℤ)*F 2^(-1:ℤ)
    rw [zpow_one,zpow_neg_one,eq,mul_assoc,mul_inv_cancel₀ (hn 2),mul_one]
  · change F 1=F 0^(1:ℤ)*F 2^(1:ℤ)
    simpa only [zpow_one] using eq
  · change F 2=F 0^(-1:ℤ)*F 1^(1:ℤ)
    rw [zpow_one,zpow_neg_one,eq,←mul_assoc,inv_mul_cancel₀ (hn 0),one_mul]

/-- Every orientation gives one relation with five nonzero exponents,
each equal to 1 or -1. -/
theorem signed_monomial {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    (∏ k : Five, (ratio g (mark i j k))^(signs i j k))=1 := by
  let r := ratio g
  have nz (i j : I) : r (i,j)≠0 := (ratio_interval hg (i,j)).1.ne'
  have row := expand_axis (F:=fun x => r (x,j)) (fun k => nz k j) (row_cocycle hg j) i
  have cl (s : I) := expand_axis (F:=fun y => r (s,y)) (fun k => nz s k) (column_cocycle hg s) j
  have eq :
      r (i,j)=(r (left i,left j))^(lowSign j*lowSign i) *
        (r (left i,right j))^(highSign j*lowSign i) *
        ((r (right i,left j))^(lowSign j*highSign i) *
          (r (right i,right j))^(highSign j*highSign i)) := by
    calc r (i,j) = _ := row
      _ = _ := by
        rw [cl (left i),cl (right i)]
        simp only [mul_zpow,←zpow_mul]
  rw [Fin.prod_univ_five]
  change ((r (i,j))^(-1:ℤ))*(r (left i,left j))^(lowSign j*lowSign i)*
    (r (left i,right j))^(highSign j*lowSign i)*
    (r (right i,left j))^(lowSign j*highSign i)*
    (r (right i,right j))^(highSign j*highSign i)=1
  rw [zpow_neg_one]
  calc _ = (r (i,j))⁻¹*((r (left i,left j))^(lowSign j*lowSign i) *
        (r (left i,right j))^(highSign j*lowSign i) *
        ((r (right i,left j))^(lowSign j*highSign i) *
          (r (right i,right j))^(highSign j*highSign i))) := by ac_rfl
    _ = _ := by rw [←eq]; exact inv_mul_cancel₀ (nz i j)

/-- Product of the signed physical gaps, both taken in increasing order. -/
def mixed (g : Grid ℤ) (p : Cell) : ℚ :=
  gap (fun r c => rationalGrid g r c^3) p.2 *
    gap (fun c r => rationalGrid g r c^3) p.1

theorem mixed_defect {g : Grid ℤ} (hg : SortedRootGrid g) (p : Cell) {d z : ℚ}
    (zp : 0<z) (hd : mixed g p=d*z^3) :
    ∃ w : ℚ, 0<w ∧ 1-(ratio g p)^3=d*w^3 := by
  let x := indirect (rationalGrid g) p.1 p.2
  let y := direct (rationalGrid g) p.1 p.2
  have xp : 0<x := mul_pos (rat_pos hg _ _) (rat_pos hg _ _)
  have add (i j : I) : rationalGrid g i j^3+rationalGrid g 0 0^3=
      rationalGrid g i 0^3+rationalGrid g 0 j^3 := by
    dsimp [rationalGrid]
    exact_mod_cast hg.2.2.2.2 i j
  have step : x^3-y^3=d*z^3 := (signed_rectangle_gap add p.1 p.2).trans hd
  refine ⟨z/x,div_pos zp xp,?_⟩
  change 1-(y/x)^3=d*(z/x)^3
  rw [div_pow,div_pow]
  field_simp [xp.ne']
  nlinarith only [step]

theorem noncube_of_defect {r d z : ℚ} (rp : 0<r) (dp : 0<d) (zp : 0<z)
    (eq : 1-r^3=d*z^3) : ¬ ∃ t : ℚ, d=t^3 := by
  rintro ⟨t,ht⟩
  have tn : t≠0 := by intro e; rw [e] at ht; simp at ht; exact dp.ne' ht
  apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) r (t*z) 1
    rp.ne' (mul_ne_zero tn zp.ne') one_ne_zero
  rw [ht] at eq
  linear_combination -eq

#print axioms marks_injective
#print axioms ratio_interval
#print axioms signed_monomial
#print axioms mixed_defect
#print axioms noncube_of_defect
end OMA.SemiMagicCubes.WholeSquareMixedCubicBlockRatios
