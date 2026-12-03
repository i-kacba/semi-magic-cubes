import WholeSquareNineCornerCharts
import WholeSquarePolarCompletion

/-! Fourth-power classes of reduced differences of diagonal products. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleGapClasses

open ResearchClaims PrimitiveRoots WholeSquarePhysicalScale
open WholeSquareNineCornerCharts (left right)
open scoped BigOperators

abbrev I := Fin 3

def gap {R : Type} [Sub R] (x : Grid R) (j : I) := x 0 (right j)-x 0 (left j)

def H (g : Grid ℤ) (j : I) := (gap (fun r c => g r c^3) j).natAbs
def V (g : Grid ℤ) (i : I) := H (fun r c => g c r) i
def delta (g : Grid ℤ) := (∏ j, H g j)*(∏ i, V g i)

def direct {R : Type} [Mul R] (g : Grid R) (i j : I) :=
  g (left i) (left j)*g (right i) (right j)
def indirect {R : Type} [Mul R] (g : Grid R) (i j : I) :=
  g (left i) (right j)*g (right i) (left j)

def M (g : Grid ℤ) (i j : I) := (direct g i j).natAbs.gcd (indirect g i j).natAbs
def D (g : Grid ℤ) (i j : I) :=
  ((indirect g i j).natAbs / M g i j)^3-((direct g i j).natAbs / M g i j)^3

theorem left_lt_right (i : I) : left i < right i := by
  fin_cases i <;> decide

private theorem cb : StrictMono (fun x : ℤ => x^3) := Odd.strictMono_pow (by decide : Odd 3)

private theorem Hpos {g : Grid ℤ} (hg : SortedRootGrid g) (j : I) : 0 < H g j :=
  Int.natAbs_pos.mpr (sub_pos.mpr (cb (hg.2.2.1 0 (left_lt_right j)))).ne'

private theorem Mpos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) : 0 < M g i j :=
  Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (mul_pos (hg.2.1 ..) (hg.2.1 ..)).ne')

/-- All four roots on the rectangle satisfy the gap product identity.
The two gaps are independent of the starting row and column. -/
theorem signed_rectangle_gap {R : Type} [CommRing R] {g : Grid R}
    (add : ∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3) (i j : I) :
    (indirect g i j)^3-(direct g i j)^3 =
    gap (fun r c => g r c^3) j * gap (fun c r => g r c^3) i := by
  have cell (r c : I) : g r c^3 = g r 0^3+g 0 c^3-g 0 0^3 := by
    linear_combination add r c
  simp only [indirect,direct,mul_pow,gap]
  rw [cell (left i) (right j),cell (right i) (left j),cell (left i) (left j),
    cell (right i) (right j)]
  ring

theorem reduced_gap {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    0 < D g i j ∧ H g j*V g i = (M g i j)^3*D g i j := by
  let a := (direct g i j).natAbs
  let b := (indirect g i j).natAbs
  let m := M g i j
  have ap : 0 < direct g i j := mul_pos (hg.2.1 ..) (hg.2.1 ..)
  have bp : 0 < indirect g i j := mul_pos (hg.2.1 ..) (hg.2.1 ..)
  have hp : 0 < gap (fun r c => g r c^3) j :=
    sub_pos.mpr (cb (hg.2.2.1 0 (left_lt_right j)))
  have vp : 0 < gap (fun c r => g r c^3) i :=
    sub_pos.mpr (cb (hg.2.2.2.1 0 (left_lt_right i)))
  have e := signed_rectangle_gap hg.2.2.2.2 i j
  have ab : a≤b := by
    have le := cb.le_iff_le.mp (sub_nonneg.mp (e ▸ (mul_pos hp vp).le))
    have cast : (a:ℤ) ≤ (b:ℤ) := by
      simpa only [a,b,Int.natAbs_of_nonneg ap.le,Int.natAbs_of_nonneg bp.le] using le
    exact Int.ofNat_le.mp cast
  have sub : b^3-a^3=H g j*V g i := by
    have c : ((b^3-a^3:ℕ):ℤ) = ((H g j*V g i:ℕ):ℤ) := by
      rw [Int.natCast_sub (Nat.pow_le_pow_left ab 3),Nat.cast_pow,Nat.cast_pow,Nat.cast_mul]
      dsimp only [a,b,H,V]
      rw [Int.natAbs_of_nonneg bp.le,Int.natAbs_of_nonneg ap.le,
        Int.natAbs_of_nonneg hp.le,Int.natAbs_of_nonneg vp.le]
      exact e
    exact_mod_cast c
  have ha : m∣a := Nat.gcd_dvd_left ..
  have hb : m∣b := Nat.gcd_dvd_right ..
  have f : H g j*V g i = m^3*D g i j := by
    rw [←sub]
    conv_lhs =>
      rw [←Nat.mul_div_cancel' ha,←Nat.mul_div_cancel' hb,mul_pow,mul_pow,←Nat.mul_sub_left_distrib]
    rfl
  have p : 0 < H g j*V g i := mul_pos (Hpos hg j) (Hpos (AxialSearch.transpose_grid hg) i)
  rw [f] at p
  exact ⟨Nat.pos_of_mul_pos_left p,f⟩

/-- The diagonal gcd separates all four line contents from the two
opposite products in the residual array. -/
theorem M_residual {g : Grid ℤ} (hg : SortedRootGrid g) (pr : Primitive g) (i j : I) :
    M g i j =
      (rowScale g (left i)*rowScale g (right i)*colScale g (left j)*colScale g (right j)) *
        (direct (crossGcd g) i j).gcd (indirect (crossGcd g) i j) := by
  unfold M direct indirect
  rw [Int.natAbs_mul,Int.natAbs_mul]
  simp only [cell_factors hg pr]
  rw [show ∀ a b c d e f : ℕ, a*c*e*(b*d*f)= (a*b*c*d)*(e*f) by intros; ring,
    show ∀ a b c d e f : ℕ, a*d*e*(b*c*f)= (a*b*c*d)*(e*f) by intros; ring,
    Nat.gcd_mul_left]

def exponent (p n : ℕ) : ZMod 4 := (n.factorization p : ZMod 4)

private theorem exp_mul (p : ℕ) {a b : ℕ} (a0 : a≠0) (b0 : b≠0) :
    exponent p (a*b)=exponent p a+exponent p b := by
  simp [exponent,Nat.factorization_mul a0 b0,Finsupp.add_apply]

private theorem exp_pow (p n k : ℕ) : exponent p (n^k)=(k:ZMod 4)*exponent p n := by
  simp [exponent,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

def primitiveGap (g : Grid ℤ) (r j : I) : ℕ :=
  (((rowRoot g r (right j):ℤ)^3)-((rowRoot g r (left j):ℤ)^3)).natAbs

/-- Every marked row gives the same three actual gaps after restoring
the cube of its physical content. -/
theorem horizontal_scale {g : Grid ℤ} (hg : SortedRootGrid g) (r j : I) :
    H g j = (rowScale g r)^3*primitiveGap g r j := by
  let L := WholeSquareAdaptiveLineRadical.rowLine hg r
  have s (i : I) : g r i = (rowScale g r:ℤ)*(rowRoot g r i:ℤ) := L.eq i
  have e : gap (fun r c => g r c^3) j =
      (rowScale g r:ℤ)^3*((rowRoot g r (right j):ℤ)^3-(rowRoot g r (left j):ℤ)^3) := by
    change g 0 (right j)^3-g 0 (left j)^3 = _
    have x := AxialSearch.rectangle hg r 0 (right j) (left j)
    rw [s (right j),s (left j)] at x
    linear_combination -x
  exact (congrArg Int.natAbs e).trans (by
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,primitiveGap])

/-- Large primes cannot see horizontal contrasts if one row has
bounded primitive height. The common physical depth may still vary. -/
theorem horizontal_class_constant {g : Grid ℤ} (hg : SortedRootGrid g) (r j : I)
    {X p : ℕ} (cap : rowHeight g r≤X) (large : X^3<p) :
    exponent p (H g j)=3*exponent p (rowScale g r) := by
  let f := (rowRoot g r (right j):ℤ)^3-(rowRoot g r (left j):ℤ)^3
  have mono := WholeSquarePolarThue.row_mono hg r
  have h := WholeSquarePolarThue.row_pos hg r
  have fp : 0<f := sub_pos.mpr (cb (mono (left_lt_right j)))
  have sz : (rowRoot g r (right j):ℤ) ≤ X :=
    (mono.monotone (Fin.le_last _)).trans (Int.ofNat_le.mpr cap)
  have fcap : f≤(X:ℤ)^3 := (sub_le_self _ (pow_nonneg (h _).le 3)).trans
    (pow_le_pow_left₀ (h _).le sz 3)
  have le : primitiveGap g r j≤X^3 := by
    have e : (primitiveGap g r j:ℤ)=f := Int.natAbs_of_nonneg fp.le
    exact_mod_cast e ▸ fcap
  have pos : 0<primitiveGap g r j := Int.natAbs_pos.mpr fp.ne'
  have na : ¬p∣primitiveGap g r j := by
    intro dv
    exact (not_le_of_gt (le.trans_lt large)) (Nat.le_of_dvd pos dv)
  have d0 : rowScale g r≠0 :=
    (Nat.cast_pos.mp (WholeSquareAdaptiveLineRadical.rowLine hg r).pos).ne'
  rw [horizontal_scale hg,exp_mul p (pow_ne_zero _ d0) pos.ne',exp_pow]
  simp [exponent,Nat.factorization_eq_zero_of_not_dvd na]

/-- At each prime the corrected differences form an additive row-plus-column table. -/
theorem corrected_class {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) (i j : I) :
    exponent p (D g i j)-exponent p (M g i j) = exponent p (V g i)+exponent p (H g j) := by
  obtain ⟨dp,e⟩ := reduced_gap hg i j
  have eq := congrArg (exponent p) e
  have v0 : V g i≠0 := (Hpos (AxialSearch.transpose_grid hg) i).ne'
  rw [exp_mul p (Hpos hg j).ne' v0,
    exp_mul p (pow_ne_zero _ (Mpos hg i j).ne') dp.ne',exp_pow] at eq
  have three : (3:ZMod 4) = -1 := by decide
  norm_num only [Nat.cast_ofNat] at eq
  rw [three,neg_one_mul] at eq
  linear_combination -eq

theorem corrected_rectangle {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) (i j k l : I) :
    let a (r c : I) := exponent p (D g r c)-exponent p (M g r c)
    a i j+a k l = a i l+a k j := by
  dsimp only
  simp only [corrected_class hg]
  ring

/-- Once one class is supplied, transfer to another chart needs only the
diagonal axial contrast there, together with the two gcd corrections. -/
theorem class_from_one_chart {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) (i j k l : I) :
    exponent p (D g k l) =
      exponent p (D g i j) + (exponent p (M g k l)-exponent p (M g i j)) +
      (exponent p (V g k)-exponent p (V g i))+(exponent p (H g l)-exponent p (H g j)) := by
  linear_combination corrected_class hg p k l-corrected_class hg p i j

theorem transversal_product {g : Grid ℤ} (hg : SortedRootGrid g) (σ : Equiv.Perm I) :
    (∏ i, D g i (σ i))*(∏ i, M g i (σ i))^3 = delta g := by
  unfold delta
  rw [← Finset.prod_pow,←Finset.prod_mul_distrib]
  calc
    _ = ∏ i, H g (σ i)*V g i := by
      apply Finset.prod_congr rfl
      intro i _
      rw [(reduced_gap hg i (σ i)).2,mul_comm]
    _ = _ := by rw [Finset.prod_mul_distrib,Equiv.prod_comp]

private theorem exp_prod {g : I → ℕ} (p : ℕ) (pos : ∀ i, g i≠0) :
    exponent p (∏ i, g i) = ∑ i, exponent p (g i) := by
  rw [Fin.prod_univ_three,Fin.sum_univ_three,exp_mul p (mul_ne_zero (pos 0) (pos 1)) (pos 2),
    exp_mul p (pos 0) (pos 1)]

theorem delta_exponent {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) :
    exponent p (delta g) = (∑ j, exponent p (H g j))+(∑ i, exponent p (V g i)) := by
  have h (j : I) : H g j≠0 := (Hpos hg j).ne'
  have v (i : I) : V g i≠0 := (Hpos (AxialSearch.transpose_grid hg) i).ne'
  unfold delta
  rw [exp_mul p (Finset.prod_ne_zero_iff.mpr (fun j _ => h j))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => v i)),exp_prod p h,exp_prod p v]

/-- The product class supplies the common mean. The row and column
contrasts supply the remaining four degrees of freedom. -/
theorem class_from_delta_and_contrasts {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) (i j : I) :
    exponent p (D g i j) =
      exponent p (M g i j) + 3*(exponent p (delta g) +
        (∑ k, (exponent p (V g i)-exponent p (V g k))) +
        (∑ l, (exponent p (H g j)-exponent p (H g l)))) := by
  rw [delta_exponent hg p,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_three]
  have e := corrected_class hg p i j
  have q : ∀ x : ZMod 4, 3*(x+x+x)=x := by decide
  calc
    _ = exponent p (M g i j)+(exponent p (V g i)+exponent p (H g j)) := by
      linear_combination e
    _ = _ := by
      have rearrange (a b c d e f x y : ZMod 4) :
        (a+b+c+(d+e+f))+((x+x+x)-(d+e+f))+((y+y+y)-(a+b+c)) =
          (x+x+x)+(y+y+y) := by ring
      rw [rearrange,mul_add,q,q]

#print axioms signed_rectangle_gap
#print axioms reduced_gap
#print axioms M_residual
#print axioms horizontal_scale
#print axioms horizontal_class_constant
#print axioms corrected_class
#print axioms corrected_rectangle
#print axioms class_from_one_chart
#print axioms transversal_product
#print axioms delta_exponent
#print axioms class_from_delta_and_contrasts

end OMA.SemiMagicCubes.WholeSquareRectangleGapClasses
