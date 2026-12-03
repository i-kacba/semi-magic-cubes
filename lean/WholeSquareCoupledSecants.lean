import WholeSquareArchimedeanCap
import WholeSquareMixedHeight
import WholeSquareRootStepProduct

/-! The two tables of adjacent secants share their mixed determinant. -/
namespace OMA.SemiMagicCubes.WholeSquareCoupledSecants

open ResearchClaims PrimitiveRoots WholeSquareArchimedeanCap
open WholeSquareMixedDistortion WholeSquareSecantArea WholeSquareRootStepProduct

def hor (g : Grid ℤ) := g 0 2-g 0 0
def ver (g : Grid ℤ) := g 2 0-g 0 0
def rowArea (g : Grid ℤ) (i k : Fin 3) := area (g i) (g k)
def colArea (g : Grid ℤ) (i k : Fin 3) := rowArea (fun r s => g s r) i k

theorem row_area_sum (g : Grid ℤ) :
    rowArea g 0 2 = rowArea g 0 1+rowArea g 1 2-mixedDet g := by
  have a : mixed g 0 0=g 0 1+g 1 0-g 0 0-g 1 1 := rfl
  have b : mixed g 0 1=g 0 2+g 1 1-g 0 1-g 1 2 := rfl
  have c : mixed g 1 0=g 1 1+g 2 0-g 1 0-g 2 1 := rfl
  have d : mixed g 1 1=g 1 2+g 2 1-g 1 1-g 2 2 := rfl
  rw [mixedDet,a,b,c,d]
  unfold rowArea area
  ring

private theorem mixed_positive {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 2) :
    0 < mixed g i j := by
  have ab := hg.2.2.1 i.castSucc j.castSucc_lt_succ
  have ac := hg.2.2.2.1 j.castSucc i.castSucc_lt_succ
  exact mixed_difference_pos (g i.castSucc j.castSucc) (g i.castSucc j.succ)
    (g i.succ j.castSucc) (g i.succ j.succ) (hg.2.1 _ _) ab ac
    (by linarith only [AxialSearch.rectangle hg i.castSucc i.succ j.castSucc j.succ])

private theorem rows_positive {g : Grid ℤ} (hg : SortedRootGrid g) {i k : Fin 3} (ik : i<k) :
    0 < rowArea g i k := by
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  exact (secant_area (hg.2.2.1 i) (hg.2.2.1 k) (hg.2.1 i 0) (hg.2.1 k 0)
    (sub_pos.mpr (cube (hg.2.2.2.1 0 ik)))
    (fun j => by linarith only [AxialSearch.rectangle hg i k 0 j])).1

theorem mixed_det_positive {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < mixedDet g :=
  WholeSquareMixedMinor.minor_pos_int hg

theorem mixed_divisibility {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {d e : ℤ} (row : RowSteps g d) (col : ColSteps g e) : (d*e)^2 ∣ mixedDet g := by
  have dvd (i j : Fin 2) : d*e ∣ mixed g i j :=
    grid_product hg prim row col i.castSucc i.succ j.castSucc j.succ
  unfold mixedDet
  rw [sq]
  exact dvd_sub (mul_dvd_mul (dvd 0 0) (dvd 1 1)) (mul_dvd_mul (dvd 0 1) (dvd 1 0))

/-- Cramer's rule on the horizontal step table, with positivity of the other
secant and of the terminal steps. No cubing is used in the two identities. -/
theorem row_transfer {g : Grid ℤ} (hg : SortedRootGrid g) :
    mixedDet g < rowArea g 0 1 ∧ mixedDet g*hor g < outside g*rowArea g 0 1 := by
  let x := mixed g 0 0
  let y := mixed g 0 1
  let z := mixed g 1 0
  let w := mixed g 1 1
  let K := mixedDet g
  let A := rowArea g 0 1
  let B := rowArea g 1 2
  have xp : 0 < x := mixed_positive hg 0 0
  have yp : 0 < y := mixed_positive hg 0 1
  have zp : 0 < z := mixed_positive hg 1 0
  have kp : 0 < K := mixed_det_positive hg
  have bp : 0 < B := rows_positive hg (by decide)
  let p := g 0 1-g 0 0
  let q := g 0 2-g 0 1
  let u := g 1 1-g 1 0
  let v := g 1 2-g 1 1
  let r := g 2 1-g 2 0
  let s := g 2 2-g 2 1
  have ex : x=p-u := by change g 0 1+g 1 0-g 0 0-g 1 1=p-u; dsimp [p,u]; ring
  have ey : y=q-v := by change g 0 2+g 1 1-g 0 1-g 1 2=q-v; dsimp [q,v]; ring
  have ez : z=u-r := by change g 1 1+g 2 0-g 1 0-g 2 1=u-r; dsimp [u,r]; ring
  have ew : w=v-s := by change g 1 2+g 2 1-g 1 1-g 2 2=v-s; dsimp [v,s]; ring
  have ek : K=x*w-y*z := rfl
  have ea : A=p*v-q*u := rfl
  have eb : B=u*s-v*r := rfl
  have span : hor g=p+q := by dsimp [hor,p,q]; ring
  have eq : K*r = z*(A-K)-x*B := by
    rw [ek,ea,eb,ex,ey,ez,ew]
    ring
  have widen : K*hor g = (z+w)*A+(x+y)*(K-B) := by
    rw [span,ek,ea,eb,ex,ey,ez,ew]
    ring
  have rp : 0 < r := sub_pos.mpr (hg.2.2.1 2 (by decide))
  have low : 0 < z*(A-K) := by
    nlinarith only [eq,mul_pos kp rp,mul_pos xp bp]
  have ka : K < A := sub_pos.mp (pos_of_mul_pos_right low zp.le)
  have both : (x+y)*(K-B) < (x+y)*A :=
    mul_lt_mul_of_pos_left (by linarith only [ka,bp]) (add_pos xp yp)
  have total : x+y+z+w=outside g := mixed_sum g
  refine ⟨ka,?_⟩
  change K*hor g < outside g*A
  rw [← total]
  nlinarith only [widen,both]

theorem col_transfer {g : Grid ℤ} (hg : SortedRootGrid g) :
    mixedDet g < colArea g 0 1 ∧ mixedDet g*ver g < outside g*colArea g 0 1 := by
  simpa only [mixedDet_transpose,outside_transpose,hor,ver,colArea] using
    row_transfer (AxialSearch.transpose_grid hg)

theorem area_step_scale {g : Grid ℤ} {d : ℤ} {u v : Fin 3 → ℤ}
    (steps : Steps g d u v) (i k : Fin 3) :
    rowArea g i k = d^2*cross u v i k := by
  have h (r : Fin 3) : g r 1-g r 0=d*u r ∧ g r 2-g r 1=d*v r := by
    obtain ⟨hu,hv⟩ := steps r
    exact ⟨by linarith only [hu],by linarith only [hv]⟩
  rw [rowArea,area,(h i).1,(h i).2,(h k).1,(h k).2]
  unfold cross
  ring

private theorem all_steps {g : Grid ℤ} {d : ℤ} {u v : Fin 3 → ℤ}
    (steps : Steps g d u v) : RowSteps g d := by
  intro i j k
  have h (l : Fin 3) : d ∣ g i l-g i 0 := by
    fin_cases l
    · change d ∣ g i 0-g i 0
      simp
    · change d ∣ g i 1-g i 0
      exact ⟨u i,by linarith only [(steps i).1]⟩
    · change d ∣ g i 2-g i 0
      exact ⟨u i+v i,by linarith only [(steps i).1,(steps i).2]⟩
  rw [show g i k-g i j=(g i k-g i 0)-(g i j-g i 0) by ring]
  exact dvd_sub (h k) (h j)

/-- An opposite-axis normalized secant bounds the square of each common step
scale. The shared mixed determinant gives the product divisibility. -/
theorem opposite_scale {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {d e : ℤ} (hd : 0<d) (he : 0<e) {u v x y : Fin 3 → ℤ}
    (row : Steps g d u v) (col : Steps (fun r s => g s r) e x y) :
    (d*e)^2 ≤ mixedDet g ∧ e^2 < cross u v 0 1 ∧ d^2 < cross x y 0 1 := by
  have dvd : (d*e)^2 ∣ mixedDet g := mixed_divisibility hg prim (all_steps row) (all_steps col)
  have le := Int.le_of_dvd (mixed_det_positive hg) dvd
  have a := le.trans_lt (row_transfer hg).1
  rw [area_step_scale row] at a
  have b := le.trans_lt (col_transfer hg).1
  rw [colArea,area_step_scale col] at b
  refine ⟨le,(mul_lt_mul_iff_right₀ (pow_pos hd 2)).mp ?_,
    (mul_lt_mul_iff_right₀ (pow_pos he 2)).mp ?_⟩
  · nlinarith only [a]
  · nlinarith only [b]

theorem rectangle_mixed_upper {a b c Z : ℤ} (ap : 0<a) (ab : a<b) (ac : a<c)
    (bz : b<Z) (cube : a^3+Z^3=b^3+c^3) :
    Z*(b+c-a-Z)<2*((b-a)*(c-a)) := by
  let S := b+c-a-Z
  have su : S=b+c-a-Z := rfl
  have zp : 0<Z := (ap.trans ab).trans bz
  have sp := mixed_difference_pos a b c Z ap ab ac cube
  rw [← su] at sp
  have eq : S*(3*Z^2+3*Z*S+S^2)=3*((b-a)*(c-a))*(b+c) := by
    rw [su]
    linear_combination -cube
  have h : b+c<2*(Z+S) := by linarith only [su,ab,bz,sp]
  have prod := mul_lt_mul_of_pos_left h
    (mul_pos (by decide : (0:ℤ)<3) (mul_pos (sub_pos.mpr ab) (sub_pos.mpr ac)))
  change Z*S < 2*((b-a)*(c-a))
  apply (mul_lt_mul_iff_right₀ (show 0<3*(Z+S) by positivity)).mp
  nlinarith only [eq,prod,pow_pos sp 3]

theorem outer_mixed_upper {g : Grid ℤ} (hg : SortedRootGrid g) :
    g 2 2*outside g < 2*(hor g*ver g) :=
  rectangle_mixed_upper (hg.2.1 0 0) (hg.2.2.1 0 (by decide))
    (hg.2.2.2.1 0 (by decide)) (hg.2.2.2.1 2 (by decide))
    (by linarith only [AxialSearch.rectangle hg 0 2 0 2])

/-- The shared four mixed differences and the outer cubic identity give one
joint bound on relative width. This applies also to coalescing secants. -/
theorem relative_width {g : Grid ℤ} (hg : SortedRootGrid g) :
    g 2 2*(mixedDet g)^2 < 2*outside g*(rowArea g 0 1*colArea g 0 1) := by
  let Z := g 2 2
  let S := outside g
  let K := mixedDet g
  let A := rowArea g 0 1
  let B := colArea g 0 1
  have kp : 0 < K := mixed_det_positive hg
  have ap : 0 < A := kp.trans (row_transfer hg).1
  have bp : 0 < B := kp.trans (col_transfer hg).1
  have hp : 0 < hor g := sub_pos.mpr (hg.2.2.1 0 (by decide))
  have vp : 0 < ver g := sub_pos.mpr (hg.2.2.2.1 0 (by decide))
  have sp : 0 < S := pos_of_mul_pos_left
    ((mul_pos kp hp).trans (row_transfer hg).2) ap.le
  have pair : K^2*(hor g*ver g)<S^2*(A*B) := by
    calc
      _ = (K*hor g)*(K*ver g) := by ring
      _ < (S*A)*(K*ver g) := mul_lt_mul_of_pos_right (row_transfer hg).2 (mul_pos kp vp)
      _ ≤ (S*A)*(S*B) := mul_le_mul_of_nonneg_left (col_transfer hg).2.le (mul_nonneg sp.le ap.le)
      _ = _ := by ring
  apply (mul_lt_mul_iff_right₀ sp).mp
  have h := mul_lt_mul_of_pos_left (outer_mixed_upper hg) (pow_pos kp 2)
  change K^2*(Z*S)<K^2*(2*(hor g*ver g)) at h
  change S*(Z*K^2) < S*(2*S*(A*B))
  nlinarith only [h,pair]

#print axioms row_area_sum
#print axioms row_transfer
#print axioms col_transfer
#print axioms mixed_divisibility
#print axioms area_step_scale
#print axioms opposite_scale
#print axioms rectangle_mixed_upper
#print axioms outer_mixed_upper
#print axioms relative_width

end OMA.SemiMagicCubes.WholeSquareCoupledSecants
