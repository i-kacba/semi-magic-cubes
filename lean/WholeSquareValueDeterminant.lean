import AdditiveGrid
import Mathlib.NumberTheory.FLT.Three

/-! The determinant of the original semi-magic matrix of cube values. -/
namespace OMA.SemiMagicCubes.WholeSquareValueDeterminant

open scoped Matrix BigOperators
abbrev I := Fin 3
abbrev Table (R : Type*) := I → I → R

def nodes {R : Type*} [AddMonoid R] (p q : R) : I → R := ![0,p,p+q]
def values {R : Type*} [AddMonoid R] (b p q r s : R) : Table R :=
  fun i j => b + nodes p q i + nodes r s j
def square {R : Type*} (g : Table R) : Table R :=
  fun i j => g (cell (i,j)).1 (cell (i,j)).2

theorem square_table {R : Type*} (g : Table R) :
    square g = ![![g 1 2, g 0 1, g 2 0], ![g 0 0, g 2 2, g 1 1], ![g 2 1, g 1 0, g 0 2]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

def Q {R : Type*} [CommRing R] (p q : R) := p^2+p*q+q^2
def lineSum {R : Type*} [CommRing R] (b p q r s : R) := 3*b+2*p+q+2*r+s

theorem line_sums {R : Type*} [CommRing R] (b p q r s : R) :
    (∀ i, ∑ j, square (values b p q r s) i j = lineSum b p q r s) ∧
    (∀ j, ∑ i, square (values b p q r s) i j = lineSum b p q r s) := by
  constructor <;> intro i <;> fin_cases i <;>
    simp [Fin.sum_univ_three, square_table, values, nodes, lineSum] <;> ring

theorem determinant {R : Type*} [CommRing R] (b p q r s : R) :
    (Matrix.of (square (values b p q r s))).det =
      lineSum b p q r s * (Q r s-Q p q) := by
  simp [square_table, values, nodes, Matrix.det_fin_three, lineSum, Q]
  ring

/-- In the original orientation the determinant quotient is a signed integer,
even before sorting either axis of the additive reading. -/
theorem determinant_original {m : Table ℕ} {S : ℕ}
    (rows : ∀ i, ∑ j, m i j = S) (cols : ∀ j, ∑ i, m i j = S) :
    let g : Table ℤ := fun i j => toGrid m i j
    (Matrix.of fun i j => (m i j : ℤ)).det =
      (S : ℤ) * (Q (g 0 1-g 0 0) (g 0 2-g 0 1) - Q (g 1 0-g 0 0) (g 2 0-g 1 0)) := by
  dsimp only
  let g : Table ℤ := fun i j => toGrid m i j
  let p := g 1 0-g 0 0
  let q := g 2 0-g 1 0
  let r := g 0 1-g 0 0
  let s := g 0 2-g 0 1
  have add := toGrid_additive rows cols
  have h (i j : I) : g i j + g 0 0 = g i 0 + g 0 j := by
    dsimp [g]
    exact_mod_cast (add i j)
  have v : values (g 0 0) p q r s = g := by
    funext i j
    have eq := h i j
    fin_cases i <;> fin_cases j <;> simp [values,nodes,p,q,r,s] at eq ⊢ <;> omega
  have mEq : square g = fun i j => (m i j : ℤ) := by
    funext i j
    simp [g, square, toGrid]
  have sumEq : lineSum (g 0 0) p q r s = (S : ℤ) := by
    have row : (m 0 0 : ℤ) + m 0 1 + m 0 2 = S := by
      exact_mod_cast (by simpa [Fin.sum_univ_three] using rows 0 :
        m 0 0 + m 0 1 + m 0 2 = S)
    have h12 := h 1 2
    have m00 : g 1 2 = (m 0 0 : ℤ) := rfl
    have m01 : g 0 1 = (m 0 1 : ℤ) := rfl
    have m02 : g 2 0 = (m 0 2 : ℤ) := rfl
    unfold lineSum p q r s
    omega
  have d := determinant (g 0 0) p q r s
  rw [v, mEq, sumEq] at d
  exact d

theorem shift_equation {R : Type*} [CommRing R] (p q u v : R) :
    Q (p+u) (q+v)-Q p q = (2*u+v)*p+(u+2*v)*q+Q u v := by
  unfold Q
  ring

theorem norm_coordinates {R : Type*} [CommRing R] (p q : R) :
    4*Q p q = (2*p+q)^2+3*q^2 := by
  unfold Q
  ring

theorem norm_one_param (t : ℚ) :
    ((1-3*t^2)/(1+3*t^2))^2+3*(2*t/(1+3*t^2))^2 = 1 := by
  have h : 0 < 1+3*t^2 := by positivity
  field_simp [h.ne']
  ring

theorem span_envelope {p q : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    3*(p+q)^2 ≤ 4*Q p q ∧ Q p q ≤ (p+q)^2 := by
  unfold Q
  exact ⟨by nlinarith only [sq_nonneg (p-q)], by nlinarith only [mul_nonneg hp hq]⟩

theorem nonzero_integral_floor {S p q r s : ℤ} (hS : 0 < S) (hn : Q r s ≠ Q p q) :
    S ≤ |S*(Q r s-Q p q)| := by
  have h : 1 ≤ |Q r s-Q p q| := by
    have x : |Q r s-Q p q| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hn)
    have y := abs_nonneg (Q r s-Q p q)
    omega
  rw [abs_mul, abs_of_pos hS]
  simpa using mul_le_mul_of_nonneg_left h hS.le

def balanced {R : Type*} [Ring R] (a b c d : R) : Table R :=
  ![![a,b,-a-b],![c,d,-c-d],![-a-c,-b-d,a+b+c+d]]
def centered (m : Table ℚ) (S : ℚ) : Table ℚ := fun i j => m i j - S/3

theorem centered_block {m : Table ℚ} {S : ℚ} (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) :
    let g := centered m S
    g = balanced (g 0 0) (g 0 1) (g 1 0) (g 1 1) := by
  have r0 := rows 0
  have r1 := rows 1
  have r2 := rows 2
  have c0 := cols 0
  have c1 := cols 1
  simp only [Fin.sum_univ_three] at r0 r1 r2 c0 c1
  funext i j
  fin_cases i <;> fin_cases j <;> simp [centered, balanced] <;> linarith

theorem det_centered {m : Table ℚ} {S : ℚ} (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) :
    let g := centered m S
    (Matrix.of m).det = 3*S*(g 0 0*g 1 1-g 0 1*g 1 0) := by
  let g := centered m S
  have e := centered_block rows cols
  change g = _ at e
  have main (a b c d : ℚ) :
      (Matrix.of fun i j => S/3 + balanced a b c d i j).det = 3*S*(a*d-b*c) := by
    simp [Matrix.det_fin_three,balanced]
    ring
  have recon (i j : I) : m i j = S/3 + balanced (g 0 0) (g 0 1) (g 1 0) (g 1 1) i j := by
    have h := congrFun (congrFun e i) j
    change m i j-S/3 = _ at h
    linarith
  have eq : m = (fun i j => S/3 + balanced (g 0 0) (g 0 1) (g 1 0) (g 1 1) i j) :=
    funext fun i => funext (recon i)
  change (Matrix.of m).det = 3*S*(g 0 0*g 1 1-g 0 1*g 1 0)
  conv_lhs => rw [eq]
  exact main (g 0 0) (g 0 1) (g 1 0) (g 1 1)

def phase (a : ℚ) : I → ℚ := ![1,a,-1-a]

/-- A nonzero centered pivot gives the exact rank-one chart. In a distinct
array a nonzero pivot can be moved to the first cell by relabeling lines. -/
theorem rank_one_chart {m : Table ℚ} {S : ℚ}
    (rows : ∀ i, ∑ j, m i j = S) (cols : ∀ j, ∑ i, m i j = S)
    (hS : S ≠ 0) (hp : centered m S 0 0 ≠ 0) :
    (Matrix.of m).det = 0 ↔
      ∃ (T a b : ℚ), T ≠ 0 ∧ ∀ i j, m i j = S/3 + T*phase a i*phase b j := by
  let g := centered m S
  have eq := centered_block rows cols
  change g = balanced (g 0 0) (g 0 1) (g 1 0) (g 1 1) at eq
  have hg0 : g 0 0 ≠ 0 := hp
  have hd : (Matrix.of m).det = 3*S*(g 0 0*g 1 1-g 0 1*g 1 0) := det_centered rows cols
  constructor
  · intro hn
    have hz : g 0 0*g 1 1 = g 0 1*g 1 0 := by
      have h := (mul_eq_zero.mp (hd.symm.trans hn)).resolve_left (mul_ne_zero (by norm_num) hS)
      exact sub_eq_zero.mp h
    have bEq : g 1 1 = g 0 1*g 1 0/g 0 0 := (eq_div_iff hg0).mpr (by simpa [mul_comm] using hz)
    refine ⟨g 0 0, g 1 0/g 0 0, g 0 1/g 0 0, hp, fun i j => ?_⟩
    have h := congrFun (congrFun eq i) j
    have v : g i j = m i j - S/3 := rfl
    rw [v] at h
    rw [show m i j = S/3 + balanced (g 0 0) (g 0 1) (g 1 0) (g 1 1) i j by linarith]
    conv_lhs => rw [bEq]
    fin_cases i <;> fin_cases j <;> simp [balanced,phase]
    all_goals field_simp [hg0]
    all_goals ring
  · rintro ⟨T,a,b,_,h⟩
    have hg (i j : I) : g i j = T*phase a i*phase b j :=
      sub_eq_iff_eq_add.mpr (by rw [h]; ring)
    rw [hd, hg, hg, hg, hg]
    ring

theorem rational_cube_normalization {x : Table ℚ} {S T a b : ℚ}
    (x0 : x 0 0 ≠ 0) (h : ∀ i j, x i j ^ 3 = S/3 + T*phase a i*phase b j) :
    ∀ i j, (x i j / x 0 0)^3 = 1 + T/(x 0 0)^3 * (phase a i*phase b j-1) := by
  intro i j
  have e : x 0 0 ^ 3 = S/3+T := by simpa [phase] using h 0 0
  have hn : x 0 0 ^ 3 ≠ 0 := pow_ne_zero _ x0
  rw [div_pow, h i j, div_eq_iff hn]
  calc
    _ = x 0 0 ^ 3 + T*(phase a i*phase b j-1) := by rw [e]; ring
    _ = _ := by field_simp [hn, x0]

/-- The two Fermat factors give zero line sums in the homogeneous product. -/
theorem fermat_product {R : Type*} [CommRing R] {a b : I → R}
    (ha : ∑ i, a i^3 = 0) (hb : ∑ j, b j^3 = 0) :
    (∀ i, ∑ j, (a i*b j)^3 = 0) ∧ (∀ j, ∑ i, (a i*b j)^3 = 0) := by
  simp only [Fin.sum_univ_three] at ha hb ⊢
  constructor
  · intro i
    linear_combination (a i)^3*hb
  · intro j
    linear_combination (b j)^3*ha

theorem no_nonzero_rational_zero_sum {a b c : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a^3+b^3+c^3 = 0) : False := by
  apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) a b (-c) ha hb (neg_ne_zero.mpr hc)
  linear_combination h

theorem zero_sum_excludes_distinct_rational {x : Table ℚ} (ne : x.Injective2)
    (rows : ∀ i, ∑ j, x i j^3 = 0) : False := by
  have z (i : I) : ∃ j, x i j = 0 := by
    by_contra! e
    have h := rows i
    rw [Fin.sum_univ_three] at h
    exact no_nonzero_rational_zero_sum (e 0) (e 1) (e 2) h
  obtain ⟨j,hj⟩ := z 0
  obtain ⟨k,hk⟩ := z 1
  exact (by decide : (0 : I) ≠ 1) (ne (hj.trans hk.symm)).1

def progressionFree : Table ℤ := ![![31,37,22],![33,51,6],![26,2,62]]

theorem progression_free_control :
    (Matrix.of progressionFree).det = 0 ∧
      (∀ i, ∑ j, progressionFree i j = 90) ∧ (∀ j, ∑ i, progressionFree i j = 90) ∧
      (∀ i j, 0 < progressionFree i j) ∧
      (∀ i j k l, (i,j) ≠ (k,l) → progressionFree i j ≠ progressionFree k l) ∧
      (∀ i j k l u v, (i,j) ≠ (u,v) →
        progressionFree i j+progressionFree u v ≠ 2*progressionFree k l) := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.sum_univ_three]
  decide +kernel

def boyer : Table ℤ :=
  ![![235788435,72^3,178^3],![115^3,162^3,618^3],![165^3,619^3,51^3]]

theorem boyer_nonzero_quotient :
    (Matrix.of boyer).det = 241801435 * (-54578325441500360) := by
  simp only [Matrix.det_fin_three, Matrix.of_apply]
  decide +kernel

def nearValues (n : ℤ) : Table ℤ := values n (n+1) (16*n+10) (8*n+4) (11*n+8)
def zeroValues (n : ℤ) : Table ℤ := values n n (16*n) (8*n) (11*n)

theorem near_unit (n : ℤ) :
    Q (8*n+4) (11*n+8)-Q (n+1) (16*n+10) = 1 ∧
      (Matrix.of (square (nearValues n))).det = 48*n+28 := by
  have h : Q (8*n+4) (11*n+8)-Q (n+1) (16*n+10) = 1 := by unfold Q; ring
  refine ⟨h,?_⟩
  rw [nearValues,determinant,h]
  unfold lineSum
  ring

theorem zero_branch (n : ℤ) :
    Q (8*n) (11*n) = Q n (16*n) ∧
      (Matrix.of (square (zeroValues n))).det = 0 := by
  have h : Q (8*n) (11*n) = Q n (16*n) := by unfold Q; ring
  exact ⟨h,by rw [zeroValues,determinant,h,sub_self,mul_zero]⟩

private theorem lower_abs {n x : ℤ} (h : n ≤ x ∨ n ≤ -x) : n ≤ |x| :=
  h.elim (fun h => h.trans (le_abs_self x)) (fun h => h.trans (neg_le_abs x))

theorem separated_values (n : ℤ) (hn : 0 < n) :
    (∀ i j, n ≤ nearValues n i j ∧ nearValues n i j ≤ 37*n+23 ∧
      n ≤ zeroValues n i j ∧ zeroValues n i j ≤ 37*n) ∧
    (∀ i j k l, (i,j) ≠ (k,l) →
      n ≤ |nearValues n i j-nearValues n k l| ∧ n ≤ |zeroValues n i j-zeroValues n k l|) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [nearValues,zeroValues,values,nodes] <;> omega
  · intro i j k l ne
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [nearValues,zeroValues,values,nodes] at * <;>
      constructor <;> first | (apply lower_abs; omega) | (rw [abs_of_pos hn]; omega)

theorem near_axis_gcds (n : ℤ) {d e : ℤ}
    (hp : d ∣ n+1) (hq : d ∣ 16*n+10) (hr : e ∣ 8*n+4) (hs : e ∣ 11*n+8) :
    d ∣ 6 ∧ e ∣ 20 := by
  constructor
  · have h := dvd_sub (dvd_mul_of_dvd_right hp (16:ℤ)) hq
    rwa [show 16*(n+1)-(16*n+10) = (6:ℤ) by ring] at h
  · have h := dvd_sub (dvd_mul_of_dvd_right hs (8:ℤ)) (dvd_mul_of_dvd_right hr (11:ℤ))
    rwa [show 8*(11*n+8)-11*(8*n+4) = (20:ℤ) by ring] at h

#print axioms determinant
#print axioms line_sums
#print axioms determinant_original
#print axioms shift_equation
#print axioms norm_coordinates
#print axioms norm_one_param
#print axioms span_envelope
#print axioms nonzero_integral_floor
#print axioms centered_block
#print axioms det_centered
#print axioms rank_one_chart
#print axioms rational_cube_normalization
#print axioms fermat_product
#print axioms no_nonzero_rational_zero_sum
#print axioms zero_sum_excludes_distinct_rational
#print axioms progression_free_control
#print axioms boyer_nonzero_quotient
#print axioms near_unit
#print axioms zero_branch
#print axioms separated_values
#print axioms near_axis_gcds

end OMA.SemiMagicCubes.WholeSquareValueDeterminant
