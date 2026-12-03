import WholeSquareArrangementRationalCurves
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Three-branch Kummer covers and additive constraints on their phase translation. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementRankOne

open Function
open scoped BigOperators

theorem three_branch_residues : ∀ a : Fin 3 → ZMod 3,
    (∑ i, a i) = 0 → (∀ i, a i ≠ 0) → ∀ i j, a i = a j := by
  decide +kernel

theorem phase_cube {K : Type*} [CommMonoid K] (a : ℕ) {y v : K}
    (eq : y^3 = v) (q : K) : (q*y^a)^3 = q^3*v^a := by
  rw [mul_pow, ← pow_mul, mul_comm a 3, pow_mul, eq]

theorem imaginary_sixth_power {K : Type*} [Field K] (s q : K) (hs : s^2 = -3) :
    (q*s)^6 = -27*q^6 := by
  rw [mul_pow, show (6:ℕ) = 2*3 by decide, pow_mul s, hs]
  ring

theorem ternary_twist_squareclass {b d q : ℚ}
    (twist : b = -3*d^2*q^6 ∨ b = -3*d^2*(-27*q^6)) :
    (∃ h : ℚ, b = -3*h^2) ∨ ∃ h : ℚ, b = h^2 := by
  rcases twist with e | e
  · exact Or.inl ⟨d*q^3, by rw [e]; ring⟩
  · exact Or.inr ⟨9*d*q^3, by rw [e]; ring⟩

theorem fixed_ratios_along_paths {I K : Type*} {R : I → I → Prop} (w : I → K)
    (link : ∀ i j, R i j → w i = w j) {p q : I}
    (path : Relation.ReflTransGen R p q) : w p = w q := by
  induction path with
  | refl => rfl
  | tail _ h ih => exact ih.trans (link _ _ h)

/-- In the original zero-sum reading, the written Fermat translation input
fixes ratios along every row and column. Their union connects all cells. -/
theorem fixed_on_fermat_row_and_column {K : Type*} (w : Fin 3 → Fin 3 → K)
    (row : ∀ i j l, w i j = w i l) (col : ∀ i k j, w i j = w k j) :
    ∀ i j, w i j = w 0 0 := fun i j => (row i j 0).trans (col i 0 0)

abbrev Table (R : Type*) := Fin 3 → Fin 3 → R

def Rectangular (g : Table ℝ) : Prop :=
  ∀ i k j l, g i j + g k l = g i l + g k j

def rectangleColors (m : Table (Fin 3)) (i k j l : Fin 3) : Finset (Fin 3) :=
  {m i j, m k l, m i l, m k j}

private theorem no_proper_split {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (raw : a+b=c+d)
    (x y z w : Bool)
    (split : (if x then a else 0)+(if y then b else 0) =
      (if z then c else 0)+(if w then d else 0)) :
    x=y ∧ y=z ∧ z=w := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp at split ⊢
  all_goals linarith (config := { splitNe := true })

/-- With two different multipliers in a rectangle, the two additive
relations would split into proper zero subsums. -/
theorem no_bichromatic_rectangle {g : Table ℝ} {m : Table (Fin 3)} {β : Fin 3 → ℝ}
    (pos : ∀ i j, 0 < g i j) (distinct : g.Injective2)
    (raw : Rectangular g) (weighted : Rectangular fun i j => β (m i j) * g i j)
    (scaleDistinct : Injective β) {i k j l : Fin 3} (hi : i < k) (hj : j < l) :
    (rectangleColors m i k j l).card ≠ 2 := by
  intro card
  obtain ⟨s,t,st,colors⟩ := Finset.card_eq_two.mp card
  have pair (p : Fin 3) (mem : p ∈ rectangleColors m i k j l) : p = s ∨ p = t := by
    simpa [colors] using mem
  have coeff (p : Fin 3) (hp : p = s ∨ p = t) (v : ℝ) :
      (β p - β t)*v = (β s - β t)*(if p=s then v else 0) := by
    rcases hp with rfl | rfl <;> simp [st.symm]
  have a := coeff (m i j) (pair _ (by simp [rectangleColors])) (g i j)
  have b := coeff (m k l) (pair _ (by simp [rectangleColors])) (g k l)
  have c := coeff (m i l) (pair _ (by simp [rectangleColors])) (g i l)
  have d := coeff (m k j) (pair _ (by simp [rectangleColors])) (g k j)
  have h := raw i k j l
  have h' := weighted i k j l
  change β (m i j)*g i j + β (m k l)*g k l =
    β (m i l)*g i l + β (m k j)*g k j at h'
  have split : (if m i j=s then g i j else 0)+(if m k l=s then g k l else 0) =
      (if m i l=s then g i l else 0)+(if m k j=s then g k j else 0) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (scaleDistinct.ne st))
    rw [mul_add,mul_add,← a,← b,← c,← d]
    linear_combination h' - β t * h
  have masks := no_proper_split (pos i j) (pos k l) (pos i l) (pos k j)
    (fun e => hj.ne (distinct e).2) (fun e => hi.ne (distinct e).1)
    (fun e => hi.ne (distinct e).1.symm) (fun e => hj.ne (distinct e).2.symm)
    h (decide (m i j=s)) (decide (m k l=s)) (decide (m i l=s)) (decide (m k j=s))
    (by simpa only [decide_eq_true_eq] using split)
  have same (p : Fin 3) (hp : p = s ∨ p = t) (a : m i j = s ∨ m i j = t)
      (eq : decide (p = s) = decide (m i j = s)) : p = m i j := by
    rcases hp with hps | hpt <;> rcases a with hms | hmt
    · exact hps.trans hms.symm
    · simp [hps,hmt,st.symm] at eq
    · simp [hpt,hms,st.symm] at eq
    · exact hpt.trans hmt.symm
  have u := pair (m i j) (by simp [rectangleColors])
  have v := same (m k l) (pair _ (by simp [rectangleColors])) u masks.1.symm
  have y := same (m i l) (pair _ (by simp [rectangleColors])) u ((masks.1.trans masks.2.1).symm)
  have z := same (m k j) (pair _ (by simp [rectangleColors])) u
    ((masks.1.trans (masks.2.1.trans masks.2.2)).symm)
  simp [rectangleColors, v,y,z] at card

def NoBichromatic (m : Table (Fin 3)) : Prop :=
  ∀ i k j l, i < k → j < l → (rectangleColors m i k j l).card ≠ 2

def ZeroDiagonal (m : Table (Fin 3)) : Prop :=
  ∃ i k j l, i < k ∧ j < l ∧
    ((m i j = 0 ∧ m k l = 0 ∧ m i l ≠ 0 ∧ m k j ≠ 0) ∨
      (m i l = 0 ∧ m k j = 0 ∧ m i j ≠ 0 ∧ m k l ≠ 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem monochrome_or_zero_diagonal : ∀ m : Table (Fin 3),
    NoBichromatic m → (∀ i j, m i j = m 0 0) ∨ ZeroDiagonal m := by
  unfold NoBichromatic ZeroDiagonal rectangleColors
  decide +kernel

/-- A nonproportional additive rescaling of a positive distinct grid
requires at least four different coordinate multipliers. -/
theorem three_scales_are_constant {g : Table ℝ} {m : Table (Fin 3)} {β : Fin 3 → ℝ}
    (pos : ∀ i j, 0 < g i j) (distinct : g.Injective2)
    (raw : Rectangular g) (weighted : Rectangular fun i j => β (m i j) * g i j)
    (scaleDistinct : Injective β) (least : ∀ c ≠ 0, β 0 < β c) :
    ∀ i j, m i j = m 0 0 := by
  rcases monochrome_or_zero_diagonal m
      (fun _ _ _ _ hi hj => no_bichromatic_rectangle pos distinct raw weighted scaleDistinct hi hj)
    with mono | ⟨i,k,j,l,_,_,diag⟩
  · exact mono
  · have h := raw i k j l
    have h' := weighted i k j l
    change β (m i j)*g i j + β (m k l)*g k l =
      β (m i l)*g i l + β (m k j)*g k j at h'
    exfalso
    rcases diag with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
    · rw [a,b] at h'
      have eq : (β (m i l)-β 0)*g i l + (β (m k j)-β 0)*g k j = 0 := by
        linear_combination β 0 * h - h'
      exact (add_pos (mul_pos (sub_pos.mpr (least _ c)) (pos i l))
        (mul_pos (sub_pos.mpr (least _ d)) (pos k j))).ne' eq
    · rw [a,b] at h'
      have eq : (β (m i j)-β 0)*g i j + (β (m k l)-β 0)*g k l = 0 := by
        linear_combination h' - β 0 * h
      exact (add_pos (mul_pos (sub_pos.mpr (least _ c)) (pos i j))
        (mul_pos (sub_pos.mpr (least _ d)) (pos k l))).ne' eq

/-- Numerical Wronskian obstruction at one order-three ramification point.
The multiplicity count, total degree and local bounds encode the written
pencil and Wronskian theorems for a three-dimensional value system. -/
theorem three_dimensional_wronskian {P : Type*} [Fintype P]
    (M W : P → ℕ) (D : ℕ) (dM : (∑ p, M p) = D) (dW : (∑ p, W p) = D)
    (lower : ∀ p, M p ≤ W p) (ram : ∃ p, M p < W p) : False := by
  obtain ⟨p,hp⟩ := ram
  have h := Finset.sum_lt_sum (fun i (_ : i ∈ Finset.univ) => lower i)
    ⟨p,Finset.mem_univ _,hp⟩
  rw [dM,dW] at h
  exact (lt_irrefl D) h

theorem three_sections_local_budget {a b c : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    a+b+c ≤ 3*(b+c)-3 ∧ (a+b+c = 3*(b+c)-3 → a=1 ∧ b=1 ∧ c=1) := by
  omega

theorem three_root_contact_bound {a b c W : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (single : a = 0 → b = 0 → 0 < c → 3*c-2 ≤ W)
    (multiple : 0 < b → 3*(b+c)-3 ≤ W) :
    a+b+c ≤ W ∧ (6 ≤ W → a+b+c < W) := by
  by_cases hb : 0 < b
  · have := multiple hb
    omega
  · by_cases hc : 0 < c
    · have h := single (by omega) (by omega) hc
      omega
    · omega

def splitCubic (u : ℚ) : ℚ := u*(u-1)/6

theorem split_weierstrass (u y : ℚ) (eq : y^3 = splitCubic u) :
    (6*u-3)^2 = (6*y)^3+9 := by
  unfold splitCubic at eq
  linear_combination -216 * eq

theorem split_double_abscissa : ((3*(6:ℚ)^2)/(2*15))^2 - 2*6 = 24/25 := by
  norm_num

theorem nonsplit_binary_cubic_boundary {K : Type*} [Field K] [CharZero K]
    (u : K) (root : u^3+u+1 = 0) : 3*u^2+1 ≠ 0 := by
  intro deriv
  have h : (31:K) = 0 := calc
    _ = 4*(3*u^2+1)-3*(2*u-3)*(3*(u^3+u+1)-u*(3*u^2+1)) := by ring
    _ = _ := by simp [root,deriv]
  exact (by norm_num : (31:K) ≠ 0) h

theorem nonsplit_binary_cubic_no_rat_root (u : ℚ) (root : u^3+u+1 = 0) : False := by
  let p : Polynomial ℤ := Polynomial.X^3+(Polynomial.X+Polynomial.C 1)
  have degree : (Polynomial.X+Polynomial.C 1 : Polynomial ℤ).degree < 3 := by
    rw [Polynomial.degree_X_add_C]
    norm_num
  have monic : p.Monic := Polynomial.monic_X_pow_add degree
  have r : Polynomial.aeval u p = 0 := by
    simpa [p, add_assoc] using root
  obtain ⟨z,hz,dvd⟩ := exists_integer_of_is_root_of_monic monic r
  have h : z ∣ (1:ℤ) := by simpa [p, Polynomial.coeff_X_pow] using dvd
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h) with h | h <;> norm_num [hz,h] at root

theorem nonsplit_binary_cubic_mark : (1:ℚ)^3 = 0^3+0+1 := by norm_num

/-- An arbitrary-degree comparison with repeated rows, using the same
connected split cubic cover and the same rational base mark in every degree. -/
theorem repeated_family_mark (m : ℕ) (hm : 0 < m) :
    (1:ℚ) < 2 ∧ (2:ℚ) < 2*4^m ∧
    (2:ℚ)^3 = 8*splitCubic 3 ∧ ((2:ℚ)*4^m)^3 = 8*splitCubic 3 * (4^m)^3 := by
  refine ⟨by norm_num, ?_, by norm_num [splitCubic], ?_⟩
  · have h : (1:ℚ) < 4^m := one_lt_pow₀ (by norm_num) hm.ne'
    linarith
  · rw [mul_pow]
    norm_num [splitCubic]

theorem reflected_factor_moves (m : ℕ) (hm : 0 < m) :
    (1:ℚ)^(3*m) ≠ 2^(3*m) := by
  rw [one_pow]
  exact ne_of_lt (one_lt_pow₀ (by norm_num) (by omega))

#print axioms three_branch_residues
#print axioms phase_cube
#print axioms imaginary_sixth_power
#print axioms ternary_twist_squareclass
#print axioms fixed_ratios_along_paths
#print axioms fixed_on_fermat_row_and_column
#print axioms no_bichromatic_rectangle
#print axioms monochrome_or_zero_diagonal
#print axioms three_scales_are_constant
#print axioms three_dimensional_wronskian
#print axioms three_sections_local_budget
#print axioms three_root_contact_bound
#print axioms split_weierstrass
#print axioms split_double_abscissa
#print axioms nonsplit_binary_cubic_boundary
#print axioms nonsplit_binary_cubic_no_rat_root
#print axioms nonsplit_binary_cubic_mark
#print axioms repeated_family_mark
#print axioms reflected_factor_moves

end OMA.SemiMagicCubes.WholeSquareArrangementRankOne
