import CompatibleGapDeterminant
import EdgeProductThreeValuation
import SixGapProduct

/-! Ramified-prime determinant credit by finite polynomial interpolation on the root nodes. -/

namespace OMA.SemiMagicCubes.ThreeGapDeterminant

noncomputable section

open Polynomial Matrix RootDeterminant CompatibleGap ResearchClaims

private abbrev Bi := Polynomial (Polynomial ℤ)
private abbrev con (z : ℤ) : Bi := C (C z)
private abbrev ev (x y : ℤ) : Bi →+* ℤ := (evalRingHom y).comp (evalRingHom (C x))

private theorem ev_C (x y : ℤ) (P : Polynomial ℤ) : ev x y (C P) = P.eval y := by
  simp [ev]
private theorem ev_X (x y : ℤ) : ev x y X = x := by simp [ev]
private theorem ev_con (x y z : ℤ) : ev x y (con z) = z := by simp [ev]

/-- The values of the cube are three times the values of an integer polynomial. -/
private def Good (a b : Fin 3 → ℤ) (P : Bi) : Prop :=
  ∃ Q : Bi, ∀ i j, (ev (a i) (b j) P)^3 = 3 * ev (a i) (b j) Q

private theorem good_add {a b : Fin 3 → ℤ} {P T : Bi} (h : Good a b P) (k : Good a b T) :
    Good a b (P+T) := by
  obtain ⟨R,hr⟩ := h
  obtain ⟨S,hs⟩ := k
  refine ⟨R+S+P*T*(P+T),fun i j => ?_⟩
  simp only [map_add,map_mul]
  linear_combination hr i j + hs i j

private theorem good_mul {a b : Fin 3 → ℤ} {P : Bi} (h : Good a b P) (T : Bi) :
    Good a b (P*T) := by
  obtain ⟨R,hr⟩ := h
  exact ⟨R*T^3, fun i j => by simp only [map_mul,map_pow,mul_pow,hr,mul_assoc]⟩

/-- If the values are drawn from at most three multiples of 3, their cubed
values admit exact division by 3 in the evaluation ring. -/
private theorem good_three {a b : Fin 3 → ℤ} {P : Bi} (s : Fin 3 → ℤ)
    (h : ∀ i j, ∃ t, ev (a i) (b j) P = 3*s t) : Good a b P := by
  refine ⟨con (s 0+s 1+s 2)*P^2 - con (3*(s 0*s 1+s 0*s 2+s 1*s 2))*P +
    con (9*s 0*s 1*s 2), fun i j => ?_⟩
  obtain ⟨t,ht⟩ := h i j
  simp only [map_add,map_sub,map_mul,map_pow,ev_con,ht]
  obtain rfl | rfl | rfl : t=0 ∨ t=1 ∨ t=2 := by omega
  all_goals ring

private theorem good_row {a b : Fin 3 → ℤ} {P : Bi} {f : Fin 3 → ℤ}
    (he : ∀ i j, ev (a i) (b j) P = f i) (hd : ∀ i, 3 ∣ f i) : Good a b P := by
  choose s hs using hd
  exact good_three s (fun i j => ⟨i,(he i j).trans (hs i)⟩)

private theorem good_constrow {a b : Fin 3 → ℤ} {P : Polynomial ℤ}
    (hd : ∀ j, 3 ∣ P.eval (b j)) : Good a b (C P) := by
  choose s hs using hd
  exact good_three s (fun i j => ⟨j,(ev_C (a i) (b j) P).trans (hs j)⟩)

private theorem split_at (P : Bi) (x : ℤ) :
    ∃ Q : Bi, P = C (P.eval (C x)) + (X-con x)*Q := by
  obtain ⟨Q,hQ⟩ := P.X_sub_C_dvd_sub_C_eval (a := C x)
  exact ⟨Q, by rw [←hQ]; ring⟩

/-- The cube of a polynomial vanishing modulo 3 at the nine points is exactly
three times another integer polynomial there. The row nodes are units. -/
private theorem cube_division {a b : Fin 3 → ℤ} (units : ∀ i, ¬3 ∣ a i) (P : Bi)
    (zero : ∀ i j, 3 ∣ ev (a i) (b j) P) : Good a b P := by
  obtain ⟨Q,hQ⟩ := split_at P (a 0)
  have first : Good a b (C (P.eval (C (a 0)))) := good_constrow (zero 0)
  rw [hQ]
  apply good_add first
  by_cases same : ∀ i, 3 ∣ a i - a 0
  · exact good_mul (good_row (fun i j => by simp only [map_sub,ev_X,ev_con]) same) Q
  push Not at same
  obtain ⟨k,hk⟩ := same
  obtain ⟨L,hL⟩ := split_at Q (a k)
  have second : Good a b (C (Q.eval (C (a k)))) := by
    apply good_constrow
    intro j
    have eq := congrArg (ev (a k) (b j)) hQ
    simp only [map_add,map_mul,map_sub,ev_C,ev_X,eval_C] at eq
    have dvd := dvd_sub (zero k j) (zero 0 j)
    change 3 ∣ ev (a k) (b j) P - (P.eval (C (a 0))).eval (b j) at dvd
    rw [eq,add_sub_cancel_left] at dvd
    exact ((show Prime (3 : ℤ) by norm_num).dvd_mul.mp dvd).resolve_left hk
  have hd (i : Fin 3) : 3 ∣ (a i-a 0)*(a i-a k) := by
    have h := units i
    have h0 := units 0
    have h1 := units k
    have e : 3 ∣ a i-a 0 ∨ 3 ∣ a i-a k := by omega
    exact e.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
  have prod : Good a b ((X-con (a 0))*(X-con (a k))) :=
    good_row (fun i j => by simp only [map_mul,map_sub,ev_X,ev_con]) hd
  rw [hL,mul_add,←mul_assoc,mul_comm (X-con (a 0)) (C _)]
  exact good_add (good_mul second _) (good_mul prod _)

private abbrev linearRoot (c : ℤ) : Bi := X + C X - con c

private theorem ev_linear (x y c : ℤ) : ev x y (linearRoot c) = x+y-c := by
  simp [linearRoot,ev]

private theorem improve_digit {x f d : ℤ} {n : ℕ} (unit : ¬3 ∣ x)
    (close : (3 : ℤ)^(n+1) ∣ x-f) (delta : x^3-f^3 = 3*d) :
    (3 : ℤ)^(n+2) ∣ x-(f+d) := by
  obtain ⟨t,ht⟩ := close
  obtain ⟨s,hs⟩ := unit_sq unit
  let m := (3 : ℤ)^n
  have ef : f = x-3*m*t := by rw [pow_succ] at ht; dsimp [m]; linarith
  refine ⟨t*(-s + x*m*t - (m*t)^2), ?_⟩
  rw [pow_succ, pow_succ]
  change x-(f+d) = m*3*3*(t*(-s+x*m*t-(m*t)^2))
  rw [ef] at delta ⊢
  apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
  linear_combination delta - 9*m*t*hs

/-- An integer bivariate polynomial on the first-column and first-row roots
interpolates every root to any prescribed finite 3-adic precision. -/
theorem root_interpolation (G : Matrix (Fin 3) (Fin 3) ℤ) (h : AdditiveCubes G)
    (hu : ∀ i j, ¬3 ∣ G i j) (n : ℕ) :
    ∃ P : Polynomial (Polynomial ℤ), ∀ i j, (3 : ℤ)^(n+1) ∣
      G i j - (P.eval (C (G i 0))).eval (G 0 j) := by
  let a (i : Fin 3) := G i 0
  let b (j : Fin 3) := G 0 j
  let c := G 0 0
  let L := linearRoot c
  have init (i j : Fin 3) : 3 ∣ G i j - ev (a i) (b j) L := by
    rw [ev_linear]
    have hg := three_dvd_cube_sub (G i j)
    have ha := three_dvd_cube_sub (a i)
    have hb := three_dvd_cube_sub (b j)
    have hc := three_dvd_cube_sub c
    have eq : G i j ^ 3 + c^3 = a i ^ 3 + b j ^ 3 := h i j
    omega
  change ∃ P : Bi, ∀ i j, (3 : ℤ)^(n+1) ∣ G i j-ev (a i) (b j) P
  induction n with
  | zero => exact ⟨L, by simpa using init⟩
  | succ n ih =>
    obtain ⟨P,close⟩ := ih
    have zero (i j : Fin 3) : 3 ∣ ev (a i) (b j) (L-P) := by
      rw [map_sub]
      have hp := (dvd_pow_self (3 : ℤ) (Nat.succ_ne_zero n)).trans (close i j)
      have hl := init i j
      omega
    obtain ⟨Q,hQ⟩ := cube_division (fun i => hu i 0) (L-P) zero
    let R := Q - (X+C X)*(X-con c)*(C X-con c) + L*P*(L-P)
    refine ⟨P+R, fun i j => ?_⟩
    rw [map_add]
    apply improve_digit (hu i j) (close i j)
    have eq : G i j ^ 3 + c^3 = a i^3 + b j^3 := h i j
    have e := hQ i j
    change (ev (a i) (b j) (L-P))^3 = 3 * ev (a i) (b j) Q at e
    rw [map_sub, show ev (a i) (b j) L = a i+b j-c from ev_linear ..] at e
    simp only [R,L,linearRoot,map_add,map_sub,map_mul,ev_X,ev_C,eval_X,eval_C]
    linear_combination eq + e

private theorem poly_split {R : Type*} [CommRing R] (P : Polynomial R) (a : R) :
    ∃ Q, P = C (P.eval a) + (X-C a)*Q := by
  obtain ⟨Q,h⟩ := P.X_sub_C_dvd_sub_C_eval (a := a)
  exact ⟨Q,by rw [←h]; ring⟩

/-- The row and column Vandermondes divide the determinant of any integer
bivariate polynomial evaluation table jointly. -/
theorem polynomial_det (P : Polynomial (Polynomial ℤ)) (a b : Fin 3 → ℤ) :
    vdm a * vdm b ∣ (Matrix.of fun i j => (P.eval (C (a i))).eval (b j)).det := by
  obtain ⟨Q,eP⟩ := poly_split P (C (a 0))
  obtain ⟨T,eQ⟩ := poly_split Q (C (a 1))
  let U : Fin 3 → Polynomial ℤ := ![P.eval (C (a 0)), Q.eval (C (a 1)), T.eval (C (a 2))]
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i => ![1, a i-a 0, (a i-a 0)*(a i-a 1)]
  let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => (U i).eval (b j)
  have shape : (Matrix.of fun i j => (P.eval (C (a i))).eval (b j)) = A*B := by
    ext i j
    have ep := congrArg (ev (a i) (b j)) eP
    have eq := congrArg (ev (a i) (b j)) eQ
    simp only [map_add,map_mul,map_sub,ev_C,ev_X,eval_C] at ep eq
    change ev (a i) (b j) P = _
    rw [ep,eq]
    simp [A,B,U,Matrix.mul_apply,Fin.sum_univ_three]
    fin_cases i <;> simp
    ring
  have detA : A.det = vdm a := by simp [A,Matrix.det_fin_three,vdm,mul_assoc]
  obtain ⟨z,hz⟩ := vdm_dvd_det_eval U b
  change B.det = vdm b*z at hz
  exact ⟨z, by rw [shape,Matrix.det_mul,detA,hz,mul_assoc]⟩

#print axioms root_interpolation
#print axioms polynomial_det

/-- On a unit edge its credited cube-gap exponent is the valuation of the
root difference, also when the two endpoint residues differ. -/
theorem edge_exponent {x y : ℤ} (hx : ¬3 ∣ x) (hy : ¬3 ∣ y) :
    padicValInt 3 (x^3-y^3)-1 = padicValInt 3 (x-y) := by
  by_cases same : x = y
  · simp [same]
  have nx : x ≠ 0 := by rintro rfl; exact hx (dvd_zero _)
  have ny : y ≠ 0 := by rintro rfl; exact hy (dvd_zero _)
  have vx : padicValInt 3 x = 0 := padicValInt.eq_zero_of_not_dvd hx
  have vy : padicValInt 3 y = 0 := padicValInt.eq_zero_of_not_dvd hy
  have step := cube_sub_val nx ny same
  rw [vx,vy] at step
  have jump := sameLead_eq_excess nx ny same
  unfold excess at jump
  rw [min_val_cubes nx ny,vx,vy] at jump
  split at jump <;> omega

/-- Sum of the three credited exponents on one boundary axis. -/
def axisExponent (a : Fin 3 → ℤ) : ℕ :=
  (padicValInt 3 (a 1^3-a 0^3)-1) + (padicValInt 3 (a 2^3-a 0^3)-1) +
  (padicValInt 3 (a 2^3-a 1^3)-1)

private theorem axis_dvd (a : Fin 3 → ℤ) (hu : ∀ i, ¬3 ∣ a i) :
    (3 : ℤ)^axisExponent a ∣ vdm a := by
  simp only [axisExponent,edge_exponent (hu 1) (hu 0),edge_exponent (hu 2) (hu 0),
    edge_exponent (hu 2) (hu 1),pow_add,vdm]
  exact mul_dvd_mul (mul_dvd_mul (pow_val_dvd _) (pow_val_dvd _)) (pow_val_dvd _)

/-- For every integer array of unit roots with additive cubes, the entire
ramified-prime credit of all six gaps divides the determinant simultaneously. -/
theorem three_credit {G : Matrix (Fin 3) (Fin 3) ℤ} (h : AdditiveCubes G)
    (hu : ∀ i j, ¬3 ∣ G i j) :
    (3 : ℤ)^(axisExponent (fun i => G i 0) + axisExponent (fun j => G 0 j)) ∣ G.det := by
  let a (i : Fin 3) := G i 0
  let b (j : Fin 3) := G 0 j
  let n := axisExponent a + axisExponent b
  have base : (3 : ℤ)^n ∣ vdm a * vdm b := by
    rw [show n = axisExponent a + axisExponent b by rfl, pow_add]
    exact mul_dvd_mul (axis_dvd _ (fun i => hu i 0)) (axis_dvd _ (fun j => hu 0 j))
  obtain ⟨P, close⟩ := root_interpolation G h hu n
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => (P.eval (C (a i))).eval (b j)
  have hom (i j) : ((3^n : ℕ) : ℤ) ∣ 1*G i j - 1*M i j := by
    push_cast
    simpa [M,a,b] using (pow_dvd_pow (3 : ℤ) (Nat.le_succ n)).trans (close i j)
  have diff : (3 : ℤ)^n ∣ G.det - M.det := by
    simpa using det_congr (X := G) (Y := M) (n := 3^n) (c := 1) (d := 1) hom
  have val : (3 : ℤ)^n ∣ M.det := base.trans (polynomial_det P a b)
  simpa only [sub_add_cancel] using dvd_add diff val

/-- The six indexed cube gaps as used in the sorted-grid statements. Natural
subtraction gives exponent zero on each noncolliding pair. -/
theorem sorted_grid_credit {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬3 ∣ g i j) :
    (∏ s : Fin 3, (3 : ℤ)^(padicValInt 3 (SixGaps.gap g s)-1)) *
    (∏ s : Fin 3, (3 : ℤ)^(padicValInt 3 (SixGaps.gap (SixGaps.transpose g) s)-1)) ∣
    (Matrix.of g).det := by
  have h := three_credit (additiveCubes_of_sortedRootGrid hg) (by simpa using hu)
  simpa [axisExponent,pow_add,Fin.prod_univ_three,SixGaps.gap,SixGaps.transpose,indexPair]
    using h

#print axioms edge_exponent
#print axioms three_credit
#print axioms sorted_grid_credit

end
end OMA.SemiMagicCubes.ThreeGapDeterminant
