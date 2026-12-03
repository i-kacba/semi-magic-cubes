import WholeSquareFarArmSteps
import WholeSquareEightGapContentPell

/-! The six-gap cap at degree thirteen fails even in the primitive
eight-cube relaxation. This uses the existing periodic Pell family. -/
namespace OMA.SemiMagicCubes.WholeSquareGapUpperEight

open ResearchClaims WholeSquareEightGapContent

def product (y : Fin 8 → ℤ) : ℤ := ∏ j, gaps y j

private theorem product_eq (y : Fin 8 → ℤ) :
    product y = (gaps y 0*gaps y 1*gaps y 2)*(gaps y 3*gaps y 5*gaps y 4) := by
  simp only [product, Fin.prod_univ_succ, Fin.prod_univ_zero]
  change gaps y 0*(gaps y 1*(gaps y 2*(gaps y 3*(gaps y 4*(gaps y 5*1))))) = _
  ring

private theorem horizontal_sum (y : Fin 8 → ℤ) : gaps y 0+gaps y 2 = gaps y 1 := by
  simp [gaps]

private theorem vertical_sum (y : Fin 8 → ℤ) : gaps y 3+gaps y 4 = gaps y 5 := by
  simp [gaps]

private theorem wide_axis {x y Z : ℤ} (zp : 0 ≤ Z) (xp : 0 ≤ x) (yp : 0 ≤ y)
    (hx : Z^2 ≤ 64*x) (hy : Z^2 ≤ 64*y) (wide : Z^3 ≤ 4*(x+y)) :
    Z^8 ≤ 2^11*(x*(x+y)*y) := by
  have sm : Z^2*(x+y) ≤ 128*x*y := calc
    _ = Z^2*x+Z^2*y := by ring
    _ ≤ (64*y)*x+(64*x)*y := add_le_add (mul_le_mul_of_nonneg_right hy xp)
      (mul_le_mul_of_nonneg_right hx yp)
    _ = _ := by ring
  have wide2 := pow_le_pow_left₀ (pow_nonneg zp 3) wide 2
  calc
    _ = Z^2*(Z^3)^2 := by ring
    _ ≤ Z^2*(4*(x+y))^2 := mul_le_mul_of_nonneg_left wide2 (sq_nonneg Z)
    _ = 16*((Z^2*(x+y))*(x+y)) := by ring
    _ ≤ 16*((128*x*y)*(x+y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sm (add_nonneg xp yp)) (by decide)
    _ = _ := by ring

private theorem basic_axis {x y Z : ℤ} (xp : 0 ≤ x) (yp : 0 ≤ y)
    (hx : Z^2 ≤ 64*x) (hy : Z^2 ≤ 64*y) :
    Z^6 ≤ 2^18*(x*(x+y)*y) := by
  have hs : Z^2 ≤ 64*(x+y) :=
    hx.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right yp) (by decide))
  calc
    _ = Z^2*Z^2*Z^2 := by ring
    _ ≤ (64*x)*(64*(x+y))*(64*y) := by gcongr
    _ = _ := by ring

private theorem rectangle_product {a b c d : ℤ} (ap : 0 < a) (ab : a < b) (ac : a < c)
    (hc : a^3+d^3=b^3+c^3) :
    a^5 ≤ 5*((b^3-a^3)*(c^3-a^3)) := by
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have bd := cube.lt_iff_lt.mp (show b^3 < d^3 by linarith only [hc,cube ac])
  have cd := cube.lt_iff_lt.mp (show c^3 < d^3 by linarith only [hc,cube ab])
  have m := WholeSquareFarArmSteps.touching ap ab ac bd cd hc
  have l := (WholeSquareFarArmSteps.gap_bounds (ap.trans ac) cd).1
  have r := (WholeSquareFarArmSteps.gap_bounds (ap.trans ab) bd).1
  calc
    _ ≤ d^5 := pow_le_pow_left₀ ap.le (ab.trans bd).le _
    _ = d*d^4 := by ring
    _ ≤ (5*(d-b)*(d-c))*d^4 := mul_le_mul_of_nonneg_right m (by positivity)
    _ = 5*(((d-c)*d^2)*((d-b)*d^2)) := by ring
    _ ≤ 5*((d^3-c^3)*(d^3-b^3)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul l.le r.le (mul_nonneg (sub_nonneg.mpr bd.le) (sq_nonneg _))
          ((mul_nonneg (sub_nonneg.mpr cd.le) (sq_nonneg _)).trans l.le)) (by decide)
    _ = _ := by
      rw [show d^3-c^3=b^3-a^3 by linarith only [hc],
        show d^3-b^3=c^3-a^3 by linarith only [hc]]

private theorem shallow {y : Fin 8 → ℤ} (compat : Compatible y)
    (pos : ∀ i, 0 < y i) (gap : ∀ j, 0 < gaps y j)
    (least : ∀ j, gaps y 0 ≤ gaps y j) (small : y 7 ≤ 2*y 4) :
    (y 7)^14 ≤ 2^29*product y := by
  let a := y 4
  let Z := y 7
  let H := gaps y 0
  have ap : 0 < a := pos 4
  have zp : 0 < Z := pos 7
  have cube := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  obtain ⟨eq01,eq2,eq3⟩ := compat
  have x := gap 3
  have u := gap 4
  have v := gap 5
  have h := gap 0
  change 0 < y 2^3-y 0^3 at x
  change 0 < y 0^3-y 4^3 at u
  change 0 < y 2^3-y 4^3 at v
  change 0 < y 1^3-y 0^3 at h
  have e01 : a^3+y 1^3 = y 5^3+y 0^3 := by dsimp [a]; linarith only [eq2]
  have e02 : a^3+y 3^3 = y 5^3+y 2^3 := by dsimp [a]; linarith only [eq01,eq2]
  have hr : a < y 5 := cube.lt_iff_lt.mp (by dsimp [a]; linarith only [h,eq2])
  have h4 : a^5 ≤ (5*H)*gaps y 4 := by
    have e := rectangle_product ap hr (cube.lt_iff_lt.mp (sub_pos.mp u)) e01
    change a^5 ≤ (5*(y 1^3-y 0^3))*(y 0^3-y 4^3)
    dsimp [a] at e
    rw [show y 1^3-y 0^3=y 5^3-y 4^3 by linarith only [eq2]]
    simpa only [mul_assoc] using e
  have h5 : a^5 ≤ (5*H)*gaps y 5 := by
    have e := rectangle_product ap hr (cube.lt_iff_lt.mp (sub_pos.mp v)) e02
    change a^5 ≤ (5*(y 1^3-y 0^3))*(y 2^3-y 4^3)
    dsimp [a] at e
    rw [show y 1^3-y 0^3=y 5^3-y 4^3 by linarith only [eq2]]
    simpa only [mul_assoc] using e
  have h3 : a^5 ≤ (5*H)*gaps y 3 := by
    have e := rectangle_product (pos 0) (cube.lt_iff_lt.mp (sub_pos.mp h))
      (cube.lt_iff_lt.mp (sub_pos.mp x)) eq01
    have c := pow_le_pow_left₀ ap.le (cube.lt_iff_lt.mp (sub_pos.mp u)).le 5
    exact c.trans (by
      change y 0^5 ≤ (5*(y 1^3-y 0^3))*(y 2^3-y 0^3)
      simpa only [mul_assoc] using e)
  have hh : H^3 ≤ gaps y 0*gaps y 1*gaps y 2 := by
    rw [pow_succ, pow_two]
    have Hp : 0 ≤ H := (gap 0).le
    have e := mul_le_mul_of_nonneg_left (least 1) Hp
    exact mul_le_mul e (least 2) Hp ((mul_nonneg Hp Hp).trans e)
  have scale : Z^15 ≤ 2^15*a^15 := by
    simpa only [mul_pow] using pow_le_pow_left₀ zp.le small 15
  have s15 : a^15 ≤ 125*product y := by
    have Hp : 0 ≤ H := (gap 0).le
    have G3 : 0 ≤ gaps y 3 := (gap 3).le
    have G4 : 0 ≤ gaps y 4 := (gap 4).le
    have G5 : 0 ≤ gaps y 5 := (gap 5).le
    calc
      _ = a^5*a^5*a^5 := by ring
      _ ≤ ((5*H)*gaps y 3)*((5*H)*gaps y 5)*((5*H)*gaps y 4) := by gcongr
      _ = 125*(H^3*(gaps y 3*gaps y 5*gaps y 4)) := by ring
      _ ≤ 125*product y := by rw [product_eq]; gcongr
  calc
    _ ≤ Z^15 := pow_le_pow_right₀ (by omega : 1 ≤ Z) (by decide)
    _ ≤ 2^15*a^15 := scale
    _ ≤ 2^15*(125*product y) := mul_le_mul_of_nonneg_left s15 (by decide)
    _ ≤ 2^29*product y := by
      have P : 0 ≤ product y := Finset.prod_nonneg (fun i _ => (gap i).le)
      nlinarith only [P]

private theorem deep {y : Fin 8 → ℤ} (compat : Compatible y)
    (pos : ∀ i, 0 < y i) (gap : ∀ j, 0 < gaps y j)
    (lower : ∀ j, (y 7)^2 ≤ 64*gaps y j) (wide : 2*y 4 ≤ y 7) :
    (y 7)^14 ≤ 2^29*product y := by
  let Z := y 7
  let a := y 4
  have zp : 0 ≤ Z := (pos 7).le
  have ap : 0 ≤ a := (pos 4).le
  have ac : 8*a^3 ≤ Z^3 := by
    simpa only [mul_pow,show (2:ℤ)^3=8 by decide] using
      pow_le_pow_left₀ (mul_nonneg (by decide : (0:ℤ) ≤ 2) ap) wide 3
  have span : gaps y 1+gaps y 5 = Z^3-a^3 := by
    simp [gaps,Z,a]
    linarith only [compat.2.2]
  have split : Z^3 ≤ 4*gaps y 1 ∨ Z^3 ≤ 4*gaps y 5 := by
    by_contra! h
    linarith only [span,ac,h.1,h.2,pow_nonneg zp 3]
  have gh := horizontal_sum y
  have gv := vertical_sum y
  rcases split with h | v
  · have H := wide_axis zp (gap 0).le (gap 2).le (lower 0) (lower 2) (by rwa [gh])
    have V := basic_axis (gap 3).le (gap 4).le (lower 3) (lower 4)
    rw [gh] at H
    rw [gv] at V
    calc
      _ = Z^8*Z^6 := by ring
      _ ≤ (2^11*(gaps y 0*gaps y 1*gaps y 2))*(2^18*(gaps y 3*gaps y 5*gaps y 4)) :=
        mul_le_mul H V (by positivity) ((pow_nonneg zp 8).trans H)
      _ = _ := by rw [product_eq]; ring
  · have H := basic_axis (gap 0).le (gap 2).le (lower 0) (lower 2)
    have V := wide_axis zp (gap 3).le (gap 4).le (lower 3) (lower 4) (by rwa [gv])
    rw [gh] at H
    rw [gv] at V
    calc
      _ = Z^6*Z^8 := by ring
      _ ≤ (2^18*(gaps y 0*gaps y 1*gaps y 2))*(2^11*(gaps y 3*gaps y 5*gaps y 4)) :=
        mul_le_mul H V (by positivity) ((pow_nonneg zp 6).trans H)
      _ = _ := by rw [product_eq]; ring

/-- All six gaps are exact additive cube gaps in the eight-marked family,
with positive distinct integer values, and the maximum is a marked root.
The cap at degree thirteen fails on this relaxation of the full grid. -/
theorem no_eight_cube_cap (C : ℤ) : ∃ y : Fin 8 → ℤ,
    Compatible y ∧ Primitive y ∧ (∀ i, 0 < y i) ∧ (∀ i j, 0 < values y i j) ∧
    (values y).Injective2 ∧ gapGcd y = 1 ∧ (∀ i, y i ≤ y 7) ∧
    (∀ i j, values y i j ≤ (y 7)^3) ∧ (y 7)^14 ≤ 2^29*product y ∧
    C*(y 7)^13 < product y := by
  let T := 2^29*C
  obtain ⟨y,hc,hp,pos,val,distinct,big,gcd,least,quad,_⟩ := periodic_family (T^3)
  have gap (j) := (big j).2
  let Z := y 7
  have zp : 0 < Z := pos 7
  have Zbig : T < Z := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).lt_iff_lt.mp
    have h := (big 3).1
    change T^3 < y 2^3-y 0^3 at h
    nlinarith only [h,hc.2.2,pow_pos (pos 6) 3]
  have eps (j) : Z^2 ≤ 64*gaps y j := by
    nlinarith only [quad,least j,sq_nonneg Z]
  have floor : Z^14 ≤ 2^29*product y := by
    rcases le_total (2*y 4) Z with deepCase | shallowCase
    · exact deep hc pos gap eps deepCase
    · exact shallow hc pos gap least shallowCase
  have mx (i j) : values y i j ≤ Z^3 := by
    have g0 := gap 0
    have g1 := gap 1
    have g2 := gap 2
    have g3 := gap 3
    have g4 := gap 4
    simp [gaps] at g0 g1 g2 g3 g4
    rw [values_eq hc]
    obtain ⟨rect,eq1,eq2⟩ := hc
    fin_cases i <;> fin_cases j <;> simp [Z] <;> linarith only [rect,eq1,eq2,g0,g1,g2,g3,g4]
  have maxroot (i) : y i ≤ Z := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).le_iff_le.mp
    have a (k l) := mx k l
    simp only [values_eq hc] at a
    fin_cases i
    · exact a 0 0
    · exact a 0 1
    · exact a 1 0
    · exact a 1 1
    · exact a 2 0
    · exact a 2 1
    · exact a 0 2
    · exact a 1 2
  refine ⟨y,hc,hp,pos,val,distinct,gcd,maxroot,mx,floor,?_⟩
  apply (mul_lt_mul_iff_right₀ (by decide : (0:ℤ) < 2^29)).mp
  calc
    _ = T*Z^13 := by dsimp [T,Z]; ring
    _ < Z*Z^13 := mul_lt_mul_of_pos_right Zbig (pow_pos zp _)
    _ = Z^14 := by ring
    _ ≤ _ := floor

/-- Every cube condition of the marked table is already present in
compatibility except the one at the omitted corner. -/
theorem integer_completion_iff {y : Fin 8 → ℤ} (hc : Compatible y) :
    (∃ roots : Grid ℤ, ∀ i j, (roots i j)^3 = values y i j) ↔
      ∃ z : ℤ, z^3 = y 4^3+y 6^3-y 0^3 := by
  constructor
  · rintro ⟨roots,h⟩
    refine ⟨roots 2 2,?_⟩
    rw [h,values_eq hc]
    rfl
  · rintro ⟨z,hz⟩
    refine ⟨![![y 0,y 1,y 6],![y 2,y 3,y 7],![y 4,y 5,z]],?_⟩
    intro i j
    rw [values_eq hc]
    fin_cases i <;> fin_cases j <;> first | rfl | exact hz

#print axioms integer_completion_iff
#print axioms no_eight_cube_cap

end OMA.SemiMagicCubes.WholeSquareGapUpperEight
