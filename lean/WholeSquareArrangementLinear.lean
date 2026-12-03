import WholeSquareArrangementHeight

/-! Exact incidence certificate for a plane obstructing the hereditary
comparison with the ambient arrangement budget. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementLinear

abbrev I := Fin 3
abbrev V := ℤ × ℤ × ℤ

def table {R : Type*} [CommRing R] (q A D X : R) : I → I → R :=
  ![![A,A+D,q*X], ![A+q*D,A+(q+1)*D,q*(X+D)], ![X,X+D,(q+1)*X-A]]

theorem table_additive {R : Type*} [CommRing R] (q A D X : R) (i j : I) :
    table q A D X i j+table q A D X 0 0=table q A D X i 0+table q A D X 0 j := by
  fin_cases i <;> fin_cases j <;> simp [table] <;> ring

def forms : Fin 7 → V :=
  ![(1,0,0),(1,1,0),(1,8,0),(1,9,0),(0,0,1),(0,1,1),(-1,0,9)]

def formIndex : I → I → Fin 7 :=
  ![![0,1,4],![2,3,5],![4,5,6]]

def scale : I → I → ℤ :=
  ![![1,1,8],![1,1,8],![1,1,1]]

def evaluate (p x : V) : ℤ :=
  p.1*x.1+p.2.1*x.2.1+p.2.2*x.2.2

theorem form_restriction (x : V) (i j : I) :
    table 8 x.1 x.2.1 x.2.2 i j=scale i j*evaluate (forms (formIndex i j)) x := by
  fin_cases i <;> fin_cases j <;> simp [table,scale,evaluate,forms,formIndex] <;> ring

def crossing (x y : V) : V :=
  (x.2.1*y.2.2-x.2.2*y.2.1,x.2.2*y.1-x.1*y.2.2,x.1*y.2.1-x.2.1*y.1)

theorem crossing_vanishes (x y : V) :
    evaluate x (crossing x y)=0 ∧ evaluate y (crossing x y)=0 := by
  constructor <;> unfold evaluate crossing <;> ring

def vanished (x : V) (i j : I) : Bool :=
  table 8 x.1 x.2.1 x.2.2 i j == 0

def pair (i : I) : I × I := ![(0,1),(0,2),(1,2)] i

def ambientRectangles (x : V) : ℕ :=
  (Finset.univ.filter fun p : I × I =>
    [vanished x (pair p.1).1 (pair p.2).1,vanished x (pair p.1).1 (pair p.2).2,
     vanished x (pair p.1).2 (pair p.2).1,vanished x (pair p.1).2 (pair p.2).2].all id).card

def ambientStrips (x : V) : ℕ :=
  (Finset.univ.filter fun i : I => ∀ j, vanished x (pair i).1 j = true ∧
    vanished x (pair i).2 j = true).card +
  (Finset.univ.filter fun j : I => ∀ i, vanished x i (pair j).1 = true ∧
    vanished x i (pair j).2 = true).card

def passing (x : V) : ℕ := (Finset.univ.filter fun i : Fin 7 => evaluate (forms i) x=0).card

/-- All 21 intersection charts have zero net correction except the
fourfold point A=D=0, where it is minus one. -/
theorem plane_incidence : ∀ i j : Fin 7, i<j →
    let x := crossing (forms i) (forms j)
    x ≠ (0,0,0) ∧ 2 ≤ passing x ∧
    ((passing x:ℤ)-2)-((ambientRectangles x:ℤ)-ambientStrips x) =
      if x.1=0 ∧ x.2.1=0 then 1 else 0 := by decide +kernel

theorem seven_forms : ∀ i j : Fin 7, i≠j → crossing (forms i) (forms j) ≠ (0,0,0) := by
  decide +kernel

theorem physical_example :
    (∀ i j, 0 < table 8 1 2 (20:ℤ) i j) ∧
    (∀ i, StrictMono (table 8 1 2 (20:ℤ) i)) ∧
    (∀ j, StrictMono (fun i => table 8 1 2 (20:ℤ) i j)) ∧
    (∀ p q : I × I, p≠q → table 8 1 2 (20:ℤ) p.1 p.2 ≠ table 8 1 2 (20:ℤ) q.1 q.2) := by
  decide +kernel

/-- In a two-by-three strip, the magnitudes of a full-support flow are
a, b, a+b. They cannot have cube ratios on all three paired links. -/
theorem strip_ratio_obstruction {a b x y : ℚ} (ap : 0 < a) (bp : 0 < b)
    (hx : x^3=a/b) (hy : y^3=(a+b)/b) : False := by
  have xn : x ≠ 0 := by
    intro z
    have e := div_pos ap bp
    rw [z] at hx
    norm_num at hx
    linarith
  have yn : y ≠ 0 := by
    intro z
    have e := div_pos (add_pos ap bp) bp
    rw [z] at hy
    norm_num at hy
    linarith
  apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) x 1 y xn one_ne_zero yn
  rw [hx,hy,add_div,div_self bp.ne',one_pow]

#print axioms table_additive
#print axioms form_restriction
#print axioms crossing_vanishes
#print axioms plane_incidence
#print axioms seven_forms
#print axioms physical_example
#print axioms strip_ratio_obstruction

end OMA.SemiMagicCubes.WholeSquareArrangementLinear
