import WholeSquareArrangementLinear

/-! A loss at an ordinary triple, and the normalization of a pair of
marked points in a moving pencil. -/
namespace OMA.SemiMagicCubes.WholeSquareArrangementPencils

open WholeSquareArrangementLinear (I V crossing evaluate)

def matchingTable {R : Type*} [CommRing R] (q a x y : R) : I → I → R :=
  ![![a,x,a+q*x-y],![y,x+y-a,q*x],![a-x+q*y,q*y,a+(q-1)*(x+y)]]

theorem matching_additive {R : Type*} [CommRing R] (q a x y : R) (i j : I) :
    matchingTable q a x y i j+a=matchingTable q a x y i 0+matchingTable q a x y 0 j := by
  fin_cases i <;> fin_cases j <;> simp [matchingTable] <;> ring

def matchingForms : Fin 7 → V :=
  ![(1,0,0),(0,1,0),(0,0,1),(-1,1,1),(1,8,-1),(1,-1,8),(1,7,7)]

def matchingIndex : I → I → Fin 7 :=
  ![![0,1,4],![2,3,1],![5,2,6]]

def matchingScale : I → I → ℤ :=
  ![![1,1,1],![1,1,8],![1,8,1]]

theorem matching_restriction (x : V) (i j : I) :
    matchingTable 8 x.1 x.2.1 x.2.2 i j=
      matchingScale i j*evaluate (matchingForms (matchingIndex i j)) x := by
  fin_cases i <;> fin_cases j <;>
    simp [matchingTable,matchingScale,evaluate,matchingForms,matchingIndex] <;> ring

def passing (x : V) : ℕ :=
  (Finset.univ.filter fun i : Fin 7 => evaluate (matchingForms i) x=0).card

def ambientDefect (x : V) : ℕ :=
  WholeSquareFlats.defect
    ![-x.1,-x.2.2,-(x.1-x.2.1+8*x.2.2)]
    ![0,x.2.1-x.1,8*x.2.1-x.2.2]

/-- Every meeting point is at most triple. The matching of diagonal
zeros gives the only uncompensated correction. -/
theorem matching_incidence : ∀ i j : Fin 7, i<j →
    let x := crossing (matchingForms i) (matchingForms j)
    x ≠ (0,0,0) ∧ 2≤passing x ∧ passing x≤3 ∧
    ((passing x:ℤ)-2)-(ambientDefect x:ℤ) =
      if x.1=0 ∧ x.2.1+x.2.2=0 then 1 else 0 := by decide +kernel

theorem matching_physical :
    (∀ i j, 0 < matchingTable 8 1 4 (5:ℤ) i j) ∧
    (∀ i, StrictMono (matchingTable 8 1 4 (5:ℤ) i)) ∧
    (∀ j, StrictMono (fun i => matchingTable 8 1 4 (5:ℤ) i j)) ∧
    (∀ p q : I × I, p≠q →
      matchingTable 8 1 4 (5:ℤ) p.1 p.2 ≠ matchingTable 8 1 4 (5:ℤ) q.1 q.2) := by
  decide +kernel

theorem matching_rational_boundary (q : ℚ) :
    matchingTable q 1 1 q = fun i _ => (![1,q,q^2] : I → ℚ) i := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [matchingTable] <;> ring

/-- On the fixed ray x+y=9a the three diagonal cube tests are exact,
while the plane can approach the diagonal-zero point at finite places. -/
theorem matching_fixed_diagonal (a x : ℤ) :
    matchingTable 8 a x (9*a-x) 0 0=a ∧
    matchingTable 8 a x (9*a-x) 1 1=8*a ∧
    matchingTable 8 a x (9*a-x) 2 2=64*a := by
  refine ⟨rfl,?_,?_⟩ <;> simp [matchingTable] <;> ring

theorem matching_elliptic_equations (a x : ℚ) :
    let y := a+1-x
    matchingTable 8 a x y 1 1=1 ∧
    matchingTable 8 a x y 0 2+1=9*x ∧
    matchingTable 8 a x y 2 0+1=9*y ∧
    matchingTable 8 a x y 2 2-8*a=7 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> simp [matchingTable] <;> ring

/-- Simultaneous change of the branch scale and two entries realizes the
Möbius map fixing the marked value zero. -/
theorem move_two_marks {t x d p : ℚ} (p₀ : p≠0)
    (h₁ : 1+t*(x/p)≠0) (h₂ : 1+t*((x+d)/p)≠0) :
    let P := p*(1+t*(x/p))*(1+t*((x+d)/p))
    let X := x*(1+t*((x+d)/p))
    X/P=(x/p)/(1+t*(x/p)) ∧
    (X+d)/P=((x+d)/p)/(1+t*((x+d)/p)) := by
  dsimp only
  generalize e₁ : 1+t*(x/p)=u at *
  generalize e₂ : 1+t*((x+d)/p)=v at *
  constructor
  · field_simp [p₀,h₁,h₂]
  · have same : x*v+d=(x+d)*u := by
      rw [←e₁,←e₂]
      ring
    rw [same]
    field_simp [p₀,h₁,h₂]

/-- A nonzero cycle coefficient recovers the relative scale of two
disjoint groups from their separate normalized entries. -/
theorem packet_scale {a b s : ℚ} (bn : b≠0) (eq : a+s*b=0) :
    s = -a/b := (eq_div_iff bn).mpr (by linarith)

#print axioms matching_additive
#print axioms matching_restriction
#print axioms matching_incidence
#print axioms matching_physical
#print axioms matching_rational_boundary
#print axioms matching_fixed_diagonal
#print axioms matching_elliptic_equations
#print axioms move_two_marks
#print axioms packet_scale

end OMA.SemiMagicCubes.WholeSquareArrangementPencils
