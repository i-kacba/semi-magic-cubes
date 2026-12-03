import WholeSquareHeronRankTwoMatching

/-! Branch multiplicity and common-root restrictions on the low-genus
quotients of exact Heron matching curves. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronLowGenus

section Jets

variable {R : Type*} [CommRing R]

/-- At the all-origin tuple, clearing one packet's three pole factors
leaves the sum of differential cubes as the degree-three jet. -/
theorem three_pole_cubic_jet (B t a b c u v w : R) :
    let x := -1+t*u
    let y := -1+t*v
    let z := -1+t*w
    x*y*(t*c)^3 + x*z*(t*b)^3 + y*z*(t*a)^3 + B*(t*a*t*b*t*c)^3 =
      t^3*(a^3+b^3+c^3) + t^4*(c^3*(-u-v+t*u*v) +
        b^3*(-u-w+t*u*w) + a^3*(-v-w+t*v*w) + B*t^5*(a*b*c)^3) := by
  dsimp only
  ring

private def trace (x y z : R) := x*y+x*z+y*z

/-- At a finite CM fixed tuple of a packet the minority sign controls
the entire cubic jet, if the three signs have sum equal to the majority. -/
theorem minority_flex_cubic_jet (t s a b c : R) :
    trace (s+t^3*a) (s+t^3*b) (-s+t^3*c) =
      -s^2+t^3*(2*s*c)+t^6*trace a b c := by
  unfold trace
  ring

/-- At opposite finite flexes the sum has the sum-of-cubes jet and the
other trace summand contributes only in degree at least six. -/
theorem opposite_flex_cubic_jet (t s a b ell u : R) :
    u*((s+t^3*a)+(-s+t^3*b)) + (t*ell)^3*(s^2+(s+t^3*a)*(-s+t^3*b)) =
      t^3*u*(a+b)+t^6*ell^3*(s*(b-a)+t^3*a*b) := by ring

end Jets

/-- Nonzero rational readings cannot make a three-pole initial cubic
identically vanish. The sample direction here has all readings nonzero. -/
theorem three_pole_cubic_ne {a b c : ℚ} (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) :
    a^3+b^3+c^3 ≠ 0 := by
  intro h
  have negCube : (-c)^3 = -(c^3) := by ring
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
    a b (-c) an bn (neg_ne_zero.mpr cn) (by linarith only [h,negCube])

/-- Every physical rational trace is nonzero, including on the negative
Heron sign. This removes a possible constant 2-torsion projection. -/
theorem rational_trace_ne {a b c : ℚ} (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) :
    a^3+b^3-c^3 ≠ 0 := by
  intro h
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
    a b c an bn cn (sub_eq_zero.mp h)

/-- The nonzero-abscissa branch of rational 3-torsion contributes only
Heron class [-27]. Here A is the product of the first two packet roots. -/
theorem three_torsion_class {A t d : ℚ} (An : A ≠ 0)
    (curve : d=t^2-4*A^3) (division : A^3= -d) :
    ∃ u : ℚ, d=(-27)*u^6 := by
  have t2 : t^2=3*A^3 := by linear_combination division-curve
  let u := t/(3*A)
  have au : A=3*u^2 := by
    dsimp [u]
    field_simp
    nlinarith only [t2]
  refine ⟨u,?_⟩
  calc
    d = -A^3 := by linear_combination division
    _ = _ := by rw [au]; ring

private theorem rational_cube_four_ne (v : ℚ) : v^3 ≠ 4 := by
  intro h
  have two : (v^2/2)^3 = 2 := by rw [div_pow, ←pow_mul, show 2*3=3*2 by decide, pow_mul, h]; norm_num
  have nz : v^2/2 ≠ 0 := by intro z; rw [z] at two; norm_num at two
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
    1 1 (v^2/2) one_ne_zero one_ne_zero nz (by norm_num [two])

/-- If rational 2-torsion and rational 3-torsion coexist, the coefficient
is a sixth power and the Heron class is [4]. The two inputs to the last
hypothesis are the two branches of the 3-division polynomial. -/
theorem six_torsion_class {u v w d : ℚ} (dn : d ≠ 0)
    (two : u^3= -(16*d)) (three : w^2=16*d ∨ v^3= -(64*d)) :
    ∃ s : ℚ, d=4*s^6 := by
  have un : u ≠ 0 := by intro z; rw [z] at two; norm_num at two; exact dn two
  rcases three with tr | tr
  · let s := w/(-2*u)
    have s2 : s^2= -u/4 := by
      dsimp [s]
      field_simp
      nlinarith only [tr,two]
    refine ⟨s,?_⟩
    rw [show s^6=(s^2)^3 by ring,s2]
    linear_combination two/16
  · exfalso
    apply rational_cube_four_ne (v/u)
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero _ un)).mpr
    linear_combination tr-4*two

section Differentiate

variable {R : Type*} [CommRing R]

/-- The numerator of the common-character differential eliminates the
ordinate denominator by differentiating the Heron identity. -/
theorem differential_numerator (P t D DP Dt DD : R)
    (heron : D=t^2-4*P^3) (derivative : DD=2*t*Dt-12*P^2*DP) :
    t*(3*t*DP-2*P*Dt)=3*D*DP-P*DD := by rw [heron,derivative]; ring

/-- Change of root frame by u. The derivative of the frame cancels, so
this numerator is a differential valued in the tenth power of the root line. -/
theorem differential_frame (P t DP Dt u Du : R) :
    3*(u^6*t)*(u^4*DP+4*u^3*Du*P) - 2*(u^4*P)*(u^6*Dt+6*u^5*Du*t) =
      u^10*(3*t*DP-2*P*Dt) := by ring

end Differentiate

/-- Removing the common fractional Heron divisor gives the exact integral
local condition for the primitive-character differential to be holomorphic. -/
theorem differential_order {e k a : ℕ} (allowed : e=1 ∨ e=2 ∨ e=3 ∨ e=6)
    (integral : e*k % 6 = 0) :
    5*(e*k/6)+1 ≤ e*a+e ↔ 5*k/6 ≤ a := by
  rcases allowed with rfl | rfl | rfl | rfl <;> omega

/-- An order-six fixed branch of multiplicity at most three is smooth.
Its local multiplier is primitive, so its immersion order is coprime to six. -/
theorem primitive_branch_smooth {m : ℕ} (pos : 0 < m) (small : m ≤ 3)
    (primitive : Nat.Coprime m 6) : m=1 := by
  interval_cases m <;> simp_all [Nat.Coprime]

/-- The geometric contact digit is one at a full-inertia branch. The
maximum rectangle root sum is even at every all-pole specialization. -/
theorem primitive_contact_digit {k p : ℕ} (even : p%2=0) (contact : k=3*p+1) : k%6=1 := by omega

/-- Sum over all branches above the all-origin tuple. On each quotient
point of inertia e, the number of branches h/e cancels the factor e
in the log order. Bound in the quotient with no fractional orders. -/
theorem all_origin_contact_budget {h E : ℕ} (hp : 0 < h) (multiplicities : h*E ≤ 18) :
    E ≤ 18/h := (Nat.le_div_iff_mul_le hp).mpr (by simpa only [Nat.mul_comm] using multiplicities)

open scoped BigOperators

private abbrev I := Fin 3

private def rectangleOrders (a : I → I → ℚ) (i j : I) :=
  ∑ r, ∑ c, if r ≠ i ∧ c ≠ j then a r c else 0

private theorem inverse_orders (a : I → I → ℚ) (i j : I) :
    a i j = rectangleOrders a i j - (∑ c, rectangleOrders a i c)/2
      - (∑ r, rectangleOrders a r j)/2 + (∑ r, ∑ c, rectangleOrders a r c)/4 := by
  fin_cases i <;> fin_cases j <;> simp [rectangleOrders, Fin.sum_univ_three] <;> ring

/-- At a rational full-inertia branch the six maximal rectangle orders
leave the nonzero root support on a permutation of the diagonal. -/
theorem permutation_orders (a : I → I → ℚ) (M : ℚ) (b : I → ℚ)
    (shape : ∀ i j, rectangleOrders a i j = M - if i=j then b i else 0) (i j : I) :
    a i j = (M - b 0 - b 1 - b 2)/4 + if i=j then 0 else (b i+b j)/2 := by
  rw [inverse_orders a i j]
  simp_rw [shape]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

/-- Riemann–Hurwitz with the total fixed-branch contributions, including
possibly singular ambient intersections. -/
theorem low_genus_cutoffs {g h q R : ℕ} (low : q ≤ 1)
    (rh : 2*g+2*h = 2*h*q+R+2) :
    (h=2 → R≤18 → g≤10) ∧ (h=3 → R≤54 → g≤28) ∧ (h=6 → R≤78 → g≤40) := by
  refine ⟨?_,?_,?_⟩ <;> rintro rfl bound <;> omega

/-- Primitive-character degree budget for the full μ6 quotient. The
counts b₂,b₃,b₆ are on the quotient and the first two budgets count
fixed branches on its cover. -/
theorem sextic_residue_weight {b₂ b₃ b₆ s : ℕ} (inv : 3*b₂+b₆ ≤ 18)
    (cubic : 2*b₃+b₆ ≤ 27) (sextic : b₆ ≤ 3)
    (weight : 6*s ≤ 3*b₂+4*b₃+5*b₆) : s ≤ 13 := by omega

/-- When all zero-cell divisors are reduced and disjoint, boundary
contacts have order two or three. Their branch counts bound root degree. -/
theorem simple_cell_degree {d k b₂ b₃ : ℕ} (budget : 12*d ≤ k+3*b₂+2*b₃) :
    (k≤9 → b₂≤18 → b₃=0 → d≤5) ∧
    (k≤6 → b₂=0 → b₃≤27 → d≤5) ∧
    (k≤3 → 3*b₂≤18 → 2*b₃≤27 → d≤4) := by omega

#print axioms three_pole_cubic_jet
#print axioms minority_flex_cubic_jet
#print axioms opposite_flex_cubic_jet
#print axioms three_pole_cubic_ne
#print axioms rational_trace_ne
#print axioms three_torsion_class
#print axioms six_torsion_class
#print axioms differential_numerator
#print axioms differential_frame
#print axioms differential_order
#print axioms primitive_branch_smooth
#print axioms primitive_contact_digit
#print axioms all_origin_contact_budget
#print axioms permutation_orders
#print axioms low_genus_cutoffs
#print axioms sextic_residue_weight
#print axioms simple_cell_degree

end OMA.SemiMagicCubes.WholeSquareHeronLowGenus
