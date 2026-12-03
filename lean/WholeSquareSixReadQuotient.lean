import WholeSquareSixReadCone

/-! Finite quotient directions at index four and the residual estimate
for an equal cubic twist. The geometric inputs on fibres and the curve
height cone are kept explicit. -/
namespace OMA.SemiMagicCubes.WholeSquareSixReadQuotient

/-- On the threefold no four-dimensional translating subgroup can contain
an anomalous fibre once the projection has the known generic dimension. -/
theorem fibre_dimensions {h m a : ℕ} (dim : a≤2) (fibre : m≤a)
    (anomaly : 4+h+1≤6+m) (positive : 1 ≤ m) (noLine : 2≤h) :
    (h=2 ∧ a-m≤1) ∨ (h=3 ∧ a-m=0) := by omega

theorem two_relations {h t : ℕ} (sh : h≤2) (base : t≤2) : 2≤6-(h+t) := by omega

theorem squared_digit (e : ℕ) (small : e<3) : e≤2*((2*e)%3) := by
  interval_cases e <;> decide

/-- For a homogeneous representative m/n of a rational class, m*n²
is integral in the same class and is bounded by the cube of its height. -/
theorem norm_representative {m n : ℚ} (nz : n≠0) : (m/n)*n^3=m*n^2 := by
  field_simp

/-- A fixed quotient matrix multiplies the third eigenvalue by at most
its squared operator norm. A nonbranch coordinate bounds the twist
height by the quotient height. -/
theorem quotient_floor {L d H l η B C : ℝ} (bp : 0<B) (cp : 0<C) (ep : 0<η)
    (curve : η*H≤l) (compression : l≤B*L) (twist : d≤C*H) :
    η/(C*B)*d≤L := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos cp bp)]
  calc
    η*d ≤ η*(C*H) := mul_le_mul_of_nonneg_left twist ep.le
    _ = C*(η*H) := by ring
    _ ≤ C*(B*L) := mul_le_mul_of_nonneg_left (curve.trans compression) cp.le
    _ = L*(C*B) := by ring

/-- Height floor at eigenvalues one and two, and a twist-dependent third
floor, force a three-by-three principal-regulator budget. -/
theorem cubic_budget {h η d a b c e : ℝ} (hp : 0≤h) (ep : 0≤η) (dp : 0≤d)
    (one : h≤a) (two : h≤b) (three : η*d≤c) (minor : a*b*c≤e) :
    η*h^2*d≤e := by
  have ab := mul_le_mul one two hp (hp.trans one)
  have abc := mul_le_mul ab three (mul_nonneg ep dp)
    (mul_nonneg (hp.trans one) (hp.trans two))
  calc
    η*h^2*d = h*h*(η*d) := by ring
    _ ≤ _ := abc.trans minor

/-- Finite exceptional profiles, and a finite menu of kernels of
codimension at least two, leave a twist-height floor at high rank. -/
theorem high_rank_finite {P : Type*} (physical : Set P) (rank : P → ℕ)
    (weight volume : P → ℝ) (bad : Set P) (fb : bad.Finite)
    (finiteTwists : ∀ A, {p∈physical | weight p≤A}.Finite)
    {η : ℝ} (ep : 0<η)
    (alternative : ∀ p∈physical, p∉bad → rank p≤4 ∨ η*weight p≤volume p)
    (B : ℝ) : {p∈physical | 5≤rank p ∧ volume p≤B}.Finite := by
  apply (fb.union (finiteTwists (B/η))).subset
  rintro p ⟨hp,high,small⟩
  by_cases b : p∈bad
  · exact Or.inl b
  · apply Or.inr
    refine ⟨hp,(le_div_iff₀ ep).mpr ?_⟩
    rw [mul_comm]
    exact ((alternative p hp b).resolve_left (by omega)).trans small

#print axioms fibre_dimensions
#print axioms two_relations
#print axioms squared_digit
#print axioms norm_representative
#print axioms quotient_floor
#print axioms cubic_budget
#print axioms high_rank_finite
end OMA.SemiMagicCubes.WholeSquareSixReadQuotient
