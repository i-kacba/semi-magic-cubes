import ResearchClaims

/-! Crossing identities and obstructions for separated rectangle parameters. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleProductRigidity

open ResearchClaims Polynomial

section Grid

variable {K : Type} [Field K]

/-- In the nonzero pivot chart the two diagonal rectangles contribute the pairs of
arms `(a,b)` and `(c,d)`. The other two corners impose two more cube equations. -/
theorem rectangle_product_iff (a b c d u v s t : K) :
    (∀ i j : Fin 3,
      (![![1,b,d],![a,u,s],![c,t,v]] : Grid K) i j ^ 3 + 1 =
      (![![1,b,d],![a,u,s],![c,t,v]] : Grid K) i 0 ^ 3 +
      (![![1,b,d],![a,u,s],![c,t,v]] : Grid K) 0 j ^ 3) ↔
    u^3 = a^3+b^3-1 ∧ v^3 = c^3+d^3-1 ∧
      s^3 = a^3+d^3-1 ∧ t^3 = c^3+b^3-1 := by
  constructor
  · intro h
    have h₁ := h 1 1
    have h₂ := h 2 2
    have h₃ := h 1 2
    have h₄ := h 2 1
    simp at h₁ h₂ h₃ h₄
    exact ⟨eq_sub_of_add_eq h₁, eq_sub_of_add_eq h₂, eq_sub_of_add_eq h₃,
      eq_sub_of_add_eq h₄⟩
  · rintro ⟨hu, hv, hs, ht⟩ i j
    fin_cases i <;> fin_cases j <;> simp [hu, hv, hs, ht, add_comm]

/-- Matching arms determine all nine roots over a linearly ordered field. -/
theorem unique_normalized_completion [LinearOrder K] [IsStrictOrderedRing K]
    {g h : Grid K}
    (ag : ∀ i j, g i j ^ 3 + 1 = g i 0 ^ 3 + g 0 j ^ 3)
    (ah : ∀ i j, h i j ^ 3 + 1 = h i 0 ^ 3 + h 0 j ^ 3)
    (horizontal : g 0 = h 0) (vertical : ∀ i, g i 0 = h i 0) : g = h := by
  funext i j
  have hg := ag i j
  rw [vertical i, congrFun horizontal j, ← ah i j] at hg
  have cubing : StrictMono (fun x : K => x^3) :=
    Odd.strictMono_pow (R := K) (by decide : Odd 3)
  exact cubing.injective (add_right_cancel hg)

end Grid

/-- A simple zero of the numerator away from the denominator excludes a cube
in the rational function field. The polynomials `r,s` are its proposed cube
root in reduced form. The geometric argument supplies the simple zero. -/
theorem simple_zero_excludes_cube {K : Type*} [Field K] {f q r s : K[X]} {t : K}
    (cop : IsCoprime r s) (zero : f.eval t = 0)
    (denom : q.eval t ≠ 0) (simple : f.derivative.eval t ≠ 0)
    (cube : f*s^3 = q*r^3) : False := by
  have atZero := congrArg (Polynomial.eval t) cube
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, zero, zero_mul] at atZero
  have rz : r.eval t = 0 :=
    (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp
      ((mul_eq_zero.mp atZero.symm).resolve_left denom)
  have sn : s.eval t ≠ 0 := by
    intro sz
    obtain ⟨u, v, huv⟩ := cop
    have atBezout := congrArg (Polynomial.eval t) huv
    simp [rz, sz] at atBezout
  have atDerivative := congrArg (fun p : K[X] => p.derivative.eval t) cube
  simp only [pow_succ, pow_zero, one_mul, Polynomial.derivative_mul,
    Polynomial.eval_add, Polynomial.eval_mul, rz, zero, zero_mul, mul_zero,
    add_zero] at atDerivative
  exact (mul_ne_zero (mul_ne_zero simple sn) (mul_ne_zero sn sn)) (by
    simpa only [mul_assoc] using atDerivative)

/-- Each crossed condition makes one of its arms constant. The same crossed
equation makes the other arm constant when the resulting gap is nonzero
and its parameter base admits no nonconstant map to the gap cubic. -/
theorem constant_arms {A B C D : Prop}
    (cross₁ : A ∨ D) (cross₂ : C ∨ B)
    (fixed₁ : (A ∨ D) → (A ∧ D)) (fixed₂ : (C ∨ B) → (C ∧ B)) :
    A ∧ B ∧ C ∧ D := by
  obtain ⟨a, d⟩ := fixed₁ cross₁
  obtain ⟨c, b⟩ := fixed₂ cross₂
  exact ⟨a, b, c, d⟩

/-- Base roots with both fixed cube shifts, expressed by the two normalized
arms inducing the shifts. -/
def twoShiftRoots (a b : ℚ) : Set ℚ :=
  {x | (∃ y : ℚ, y^3 = x^3+a^3-1) ∧ (∃ z : ℚ, z^3 = x^3+b^3-1)}

/-- The genus-ten two-shift curve and Faltings supply this input. -/
def TwoShiftFiniteness : Prop :=
  ∀ a b, a ≠ 1 → b ≠ 1 → a ≠ b → (twoShiftRoots a b).Finite

/-- Two different first-rectangle vertical arms force finitely many right
rectangles that complete with both left choices. The two crossed cubes
restrict the right horizontal arm; the own and crossed cubes then restrict
the right vertical arm for each remaining horizontal value. -/
theorem finite_right_of_two_left (F : TwoShiftFiniteness)
    {a a' b : ℚ} (ha : a ≠ 1) (ha' : a' ≠ 1) (haa' : a ≠ a') (hb : b ≠ 1)
    {R : Set (ℚ × ℚ)}
    (cross : ∀ p ∈ R, p.2 ∈ twoShiftRoots a a')
    (own_cross : ∀ p ∈ R, p.2 ≠ 1 ∧ b ≠ p.2 ∧ p.1 ∈ twoShiftRoots b p.2) :
    R.Finite := by
  let D : Set ℚ := {d | d ∈ twoShiftRoots a a' ∧ d ≠ 1 ∧ b ≠ d}
  have fD : D.Finite := (F a a' ha ha' haa').subset (fun _ hd => hd.1)
  have fibers (d : ℚ) (hd : d ∈ D) :
      ((twoShiftRoots b d) ×ˢ ({d} : Set ℚ)).Finite :=
    (F b d hb hd.2.1 hd.2.2).prod (Set.finite_singleton d)
  apply (fD.biUnion fibers).subset
  intro p hp
  obtain ⟨hd, hbd, hc⟩ := own_cross p hp
  exact Set.mem_iUnion₂.mpr ⟨p.2, ⟨cross p hp, hd, hbd⟩, hc, rfl⟩

/-- Two homogeneous Bézout identities at a primitive parameter bound the common
content of a base-point-free polynomial parametrization. The identities and their
common nonzero integer constant are obtained from the two affine charts. -/
theorem content_dvd_constant {p q c g : ℤ} {m n : ℕ}
    (cop : IsCoprime p q) (hp : g ∣ c*p^m) (hq : g ∣ c*q^n) : g ∣ c := by
  obtain ⟨a, b, hab⟩ := (show IsCoprime (p^m) (q^n) from cop.pow)
  have eq : a*(c*p^m)+b*(c*q^n) = c := by
    calc
      _ = c*(a*p^m+b*q^n) := by ring
      _ = c := by rw [hab, mul_one]
  rw [← eq]
  exact dvd_add (dvd_mul_of_dvd_right hp a) (dvd_mul_of_dvd_right hq b)

/-- Once a height comparison bounds the parameter by `M^d ≤ C B`, the entire
integer parameter box has size at most linear in `B` for degree at least two. -/
theorem parameter_box_bound {d M C B : ℕ} (degree : 2 ≤ d) (height : M^d ≤ C*B) :
    (2*M+1)^2 ≤ 9*C*B+1 := by
  by_cases z : M = 0
  · simp [z]
  have m : 1 ≤ M := Nat.pos_of_ne_zero z
  calc
    (2*M+1)^2 ≤ (3*M)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 9*M^2 := by ring
    _ ≤ 9*(C*B) := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right m degree).trans height)
    _ ≤ 9*C*B+1 := by rw [mul_assoc]; omega

end OMA.SemiMagicCubes.WholeSquareRectangleProductRigidity

#print axioms OMA.SemiMagicCubes.WholeSquareRectangleProductRigidity.rectangle_product_iff
#print axioms OMA.SemiMagicCubes.WholeSquareRectangleProductRigidity.unique_normalized_completion
#print axioms OMA.SemiMagicCubes.WholeSquareRectangleProductRigidity.simple_zero_excludes_cube
#print axioms OMA.SemiMagicCubes.WholeSquareRectangleProductRigidity.constant_arms
#print axioms OMA.SemiMagicCubes.WholeSquareRectangleProductRigidity.finite_right_of_two_left
#print axioms OMA.SemiMagicCubes.WholeSquareRectangleProductRigidity.content_dvd_constant
#print axioms OMA.SemiMagicCubes.WholeSquareRectangleProductRigidity.parameter_box_bound
