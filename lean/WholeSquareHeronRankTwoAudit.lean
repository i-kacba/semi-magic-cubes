import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators

/-! An integral left inverse for the nine-mark slope matrix, and its application
to rational torsion offsets before sextic normalization. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronRankTwoAudit

open scoped BigOperators

variable {I G H : Type*} [Fintype I] [AddCommGroup G] [AddCommGroup H]

private def weighted (w : I → ℤ) (x : I → G) : G := ∑ i, w i • x i

private def slope (a b : I → ℤ) (u v : G) : I → G :=
  fun i => a i • u + b i • v

private theorem weighted_slope (w a b : I → ℤ) (u v : G) :
    weighted w (slope a b u v) =
      (∑ i, w i * a i) • u + (∑ i, w i * b i) • v := by
  simp only [weighted, slope, smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]

private theorem weighted_sub (a b : I → ℤ) (x : I → G) :
    weighted (fun i => a i - b i) x = weighted a x - weighted b x := by
  simp only [weighted, sub_smul, Finset.sum_sub_distrib]

private theorem weighted_mul (m : ℤ) (a : I → ℤ) (x : I → G) :
    weighted (fun i => m * a i) x = m • weighted a x := by
  simp only [weighted, smul_smul, Finset.smul_sum]

private theorem weighted_single [DecidableEq I] (i : I) (x : I → G) :
    weighted (fun j => if j = i then 1 else 0) x = x i := by
  simp [weighted, ite_smul]

/-- Rows spanning the full integral lattice give a left inverse on every
additive point group, including its torsion points. -/
theorem slope_has_left_inverse {a b p q : I → ℤ}
    (hpa : ∑ i, p i * a i = 1) (hpb : ∑ i, p i * b i = 0)
    (hqa : ∑ i, q i * a i = 0) (hqb : ∑ i, q i * b i = 1) :
    Function.LeftInverse (fun x : I → G => (weighted p x, weighted q x))
      (fun z : G × G => slope a b z.1 z.2) := by
  rintro ⟨u, v⟩
  simp [weighted_slope, hpa, hpb, hqa, hqb]

/-- The full integer relation kernel is the image over any additive point
group. Integrality of the left inverse is essential for this statement. -/
theorem slope_image_iff_integer_relations {a b p q : I → ℤ}
    (hpa : ∑ i, p i * a i = 1) (hpb : ∑ i, p i * b i = 0)
    (hqa : ∑ i, q i * a i = 0) (hqb : ∑ i, q i * b i = 1) (x : I → G) :
    (∃ u v, x = slope a b u v) ↔
      ∀ w : I → ℤ, (∑ i, w i * a i = 0) →
        (∑ i, w i * b i = 0) → weighted w x = 0 := by
  constructor
  · rintro ⟨u, v, rfl⟩ w ha hb
    simp [weighted_slope, ha, hb]
  · classical
    intro relations
    refine ⟨weighted p x, weighted q x, funext fun i => ?_⟩
    let e : I → ℤ := fun j => if j = i then 1 else 0
    let w : I → ℤ := fun j => e j - a i * p j - b i * q j
    have readRow (c : I → ℤ) :
        (∑ j, w j * c j) = c i - a i * (∑ j, p j * c j) -
          b i * (∑ j, q j * c j) := by
      change weighted w c = _
      rw [show w = (fun j => (e j - a i * p j) - b i * q j) from rfl,
        weighted_sub, weighted_sub, weighted_mul, weighted_mul]
      have he : weighted e c = c i := weighted_single i c
      rw [he]
      simp [weighted]
    have ha : ∑ j, w j * a j = 0 := by rw [readRow, hpa, hqa]; simp
    have hb : ∑ j, w j * b j = 0 := by rw [readRow, hpb, hqb]; simp
    have zero := relations w ha hb
    dsimp only [w] at zero
    rw [weighted_sub, weighted_sub, weighted_mul, weighted_mul] at zero
    rw [show e = (fun j => if j = i then 1 else 0) from rfl, weighted_single] at zero
    exact sub_eq_zero.mp (by simpa only [slope, sub_sub] using zero)

omit [Fintype I] in
/-- Lifting a basis of the marked subgroup modulo torsion gives a torsion
offset of the original grid, before choosing any CM stabilizer. -/
theorem slope_torsion_offset (f : G →+ H) (n : ℕ)
    (killed : ∀ t, f t = 0 → n • t = 0)
    (a b : I → ℤ) (x : I → G) (u v : G)
    (reads : ∀ i, f (x i) = slope a b (f u) (f v) i) :
    ∃ t : I → G, (∀ i, n • t i = 0) ∧ x = slope a b u v + t := by
  refine ⟨fun i => x i - slope a b u v i, fun i => killed _ ?_, ?_⟩
  · rw [map_sub, reads i]
    simp [slope]
  · ext i
    change x i = slope a b u v i + (x i - slope a b u v i)
    simp

end OMA.SemiMagicCubes.WholeSquareHeronRankTwoAudit

#print axioms OMA.SemiMagicCubes.WholeSquareHeronRankTwoAudit.slope_has_left_inverse
#print axioms OMA.SemiMagicCubes.WholeSquareHeronRankTwoAudit.slope_image_iff_integer_relations
#print axioms OMA.SemiMagicCubes.WholeSquareHeronRankTwoAudit.slope_torsion_offset
