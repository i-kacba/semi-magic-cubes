import WholeSquareFixedCoreFibre

/-! The two-product intermediate curve on the separated fixed-core chart. -/
namespace OMA.SemiMagicCubes.WholeSquareFixedCoreGenusTen

open WholeSquareFixedCoreFibre (colValue poleDen)
open ResearchClaims (Grid)

def IsCube (x : ℚ) : Prop := ∃ r : ℚ, r ^ 3 = x

theorem recover_pair {t x α r : ℚ} (ht : t ≠ 0)
    (product : α ^ 3 = t * x) (root : r ^ 3 = t) :
    (α / r) ^ 3 = x := by
  rw [div_pow, product, root]
  field_simp [ht]

/-- At this specified rational point of the two-product curve, two
Kummer evaluations suffice for a lift to all four radicals. -/
theorem lift_at_point {t x y z α β : ℚ} (ht : t ≠ 0) (hy : y ≠ 0)
    (hf : α ^ 3 = t * x) (hg : β ^ 3 = y * z) :
    (∃ r u s v : ℚ, r^3 = t ∧ u^3 = x ∧ s^3 = y ∧ v^3 = z ∧
       r*u = α ∧ s*v = β) ↔ IsCube t ∧ IsCube y := by
  constructor
  · rintro ⟨r, u, s, v, hr, _, hs, _⟩
    exact ⟨⟨r,hr⟩,⟨s,hs⟩⟩
  · rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
    have rn : r ≠ 0 := by rintro rfl; norm_num at hr; exact ht hr.symm
    have sn : s ≠ 0 := by rintro rfl; norm_num at hs; exact hy hs.symm
    exact ⟨r, α/r, s, β/s, hr, recover_pair ht hf hr, hs, recover_pair hy hg hs,
      by field_simp [rn], by field_simp [sn]⟩

/-- Clearing a cube denominator exhibits the three marks of the
column product as the roots of a cubic polynomial. -/
theorem column_product (M : Grid ℚ) (t : ℚ) (hd : poleDen M t ≠ 0) :
    colValue M t 1 * colValue M t 2 * poleDen M t ^ 3 =
      (M 0 1*t - M 1 1) * (M 0 2*t - M 1 2) * poleDen M t := by
  unfold colValue
  field_simp [hd]

theorem mixed_quotients {α β f g : ℚ} (hf : α^3 = f) (hg : β^3 = g) :
    (α*β)^3 = f*g ∧ (α/β)^3 = f/g := by
  simp [mul_pow, div_pow, hf, hg]

/-- With private zeros in the two pairs and one shared pole per pair,
these are the six inertia generators on the four cube roots. -/
private def inertia : List (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :=
  [(1,0,0,0),(0,1,0,0),(-1,-1,0,0),(0,0,1,0),(0,0,0,1),(0,0,-1,-1)]

private def project (w : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (w.1+w.2.1, w.2.2.1+w.2.2.2)

theorem projected_inertia :
    inertia.map project = [(1,0),(1,0),(1,0),(0,1),(0,1),(0,1)] := by
  decide +kernel

theorem kernel_description (a b c d : ZMod 3) :
    project (a,b,c,d) = 0 ↔ b = -a ∧ d = -c := by
  change (a+b,c+d) = ((0 : ZMod 3),0) ↔ _
  rw [Prod.mk.injEq, add_eq_zero_iff_eq_neg', add_eq_zero_iff_eq_neg']

/-- Riemann--Hurwitz for the six projected inertia groups, followed
by the unramified degree-nine map. Geometry supplies the two equalities. -/
theorem genera_from_ramification (gY gX : ℤ)
    (hY : 2*gY - 2 = 9*(-2) + 6*(9/3)*(3-1))
    (hX : 2*gX - 2 = 9*(2*gY - 2)) : gY = 10 ∧ gX = 82 := by
  omega

end OMA.SemiMagicCubes.WholeSquareFixedCoreGenusTen

open OMA.SemiMagicCubes.WholeSquareFixedCoreGenusTen
#print axioms recover_pair
#print axioms lift_at_point
#print axioms column_product
#print axioms mixed_quotients
#print axioms projected_inertia
#print axioms kernel_description
#print axioms genera_from_ramification
