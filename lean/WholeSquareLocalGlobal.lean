import WholeSquareRectangleQuotients
import WholeSquareQTwoDescent
import WholeSquareShapeQuotientTest

/-! A rational obstruction for every rectangle with product ratio eight.
An explicit marked shape with this obstruction passes every finite set of
local boundary tests. -/
namespace OMA.SemiMagicCubes.WholeSquareLocalGlobal

open WholeSquareShapeQuotients WholeSquareRectangleQuotients WholeSquareProductShape

private theorem not_test_eight : ¬ Test 8 := by
  intro t
  obtain ⟨_,_,u,Y₁,_,hu,m,_⟩ := t
  have m' : Minus 7 (-28/(u-2)) Y₁ := by convert m using 1 <;> norm_num
  have negative : (-28:ℚ)/(u-2)<0 := div_neg_of_neg_of_pos (by decide) (by linarith)
  exact negative.ne (WholeSquareQTwoDescent.minus_only_zero m')

theorem ratio_ne_eight {k v w h : ℚ} (cond : Conditions k v w h)
    {i j s l : Fin 3} (ij : i<j) (sl : s<l) : ratio k v w i j s l ≠ 8 := by
  intro eq
  exact not_test_eight (eq ▸ all_rectangles cond ij sl)

/-- For any positive rational cube rectangle the middle roots cannot have
twice the product of the two opposite extreme roots. -/
theorem taxicab_product_ne_two {a b c e : ℚ} (ha : 0<a) (hab : a<b) (hac : a<c)
    (he : 0<e) (add : a^3+e^3=b^3+c^3) : b*c ≠ 2*(a*e) := by
  intro eq
  have rq : b^3*c^3/(a^3*e^3) = 8 := calc
    _ = (b*c/(a*e))^3 := by rw [div_pow,mul_pow,mul_pow]
    _ = 8 := by rw [eq,mul_div_cancel_right₀ _ (mul_pos ha he).ne']; norm_num
  exact not_test_eight (rq ▸ of_rectangle ha hab hac he add)

/-- The order of quantifiers is fixed: the shape comes first, then any set
of primes, then the common rational scale used in all those completions. -/
theorem finite_tests_without_rational_lift :
    ∃ k v w : ℚ, Ordered k v w ∧ Interior k v w ∧
      (∀ S : Finset Nat.Primes, ∃ h : ℚ, InRange v w h ∧ Local.Passes S k v w h) ∧
      ¬ ∃ h : ℚ, InRange v w h ∧ Boundary k v w h := by
  let k := WholeSquareShapeQuotientTest.Small.k
  let v := WholeSquareShapeQuotientTest.Small.v
  let w := WholeSquareShapeQuotientTest.Small.w
  obtain ⟨ord,inside,_,param⟩ := WholeSquareShapeQuotientTest.Small.marked
  refine ⟨k,v,w,ord,inside,WholeSquareShapeQuotientTest.Small.finite_scales,?_⟩
  rintro ⟨h,range,bd⟩
  exact WholeSquareQTwoDescent.no_lift (h:=h) ⟨ord,inside,range,bd⟩ param

#print axioms ratio_ne_eight
#print axioms taxicab_product_ne_two
#print axioms finite_tests_without_rational_lift
end OMA.SemiMagicCubes.WholeSquareLocalGlobal
