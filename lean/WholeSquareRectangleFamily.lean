import WholeSquareRectangleProductRigidity
import WholeSquareProjectiveUniform

/-! The two perpendicular extensions over the full rectangle base. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleFamily

open ResearchClaims (Grid)
open WholeSquarePrimitiveFiniteness (candidates)
open WholeSquareProjectiveUniform (normalize normalized normalize_mem normalize_inj)
open WholeSquareRectangleProductRigidity (unique_normalized_completion)

section Scales

variable {K : Type*} [Field K]

/-- A horizontal cube radical simultaneously untwists both given points.
The inverse uses the nonzero first ordinate in the pivot chart. -/
theorem rectangle_untwist {b c d s : K} (hs : s ≠ 0) (h : s^3 = b^3-1) :
    (b/s)^3-(1/s)^3 = 1 ∧
      ((d/s)^3-(c/s)^3 = 1 ↔ d^3+1=b^3+c^3) ∧
      (1/s)⁻¹=s ∧ (b/s)*(1/s)⁻¹=b ∧ (c/s)*(1/s)⁻¹=c ∧ (d/s)*(1/s)⁻¹=d := by
  have hn := pow_ne_zero 3 hs
  have diff (u v : K) : (u/s)^3-(v/s)^3 = 1 ↔ u^3-v^3=s^3 := by
    rw [div_pow,div_pow,← sub_div,div_eq_iff hn,one_mul]
  refine ⟨(diff b 1).2 ?_,(?_),?_⟩
  · simpa only [one_pow] using h.symm
  · rw [diff,h]
    constructor <;> intro e <;> linear_combination e
  · simp [one_div,hs]

/-- Over the two cube radicals, the two extension factors are constant and
the ninth equation retains exactly the two varying scalar coefficients. -/
theorem untwisted_closure {h v s r x y u w z : K} (hs : s^3=h) (hr : r^3=v)
    (hs₀ : s ≠ 0) (hr₀ : r ≠ 0) :
    ((s*y)^3-(s*x)^3=h ∧ (r*w)^3-(r*u)^3=v ∧ z^3=(s*x)^3+(r*u)^3-1) ↔
      (y^3-x^3=1 ∧ w^3-u^3=1 ∧ z^3=h*x^3+v*u^3-1) := by
  have h₀ : h ≠ 0 := hs ▸ pow_ne_zero 3 hs₀
  have v₀ : v ≠ 0 := hr ▸ pow_ne_zero 3 hr₀
  have cancel {c u : K} (hc : c ≠ 0) : c*u=c ↔ u=1 :=
    ⟨fun e => mul_left_cancel₀ hc (e.trans (mul_one c).symm),
      fun e => e.symm ▸ mul_one c⟩
  simp only [mul_pow,hs,hr,← mul_sub,cancel h₀,cancel v₀]

end Scales

/-- Coefficients in the order (constant, h, v, t, z).
The last row is the ninth branch. The first two are the scale radicals. -/
def branchForms : Fin 10 → Fin 5 → ℤ :=
  ![![0,1,0,0,0],![0,0,1,0,0],![1,1,0,0,0],![1,0,1,0,0],![1,1,1,0,0],
    ![0,0,0,1,0],![0,1,0,1,0],![0,0,0,0,1],![0,0,1,0,1],![-1,0,0,1,1]]

theorem private_branch_directions :
    (∀ i, ∃ j : Fin 5, j ≠ 0 ∧ branchForms i j ≠ 0) ∧
    ∀ i j, i ≠ j → ∃ k l,
      branchForms i k*branchForms j l ≠ branchForms i l*branchForms j k := by
  decide +kernel

abbrev Corner := ℚ × ℚ × ℚ

def corner (g : Grid ℤ) : Corner :=
  let q := normalize g
  (q 0 1,q 1 0,q 1 1)

def extensions (g : Grid ℤ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let q := normalize g
  ((q 2 0,q 2 1),(q 0 2,q 1 2))

def cornerFibre (S : Set (Grid ℤ)) (r : Corner) : Set (Grid ℤ) :=
  {g ∈ S | corner g = r}

theorem extension_equations {g : Grid ℤ} (hg : g ∈ candidates) :
    let q := normalize g
    q 2 1^3-q 2 0^3=q 0 1^3-1 ∧ q 1 2^3-q 0 2^3=q 1 0^3-1 ∧
      q 2 2^3=q 2 0^3+q 0 2^3-1 := by
  dsimp only
  have n := normalize_mem hg
  have h := n.1.2.2.2.2
  rw [n.2] at h
  constructor
  · linear_combination h 2 1
  constructor
  · linear_combination h 1 2
  · linear_combination h 2 2

theorem extensions_injOn {S : Set (Grid ℤ)} (hs : S ⊆ candidates) (r : Corner) :
    Set.InjOn extensions (cornerFibre S r) := by
  intro g hg g' hg' h
  have ng := normalize_mem (hs hg.1)
  have ng' := normalize_mem (hs hg'.1)
  have key : corner g = corner g' := hg.2.trans hg'.2.symm
  apply normalize_inj (hs hg.1) (hs hg'.1)
  apply unique_normalized_completion
  · simpa only [ng.2,one_pow] using ng.1.2.2.2.2
  · simpa only [ng'.2,one_pow] using ng'.1.2.2.2.2
  · funext j
    fin_cases j
    · exact ng.2.trans ng'.2.symm
    · exact congrArg Prod.fst key
    · exact congrArg (fun p => p.2.1) h
  · intro i
    fin_cases i
    · exact ng.2.trans ng'.2.symm
    · exact congrArg (fun p => p.2.1) key
    · exact congrArg (fun p => p.1.1) h

/-- The arithmetic point counts may be taken on the two elliptic factors
before imposing the ninth cube. Primitive normalization costs no multiplicity. -/
theorem count_one_corner {S : Set (Grid ℤ)} (hs : S ⊆ candidates) (r : Corner)
    {A B : Set (ℚ × ℚ)} (fa : A.Finite) (fb : B.Finite)
    (cover : ∀ g ∈ cornerFibre S r, extensions g ∈ A ×ˢ B) :
    (cornerFibre S r).Finite ∧ (cornerFibre S r).ncard ≤ A.ncard * B.ncard := by
  have hp := fa.prod fb
  have injective := extensions_injOn hs r
  exact ⟨Set.Finite.of_injOn cover injective hp,
    by simpa only [Set.ncard_prod] using Set.ncard_le_ncard_of_injOn extensions cover injective hp⟩

/-- Any sparsity bound for the projective base image transfers by the uniform
product of the two elliptic point bounds. -/
theorem count_from_corner_catalogue {S : Set (Grid ℤ)} {C : Set Corner} (finite : C.Finite)
    (cover : ∀ g ∈ S, corner g ∈ C)
    (M : ℕ) (bound : ∀ r ∈ C, (cornerFibre S r).Finite ∧ (cornerFibre S r).ncard ≤ M) :
    S.Finite ∧ S.ncard ≤ C.ncard*M := by
  classical
  have sub : S ⊆ ⋃ a ∈ finite.toFinset, cornerFibre S a := by
    intro g hg
    exact Set.mem_iUnion₂.mpr ⟨corner g,finite.mem_toFinset.mpr (cover g hg),hg,rfl⟩
  have f : (⋃ a ∈ finite.toFinset, cornerFibre S a).Finite :=
    finite.toFinset.finite_toSet.biUnion fun a ha => (bound a (finite.mem_toFinset.mp ha)).1
  refine ⟨f.subset sub,(Set.ncard_le_ncard sub f).trans ?_⟩
  calc
    _ ≤ ∑ a ∈ finite.toFinset, (cornerFibre S a).ncard :=
      finite.toFinset.set_ncard_biUnion_le (cornerFibre S)
    _ ≤ ∑ _ ∈ finite.toFinset, M :=
      Finset.sum_le_sum fun a ha => (bound a (finite.mem_toFinset.mp ha)).2
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,← Set.ncard_eq_toFinset_card C finite]

#print axioms rectangle_untwist
#print axioms untwisted_closure
#print axioms private_branch_directions
#print axioms extension_equations
#print axioms extensions_injOn
#print axioms count_one_corner
#print axioms count_from_corner_catalogue

end OMA.SemiMagicCubes.WholeSquareRectangleFamily
