import WholeSquareTransversalWidths

/-! The mixed root difference and the full transversal bound at the same crossing. -/
namespace OMA.SemiMagicCubes.WholeSquareSelectedCrossing

open ResearchClaims WholeSquareRunge WholeSquareSingleLineHeight
open WholeSquareAdaptiveLineRadical (rowLine)
open WholeSquareOneLineHeight (otherPart other_support parts_product)
open WholeSquareSexticCrossOverlap (overlap mixed crossed_nonsplit_dvd overlap_height)
open WholeSquareSexticPrivateCredit (outer exact_cross_gap)
open WholeSquareTransversalWidths (shared normalized crossing_for_matching row_scale_exact)
open WholeSquareCyclicContent (scale)

noncomputable def nonsplit {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) := otherPart (shared hg i)

theorem nonsplit_sixth {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (i j : I) :
    let D : ℤ := nonsplit hg i
    let E : ℤ := nonsplit (AxialSearch.transpose_grid hg) j
    (D*E)^3 ∣ 3*mixed g i j ∧ (min D E)^6 < 3*g 2 2 := by
  let hv := AxialSearch.transpose_grid hg
  let D := nonsplit hg i
  let E := nonsplit hv j
  have div (n : ℕ) (np : 0 < n) : otherPart n ∣ n :=
    ⟨_,parts_product np⟩
  have pos {f : Grid ℤ} (L : Line f) : 0 < overlap L :=
    Nat.gcd_pos_of_pos_left _ (root f _ _ 0).den_pos
  have dvd := crossed_nonsplit_dvd hg prim (rowLine hg i) (rowLine hv j)
    (div _ (pos _)) (div _ (pos _)) (other_support _) (other_support _)
  have bd := overlap_height hg i j dvd
  change (((D:ℤ)*E)^3 ∣ _) ∧ (min (D:ℤ) E)^6 < _
  refine ⟨dvd,lt_of_le_of_lt ?_ bd⟩
  have dp : 0 ≤ (D:ℤ) := Int.natCast_nonneg _
  have ep : 0 ≤ (E:ℤ) := Int.natCast_nonneg _
  have mp := le_min dp ep
  have m : (min (D:ℤ) E)^2 ≤ (D:ℤ)*E := by
    rw [sq]
    exact mul_le_mul (min_le_left ..) (min_le_right ..) mp dp
  calc
    (min (D:ℤ) E)^6 = ((min (D:ℤ) E)^2)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) m 3

def remaining {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) : ℤ :=
  outer (rowLine hg i) * outer (rowLine (AxialSearch.transpose_grid hg) j) *
    (scale g i * scale (fun a b => g b a) j)^3

/-- One pair of indices carries all three estimates, including the complete
split powers in the two gcds of widths. -/
theorem one_crossing {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (σ τ : Equiv.Perm I) : ∃ i,
    let j := σ i
    let hv := AxialSearch.transpose_grid hg
    let D : ℤ := nonsplit hg i
    let E : ℤ := nonsplit hv j
    ((shared hg i:ℤ)*shared hv j)^3 ≤ normalized g τ ∧
    (D*E)^3 ∣ 3*mixed g i j ∧ (min D E)^6 < 3*g 2 2 ∧
    g 2 2^4 < remaining hg i j * normalized g τ := by
  let hv := AxialSearch.transpose_grid hg
  obtain ⟨i,cap⟩ := crossing_for_matching hg prim σ τ
  let j := σ i
  have pv : PrimitiveRoots.Primitive (fun a b => g b a) := fun p hp all => prim p hp (fun a b => all b a)
  obtain ⟨dvd,six⟩ := nonsplit_sixth hg prim i j
  refine ⟨i,cap,dvd,six,?_⟩
  let L := rowLine hg i
  let T := rowLine hv j
  have big := exact_cross_gap hg prim L T
  have h : L.d = scale g i * shared hg i := row_scale_exact hg prim i
  have v : T.d = scale (fun a b => g b a) j * shared hv j := row_scale_exact hv pv j
  have eq : outer L * outer T * (L.d * T.d)^3 =
      remaining hg i j * ((shared hg i:ℤ)*shared hv j)^3 := by
    rw [h,v]
    change outer L * outer T * _ = (outer L * outer T * _) * _
    ring
  rw [eq] at big
  have nn : 0 ≤ remaining hg i j := (pos_of_mul_pos_left
    ((pow_pos (hg.2.1 2 2) 4).trans big)
    (pow_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) 3)).le
  exact big.trans_le (mul_le_mul_of_nonneg_left cap nn)

#print axioms nonsplit_sixth
#print axioms one_crossing

end OMA.SemiMagicCubes.WholeSquareSelectedCrossing
