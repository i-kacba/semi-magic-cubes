import WholeSquareAdaptiveLineRadical
import WholeSquareSexticPrivateCredit
import WholeSquareCyclicWeighted

/-! Exact common denominator factors in every transversal of a primitive grid. -/
namespace OMA.SemiMagicCubes.WholeSquareTransversalWidths

open ResearchClaims WholeSquareRunge WholeSquareSingleLineHeight
open WholeSquareAdaptiveLineRadical (rowLine)
open WholeSquarePhysicalScale (rowScale colScale crossGcd)
open WholeSquareSexticPrivateCredit (oppositeFactor privateProduct factor_strip private_scale)
open WholeSquareSexticCrossOverlap (overlap)
open WholeSquareCyclicContent (strip strip_iff scale transProd_factored)
open WholeSquareCanonicalPrimitive (transProd)
open WholeSquareCanonicalFibres (content computed_budget)

def shared {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) := overlap (rowLine hg i)

def sharedProduct {g : Grid ℤ} (hg : SortedRootGrid g) : ℤ :=
  (∏ i, (shared hg i : ℤ)) * ∏ j, (shared (AxialSearch.transpose_grid hg) j : ℤ)

private theorem strip_dvd_factor {g : Grid ℤ} (hg : SortedRootGrid g) {i j k : I}
    (ik : i ≠ k) (jk : j ≠ k) : strip g k ∣ oppositeFactor (rowLine hg i) j := by
  let d := rowScale g i
  let c := Nat.gcd (g j 0).natAbs d
  have keep (l t : I) (lk : l ≠ k) : strip g k ∣ (g l t).natAbs :=
    Int.ofNat_dvd_left.mp ((strip_iff g k _).mp dvd_rfl l t lk)
  have sd : strip g k ∣ d := Nat.dvd_gcd (keep i 0 ik)
    (Nat.dvd_gcd (keep i 1 ik) (keep i 2 ik))
  have sc : strip g k ∣ c := Nat.dvd_gcd (keep j 0 jk) sd
  have dp : 0 < d := by exact_mod_cast (show (0:ℤ) < (d:ℤ) from (rowLine hg i).pos)
  have cd : c ∣ d := Nat.gcd_dvd_right _ _
  have cq : 0 < d / c := Nat.div_pos (Nat.le_of_dvd dp cd) (Nat.pos_of_dvd_of_pos cd dp)
  have w := WholeSquareOneLineHeight.width_gcd (rowLine hg i) j
  change width g (d:ℤ) j = (d:ℤ).natAbs / (g j 0).gcd (d:ℤ) at w
  simp only [Int.gcd, Int.natAbs_natCast] at w
  change width g (d:ℤ) j = d/c at w
  change strip g k ∣ (d:ℤ).toNat / width g (d:ℤ) j
  rw [Int.toNat_natCast,w]
  have factor : d/(d/c) = c := by
    conv_lhs => lhs; rw [← Nat.div_mul_cancel cd]
    exact Nat.mul_div_cancel_left _ cq
  rwa [factor]

/-- On a full row, removing the two opposite strip contents leaves precisely
the gcd of the two translated denominators. -/
theorem row_scale_exact {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (i : I) : (rowScale g i : ℤ) = scale g i * shared hg i := by
  have ds := factor_strip hg (rowLine hg i)
  change ((oppositeFactor (rowLine hg i) (leftCol i):ℤ) ∣ (strip g (rightCol i):ℤ)) ∧
    ((oppositeFactor (rowLine hg i) (rightCol i):ℤ) ∣ (strip g (leftCol i):ℤ)) at ds
  have idx : i ≠ rightCol i ∧ leftCol i ≠ rightCol i ∧ i ≠ leftCol i := by
    fin_cases i <;> decide
  have a := Nat.dvd_antisymm (Int.natCast_dvd.mp ds.1) (strip_dvd_factor hg idx.1 idx.2.1)
  have b := Nat.dvd_antisymm (Int.natCast_dvd.mp ds.2) (strip_dvd_factor hg idx.2.2 idx.2.1.symm)
  have h := private_scale hg prim (rowLine hg i)
  change (oppositeFactor (rowLine hg i) (leftCol i) * oppositeFactor (rowLine hg i) (rightCol i)) *
    shared hg i = ((rowScale g i:ℤ).toNat) at h
  rw [a,b,Int.toNat_natCast] at h
  have eq : scale g i = (strip g (rightCol i):ℤ) * strip g (leftCol i) := by
    fin_cases i <;> first | rfl | exact mul_comm _ _
  rw [eq]
  exact_mod_cast h.symm

def normalized (g : Grid ℤ) (σ : Equiv.Perm I) : ℤ := transProd g σ / (content g : ℤ)^2

private theorem shared_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) : 0 < shared hg i :=
  Nat.gcd_pos_of_pos_left _ (root g _ _ 0).den_pos

/-- The factor left in each cell after its full row and column content is
removed is the gcd of the two primitive roots at their intersection. -/
theorem transversal_exact {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (σ : Equiv.Perm I) : normalized g σ = sharedProduct hg *
      ∏ i, (crossGcd g i (σ i) : ℤ) := by
  let hv := AxialSearch.transpose_grid hg
  have pv : PrimitiveRoots.Primitive (flip g) := fun p hp all => prim p hp (fun i j => all j i)
  let u (i j : I) := ((shared hg i:ℤ) * shared hv j) * crossGcd g i j
  have fac (i j : I) : g i j = (scale g i * scale (flip g) j) * u i j := by
    have h := congrArg (fun n : ℕ => (n:ℤ)) (WholeSquarePhysicalScale.cell_factors hg prim i j)
    simp only [Int.natAbs_of_nonneg (hg.2.1 i j).le,Nat.cast_mul] at h
    have v := row_scale_exact hv pv j
    change (colScale g j : ℤ) = scale (flip g) j * shared hv j at v
    rw [h,row_scale_exact hg prim i,v]
    dsimp only [u]
    ring
  have raw := transProd_factored hg prim fac σ
  have nz := (pow_pos (computed_budget (g:=g) ⟨hg,prim⟩).1 2).ne'
  unfold normalized
  rw [raw,Int.mul_ediv_cancel_left _ nz]
  have perm := Equiv.prod_comp σ (fun j => (shared hv j : ℤ))
  change (∏ i, (shared hv (σ i):ℤ)) = ∏ j, (shared hv j:ℤ) at perm
  unfold transProd sharedProduct
  change u 0 (σ 0) * u 1 (σ 1) * u 2 (σ 2) =
    ((∏ i, (shared hg i:ℤ)) * ∏ j, (shared hv j:ℤ)) * ∏ i, (crossGcd g i (σ i):ℤ)
  rw [←perm]
  simp only [Fin.prod_univ_three, u]
  ring

theorem shared_dvd_all {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (σ : Equiv.Perm I) : sharedProduct hg ∣ normalized g σ := by
  rw [transversal_exact hg prim σ]
  exact dvd_mul_right _ _

/-- Every prescribed matching has one crossing with the cube of its full
overlap product bounded by any prescribed normalized transversal. -/
theorem crossing_for_matching {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (σ τ : Equiv.Perm I) : ∃ i, ((shared hg i : ℤ) * shared (AxialSearch.transpose_grid hg) (σ i))^3
      ≤ normalized g τ := by
  let hv := AxialSearch.transpose_grid hg
  let w (i : I) := (shared hg i:ℤ) * shared hv (σ i)
  have wp (i : I) : 0 < w i := mul_pos (by exact_mod_cast shared_pos hg i)
    (by exact_mod_cast shared_pos hv (σ i))
  have prod : (∏ i, w i) = sharedProduct hg := by
    dsimp only [w, sharedProduct]
    rw [Finset.prod_mul_distrib]
    exact congrArg (fun z : ℤ => (∏ i, (shared hg i:ℤ)) * z)
      (Equiv.prod_comp σ (fun j => (shared hv j:ℤ)))
  obtain ⟨i,_,mi⟩ := Finset.exists_min_image (Finset.univ : Finset I) w Finset.univ_nonempty
  have small : (w i)^3 ≤ ∏ l, w l := by
    rw [Fin.prod_univ_three, pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul (mi 0 (Finset.mem_univ _)) (mi 1 (Finset.mem_univ _))
      (wp i).le (wp 0).le) (mi 2 (Finset.mem_univ _)) (wp i).le ((mul_pos (wp 0) (wp 1)).le)
  have cp (l : I) : 0 < (crossGcd g l (τ l):ℤ) := by
    have h := WholeSquarePhysicalScale.cell_factors hg prim l (τ l)
    have gp := Int.natAbs_pos.mpr (hg.2.1 l (τ l)).ne'
    rw [h] at gp
    exact_mod_cast Nat.pos_of_mul_pos_left gp
  refine ⟨i,small.trans ?_⟩
  rw [prod,transversal_exact hg prim τ]
  have pp := Finset.prod_pos (fun l (_ : l ∈ (Finset.univ : Finset I)) => cp l)
  have sp := Finset.prod_pos (fun l (_ : l ∈ (Finset.univ : Finset I)) => wp l)
  rw [prod] at sp
  exact le_mul_of_one_le_right sp.le (Int.add_one_le_of_lt pp)

#print axioms row_scale_exact
#print axioms transversal_exact
#print axioms shared_dvd_all
#print axioms crossing_for_matching

end OMA.SemiMagicCubes.WholeSquareTransversalWidths
