import WholeSquareDeterminantLattices
import WholeSquareRectangleCofactorCover
import WholeSquareUncreditedGapNormBudget

/-! The common factors of all nine Desnanot–Jacobi differences,
and their relation to the paid determinant profile. -/
namespace OMA.SemiMagicCubes.WholeSquareAdjugateCofactorBudget

open ResearchClaims
open WholeSquareFaceNormCofactor (cof cof_cof diag anti)
open WholeSquareCubicSlopeDet (next prev next_zero next_one next_two prev_zero prev_one prev_two)
open scoped BigOperators

private abbrev I := Fin 3

theorem cof_is_adjugate_transpose {R : Type} [CommRing R] (g : Grid R) :
    Matrix.of (cof g) = Matrix.transpose (Matrix.of g).adjugate := by
  rw [Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cof,diag,anti,Matrix.transpose_apply] <;> ring

theorem cof_det {R : Type} [CommRing R] (g : Grid R) :
    (Matrix.of (cof g)).det = (Matrix.of g).det^2 := by
  rw [cof_is_adjugate_transpose, Matrix.det_transpose, Matrix.det_adjugate]
  rfl

/-- The double-cofactor equations and the determinant square exhaust the
polynomial adjugate equations when the proposed root determinant is nonzero. -/
theorem recover_cof {g b : Grid ℤ} {D : ℤ} (dn : D ≠ 0)
    (dj : ∀ i j, cof b i j = D*g i j) (det : (Matrix.of b).det=D^2) :
    b = cof g := by
  funext i j
  have h := cof_cof b i j
  rw [det] at h
  have f : cof (cof b) i j = D^2 * cof g i j := by
    change cof b (next i) (next j)*cof b (prev i) (prev j) -
      cof b (next i) (prev j)*cof b (prev i) (next j) = _
    rw [dj, dj, dj, dj, cof, diag, anti]
    ring
  exact mul_left_cancel₀ (pow_ne_zero _ dn) (h.symm.trans f)

def monomialGcd (g : Grid ℤ) (i j : I) : ℤ :=
  Int.gcd (diag (cof g) i j) (anti (cof g) i j)

theorem monomial_gcd_dvd (g : Grid ℤ) (i j : I) :
    monomialGcd g i j ∣ (Matrix.of g).det*g i j := by
  rw [←cof_cof]
  exact dvd_sub (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)

theorem monomial_gcd_product_dvd (g : Grid ℤ) :
    (∏ i : I, ∏ j : I, monomialGcd g i j) ∣ (Matrix.of g).det^9 * ∏ i : I, ∏ j : I, g i j := by
  have h : (∏ i : I, ∏ j : I, monomialGcd g i j) ∣
      ∏ i : I, ∏ j : I, (Matrix.of g).det*g i j := by
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ =>
      Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => monomial_gcd_dvd g i j))
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ←pow_mul, show 3*3=9 by decide] using h

def reducedDifference (g : Grid ℤ) (i j : I) : ℤ :=
  ((Matrix.of g).det*g i j) / monomialGcd g i j

theorem exact_reduced_difference (g : Grid ℤ) (i j : I) :
    monomialGcd g i j * reducedDifference g i j = (Matrix.of g).det*g i j :=
  Int.mul_ediv_cancel' (monomial_gcd_dvd g i j)

theorem reduced_product (g : Grid ℤ) :
    (∏ i : I, ∏ j : I, monomialGcd g i j) * (∏ i : I, ∏ j : I, reducedDifference g i j) =
      (Matrix.of g).det^9 * ∏ i : I, ∏ j : I, g i j := by
  simp only [←Finset.prod_mul_distrib, exact_reduced_difference]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ←pow_mul, show 3*3=9 by decide]

private theorem next_next (i : I) : next (next i) = prev i := by fin_cases i <;> rfl
private theorem prev_prev (i : I) : prev (prev i) = next i := by fin_cases i <;> rfl
private theorem next_prev (i : I) : next (prev i) = i := by fin_cases i <;> rfl
private theorem prev_next (i : I) : prev (next i) = i := by fin_cases i <;> rfl

/-- Two cofactor entries on the same row can share depth beyond the
determinant only if both complementary roots in the omitted column do. -/
theorem row_overlap_dvd (g : Grid ℤ) (i j : I) :
    (Int.gcd (cof g i (next j)) (cof g i (prev j)) : ℤ) ∣
      ((Matrix.of g).det.natAbs : ℤ) *
        (Int.gcd (g (next i) j) (g (prev i) j) : ℤ) := by
  let F : ℤ := Int.gcd (cof g i (next j)) (cof g i (prev j))
  have n : F ∣ (Matrix.of g).det*g (next i) j := by
    rw [←cof_cof, cof, diag, anti, next_next, prev_next]
    exact dvd_sub ((Int.gcd_dvd_right _ _).mul_left _) ((Int.gcd_dvd_left _ _).mul_left _)
  have p : F ∣ (Matrix.of g).det*g (prev i) j := by
    rw [←cof_cof, cof, diag, anti, next_prev, prev_prev]
    exact dvd_sub ((Int.gcd_dvd_left _ _).mul_right _) ((Int.gcd_dvd_right _ _).mul_right _)
  simpa only [Int.gcd_mul_left, Nat.cast_mul] using Int.dvd_coe_gcd n p

/-- At a prime avoiding the determinant and all roots the marked
cofactors form a partial matching. -/
theorem unit_row_matching {g : Grid ℤ} {p : ℕ} (hp : p.Prime)
    (hd : ¬ (p:ℤ) ∣ (Matrix.of g).det) (hr : ∀ i j, ¬ (p:ℤ) ∣ g i j)
    (i j : I) :
    ¬ ((p:ℤ) ∣ cof g i (next j) ∧ (p:ℤ) ∣ cof g i (prev j)) := by
  rintro ⟨h₁,h₂⟩
  have h := (Int.dvd_coe_gcd h₁ h₂).trans (row_overlap_dvd g i j)
  have hD : ¬ (p:ℤ) ∣ ((Matrix.of g).det.natAbs : ℤ) := by
    intro h
    apply hd
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_mul hD
    (fun d => hr _ _ (d.trans (Int.gcd_dvd_left _ _))) h

theorem unit_col_matching {g : Grid ℤ} {p : ℕ} (hp : p.Prime)
    (hd : ¬ (p:ℤ) ∣ (Matrix.of g).det) (hr : ∀ i j, ¬ (p:ℤ) ∣ g i j)
    (i j : I) :
    ¬ ((p:ℤ) ∣ cof g (next i) j ∧ (p:ℤ) ∣ cof g (prev i) j) := by
  let t := SixGaps.transpose g
  have dt : (Matrix.of t).det = (Matrix.of g).det := Matrix.det_transpose _
  have ct (a b : I) : cof t a b = cof g b a := by
    simp only [t, SixGaps.transpose, cof, diag, anti]
    ring
  simpa only [ct] using unit_row_matching (g := t) hp (dt.symm ▸ hd) (fun a b => hr b a) j i

noncomputable def transversalGcd (g : Grid ℤ) : ℕ := by
  classical
  exact Finset.univ.gcd (fun σ : Equiv.Perm I => (∏ i : I, cof g (σ i) i).natAbs)

theorem transversal_gcd_dvd (g : Grid ℤ) :
    (transversalGcd g : ℤ) ∣ (Matrix.of g).det^2 := by
  classical
  rw [←cof_det, Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  exact dvd_mul_of_dvd_right
    (Int.natCast_dvd.mpr (Finset.gcd_dvd (b := σ) (Finset.mem_univ _))) _

/-- The exact numerator and the retained part of the denominator have
disjoint support, including after any eligible deletion. -/
theorem unused_coprime_retained {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : WholeSquareTwoAgreementResidual.Eligible g S) :
    IsCoprime (WholeSquareDoubleLineCofactorAspect.afterInert g S)
      (WholeSquareDeterminantPaid.unused g) := by
  let Δ := SixGaps.gapProduct g
  let T := WholeSquarePhasePartition.determinantProduct g
  have hp : 0 < Int.gcd Δ T := Int.gcd_pos_of_ne_zero_left _ (ResidualGapProduct.gapProduct_pos hg).ne'
  have cop : IsCoprime (Δ / (Int.gcd Δ T : ℤ)) (T / (Int.gcd Δ T : ℤ)) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hp)
  have dv : WholeSquareDoubleLineCofactorAspect.afterInert g S ∣ Δ / (Int.gcd Δ T : ℤ) := by
    have eq := WholeSquareDeterminantPaid.divisor_factor hg hs
    change _ * (Int.gcd Δ T : ℤ) * _ = Δ at eq
    have q := congrArg (fun x : ℤ => x / (Int.gcd Δ T : ℤ)) eq
    change (_ * (Int.gcd Δ T : ℤ) * _) / (Int.gcd Δ T : ℤ) = _ at q
    rw [mul_right_comm, Int.mul_ediv_cancel _ (by exact_mod_cast hp.ne')] at q
    exact q ▸ dvd_mul_right _ _
  obtain ⟨a,b,h⟩ := cop
  obtain ⟨u,hu⟩ := dv
  refine ⟨a*u,b,?_⟩
  rw [hu] at h
  change a*u*WholeSquareDoubleLineCofactorAspect.afterInert g S+b*(T / (Int.gcd Δ T : ℤ)) = 1
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

open WholeSquareRectangleCofactorCover (covered uncovered factor)
open WholeSquareDeterminantPaid (discarded unused ratio_product)

/-- In the exact cofactor quotient the normalized DJ differences must
all come from the same signed cofactor matrix. -/
theorem full_ratio_budget {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : WholeSquareTwoAgreementResidual.Eligible g S) :
    (covered g S*uncovered g S)^9*(WholeSquareMixedMinor.minor g)^9*(discarded g S)^9 *
      ((∏ i : I, ∏ j : I, monomialGcd g i j)*(∏ i : I, ∏ j : I, reducedDifference g i j)) =
      (SixGaps.gapProduct g*unused g)^9*(∏ i : I, ∏ j : I, g i j) := by
  rw [factor, reduced_product]
  have h := congrArg (·^9) (ratio_product hg hs)
  simp only [WholeSquarePhasePartition.determinantProduct, mul_pow] at h ⊢
  linear_combination (∏ i : I, ∏ j : I, g i j)*h

section OffGap

open WholeSquareMixedMinor (minor)

private def replaceFirst {R : Type} (g : Grid R) (v : I → R) : Grid R :=
  fun i j => if i=0 then v j else g i j

/-- A change of the first row is affine in the two determinants. -/
theorem first_row_update {R : Type} [CommRing R] (g : Grid R) (v : I → R) (t : R) :
    let b := replaceFirst g (fun j => g 0 j+t*v j)
    (Matrix.of b).det = (Matrix.of g).det+t*(Matrix.of (replaceFirst g v)).det ∧
    minor b = minor g+t*(minor (replaceFirst g v)-minor (replaceFirst g 0)) := by
  dsimp only
  constructor
  · simp [Matrix.det_fin_three, replaceFirst]
    ring
  · simp [minor, WholeSquareMixedMinor.m, replaceFirst,
      show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
      show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
    ring

private def detSeed : Grid (ZMod 11) := ![![1,9,6],![7,5,2],![9,3,4]]
private def mixedSeed : Grid (ZMod 17) := ![![1,7,2],![8,13,15],![7,11,3]]

theorem off_gap_det_seed :
    (∀ i j : I, detSeed i j ≠ 0 ∧ detSeed i j^3=(1:ZMod 11)+i.val+(![0,2,6]:I→ZMod 11) j) ∧
    (∀ i j : I, cof detSeed i j ≠ 0) ∧
    (Matrix.of detSeed).det=0 ∧ minor detSeed ≠ 0 ∧
    (Matrix.of (replaceFirst detSeed (fun j => (3*(detSeed 0 j)^2)⁻¹))).det ≠ 0 := by
  simp only [Matrix.det_fin_three, Matrix.of_apply]
  decide +kernel

theorem off_gap_mixed_seed :
    (∀ i j : I, mixedSeed i j ≠ 0 ∧ mixedSeed i j^3=(1:ZMod 17)+i.val+(![0,2,7]:I→ZMod 17) j) ∧
    (∀ i j : I, cof mixedSeed i j ≠ 0) ∧
    minor mixedSeed=0 ∧ (Matrix.of mixedSeed).det ≠ 0 ∧
    minor (replaceFirst mixedSeed (fun j => (3*(mixedSeed 0 j)^2)⁻¹)) -
      minor (replaceFirst mixedSeed 0) ≠ 0 := by
  simp only [Matrix.det_fin_three, Matrix.of_apply]
  decide +kernel

end OffGap

section Affine

open WholeSquareUncreditedGapNorm (step colAffine rowAffine colAffineProduct rowAffineProduct
  colAffine_pos)
open SixGapSharpness (indexPair)

def affineProduct (g : Grid ℤ) := colAffineProduct g * rowAffineProduct g

@[local simp] private theorem pair_zero : indexPair 0 = (0,1) := rfl
@[local simp] private theorem pair_one : indexPair 1 = (0,2) := rfl
@[local simp] private theorem pair_two : indexPair 2 = (1,2) := rfl

theorem affine_product_cap {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < affineProduct g ∧ affineProduct g ≤ g 2 2 ^ 12 := by
  let Z := g 2 2
  have largest {f : Grid ℤ} (hf : SortedRootGrid f) (i j : I) : f i j ≤ f 2 2 :=
    ((hf.2.2.1 i).monotone (by omega)).trans ((hf.2.2.2.1 2).monotone (by omega))
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) :
      0 < colAffineProduct f ∧ colAffineProduct f ≤ f 2 2 ^ 6 := by
    have pos := colAffine_pos hf
    refine ⟨Finset.prod_pos (fun i _ => pos i),?_⟩
    have bound (j : I) : colAffine f j ≤ f 2 2^2 := by
      have sp (r k : I) : 0 ≤ step f r k := by
        unfold step
        exact sub_nonneg.mpr (hf.2.2.2.1 k (WholeSquareUncreditedGapNorm.pair_order r)).le
      have le (r k : I) : step f r k ≤ f 2 2 := by
        unfold step
        linarith only [hf.2.1 (indexPair r).1 k, largest hf (indexPair r).2 k]
      unfold colAffine
      have x := mul_le_mul (le 0 (indexPair j).1) (le 2 (indexPair j).2)
        (sp 2 (indexPair j).2) (hf.2.1 2 2).le
      have y := mul_nonneg (sp 0 (indexPair j).2) (sp 2 (indexPair j).1)
      nlinarith only [x,y]
    calc
      colAffineProduct f ≤ ∏ _j : I, f 2 2 ^ 2 :=
        Finset.prod_le_prod (fun j _ => (pos j).le) (fun j _ => bound j)
      _ = _ := by simp [←pow_mul]
  have a := axis hg
  have b := axis (f := SixGaps.transpose g) (AxialSearch.transpose_grid hg)
  change 0 < colAffineProduct (SixGaps.transpose g) ∧
    colAffineProduct (SixGaps.transpose g) ≤ Z^6 at b
  refine ⟨mul_pos a.1 b.1,?_⟩
  change colAffineProduct g * colAffineProduct (SixGaps.transpose g) ≤ Z^12
  calc
    _ ≤ Z^6 * Z^6 := mul_le_mul a.2 b.2 b.1.le (by positivity)
    _ = _ := by ring

private theorem affine_steps {g : Grid ℤ} {t : ℤ} (r j : I)
    (a : t ∣ step g r (indexPair j).1) (b : t ∣ step g r (indexPair j).2) :
    t ∣ colAffine g j := by
  fin_cases r
  · exact dvd_sub (a.mul_right _) (b.mul_right _)
  · have eq : colAffine g j =
        step g 1 (indexPair j).1 * step g 2 (indexPair j).2 -
        step g 1 (indexPair j).2 * step g 2 (indexPair j).1 := by
      simp only [colAffine, step, pair_zero, pair_one, pair_two]
      ring
    rw [eq]
    exact dvd_sub (a.mul_right _) (b.mul_right _)
  · exact dvd_sub (b.mul_left _) (a.mul_left _)

theorem double_line_affine {g : Grid ℤ} {t : ℤ} (u : I)
    (scaled : ∀ i j : I, j≠u → t ∣ g i j)
    (flat : ∀ i k : I, t^3 ∣ g i u-g k u) :
    t^13 ∣ affineProduct g := by
  let e (j : I) : ℕ := if j=u then 3 else 1
  have st (r j : I) : t^(e j) ∣ step g r j := by
    by_cases h : j=u
    · subst j
      simpa only [e, if_pos rfl, step] using flat (indexPair r).2 (indexPair r).1
    · simp only [e, if_neg h, pow_one, step]
      exact dvd_sub (scaled _ _ h) (scaled _ _ h)
  have cs (j : I) : t^(e (indexPair j).1 + e (indexPair j).2) ∣ colAffine g j := by
    rw [pow_add]
    exact dvd_sub (mul_dvd_mul (st 0 _) (st 2 _))
      (by simpa only [mul_comm (step g 2 (indexPair j).1) (step g 0 (indexPair j).2)] using
        mul_dvd_mul (st 2 (indexPair j).1) (st 0 (indexPair j).2))
  have c : t^10 ∣ colAffineProduct g := by
    unfold colAffineProduct
    rw [Fin.prod_univ_three]
    have d := mul_dvd_mul (mul_dvd_mul (cs 0) (cs 1)) (cs 2)
    rw [←pow_add, ←pow_add] at d
    fin_cases u <;> exact d
  have rs (j : I) : t ∣ rowAffine g j := by
    have h {a b : I} (a' : a≠u) (b' : b≠u) (i : I) : t ∣ g i b-g i a :=
      dvd_sub (scaled _ _ b') (scaled _ _ a')
    fin_cases u
    · exact affine_steps (g := SixGaps.transpose g) 2 j (h (by decide) (by decide) _) (h (by decide) (by decide) _)
    · exact affine_steps (g := SixGaps.transpose g) 1 j (h (by decide) (by decide) _) (h (by decide) (by decide) _)
    · exact affine_steps (g := SixGaps.transpose g) 0 j (h (by decide) (by decide) _) (h (by decide) (by decide) _)
  have r : t^3 ∣ rowAffineProduct g := by
    rw [rowAffineProduct, Fin.prod_univ_three, pow_succ, pow_two]
    exact mul_dvd_mul (mul_dvd_mul (rs 0) (rs 1)) (rs 2)
  rw [affineProduct, show 13=10+3 by decide, pow_add]
  exact mul_dvd_mul c r

private theorem row_affine_parallel {g : Grid ℤ} {t : ℤ} (r : I) (ratio : ℤ)
    (parallel : ∀ j : I, t ∣ g (indexPair r).2 j-ratio*g (indexPair r).1 j) :
    t ∣ rowAffine g r := by
  let a := (indexPair r).1
  let b := (indexPair r).2
  let z (j : I) := g b j - ratio*g a j
  have eq : rowAffine g r =
      (g a 1-g a 0)*(z 2-z 1)-(g a 2-g a 1)*(z 1-z 0) := by
    simp only [rowAffine,colAffine,step,pair_zero,pair_two,SixGaps.transpose,z,a,b]
    ring
  rw [eq]
  exact dvd_sub ((dvd_sub (parallel 2) (parallel 1)).mul_left _)
    ((dvd_sub (parallel 1) (parallel 0)).mul_left _)

theorem proportional_pair_affine {g : Grid ℤ} {t : ℤ} (r : I) (ratio : ℤ)
    (parallel : ∀ j : I, t ∣ g (indexPair r).2 j-ratio*g (indexPair r).1 j) :
    t ∣ affineProduct g := by
  apply (row_affine_parallel r ratio parallel).trans
  exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ r)).trans (dvd_mul_left _ _)

theorem equal_pair_affine {g : Grid ℤ} {t : ℤ} (r : I) (same : ∀ j : I, t ∣ step g r j) :
    t^4 ∣ affineProduct g := by
  have cs (j : I) : t ∣ colAffine g j := affine_steps r j (same _) (same _)
  have c : t^3 ∣ colAffineProduct g := by
    rw [colAffineProduct, Fin.prod_univ_three, pow_succ, pow_two]
    exact mul_dvd_mul (mul_dvd_mul (cs 0) (cs 1)) (cs 2)
  have r' := row_affine_parallel (g:=g) r 1 (by simpa only [one_mul, step] using same)
  have r'' : t ∣ rowAffineProduct g := r'.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))
  rw [affineProduct, pow_succ]
  exact mul_dvd_mul c r''

theorem two_steps_affine {g : Grid ℤ} {t : ℤ} (r j : I)
    (a : t ∣ step g r (indexPair j).1) (b : t ∣ step g r (indexPair j).2) :
    t ∣ affineProduct g :=
  (affine_steps r j a b).trans ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans (dvd_mul_right _ _))

theorem affine_product_transpose (g : Grid ℤ) :
    affineProduct (SixGaps.transpose g) = affineProduct g := by
  change colAffineProduct (SixGaps.transpose g) * colAffineProduct g =
    colAffineProduct g * colAffineProduct (SixGaps.transpose g)
  exact mul_comm _ _

end Affine

namespace Profile

open WholeSquareRectangleCofactorCover.Profile

private def doubleColumns (unit j : I) : ℕ := if j = unit then 2 else 1
private def stripe (omitted i : I) : ℕ := if i = omitted then 1 else 0
private def point (a b i j : I) : ℕ := if i=a ∧ j=b then 1 else 0

def commonDepth (m : Grid ℕ) (i j : I) : ℕ :=
  min (m (next i) (next j)+m (prev i) (prev j))
      (m (next i) (prev j)+m (prev i) (next j))

def consistentDJ (m roots : Grid ℕ) (det : ℕ) : Prop :=
  ∀ i j : I,
    let a := m (next i) (next j)+m (prev i) (prev j)
    let b := m (next i) (prev j)+m (prev i) (next j)
    min a b ≤ det+roots i j ∧ (a≠b → min a b=det+roots i j)

theorem local_depths :
    (∀ u : I, consistentDJ (fun _ j => doubleColumns u j)
         (fun _ j => if j=u then 0 else 1) 2 ∧
      consistentDJ (fun i _ => doubleColumns u i)
         (fun i _ => if i=u then 0 else 1) 2) ∧
    (∀ u : I, consistentDJ (fun i _ => stripe u i) (fun _ _ => 0) 1 ∧
      consistentDJ (fun _ j => stripe u j) (fun _ _ => 0) 1) ∧
    (∀ a b : I, consistentDJ (point a b) (fun _ _ => 0) 0 ∧
      consistentDJ (fun _ _ => 0) (point a b) 0) ∧
    consistentDJ (fun _ _ => 0) (fun _ _ => 0) 1 := by
  unfold consistentDJ
  decide +kernel

private def mass (F : Grid ℕ → ℕ) : ℚ :=
  line * ∑ u : I, ((F (fun _ j => doubleColumns u j) : ℚ)+F (fun i _ => doubleColumns u i)) +
  (digit+equalPhase) * ∑ u : I, ((F (fun _ j => stripe u j) : ℚ)+F (fun i _ => stripe u i)) +
  (2*repeatedPhase/3) * ∑ a : I, ∑ b : I, (F (point a b) : ℚ)

private def minEntries (m : Grid ℕ) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (I × I)).Nonempty)
    (fun x => m x.1 x.2)

/-- The signed difference inputs have the same size, with a proper
accounting of their common factors, on all nine DJ equations. -/
theorem all_places :
    (∀ i j : I, mass (fun m => m i j) = 2 ∧
      mass (fun m => commonDepth m i j) = 29/10 ∧
      4-mass (fun m => commonDepth m i j) =
        2*(digit+equalPhase)+(3-determinant)+(1-4*line)) ∧
    mass minEntries = 21/25 ∧
    2*mass minEntries ≤ 3 ∧ mass minEntries ≤ 2 ∧
    9* (29/10:ℚ) = 261/10 ∧ 9*(4-29/10:ℚ) = 99/10 ∧
    retained-numerator = 157/25 ∧ coveredPart-numerator = 43/10 := by
  decide +kernel

/-- At each marked line every determinant monomial pays the same
weight. A point mark has an avoiding transversal. -/
theorem transversal_depths :
    (∀ σ : Equiv.Perm I, ∀ u : I,
      (∑ i : I, doubleColumns u (σ i)) = 4 ∧
      (∑ i : I, doubleColumns u i) = 4 ∧
      (∑ i : I, stripe u (σ i)) = 1 ∧
      (∑ i : I, stripe u i) = 1) ∧
    (∀ a b : I, ∃ σ : Equiv.Perm I, (∑ i : I, point a b i (σ i)) = 0) := by
  constructor
  · intro σ u
    rw [Equiv.sum_comp σ (doubleColumns u), Equiv.sum_comp σ (stripe u)]
    fin_cases u <;> decide +kernel
  · intro a b
    refine ⟨if a=b then Equiv.swap a (next a) else 1, ?_⟩
    fin_cases a <;> fin_cases b <;> decide +kernel

theorem total_determinant_contents :
    6*(4*line+digit+equalPhase) = 87/20 ∧
    6-87/20 = 6*(digit+equalPhase)+2*(3-determinant) ∧
    3-2*(21/25:ℚ) = 6*(digit+equalPhase)+(3-determinant) ∧
    2-(21/25:ℚ) = 6*(line+digit)+(2-mixed) := by
  decide +kernel

theorem affine_overload :
    6*(13*line+4*digit+equalPhase) = 1281/100 ∧
    12 < 6*(13*line+4*digit) := by
  decide +kernel

/-- A degree-level necessary condition on all remaining prime contributions.
The five modeled families may be distributed unevenly on either axis. -/
theorem missing_mass {L I A B F gap step mn det aff : ℚ}
    (g : 12*L+I+A+B+F+gap=18)
    (s : 18*L+3*I+A+step=18)
    (m : 12*L+3*I+B+3*F+mn=18)
    (d : 2*L+I+F+det≤3) (a : 13*L+4*I+F+aff≤12) :
    6+9*I+8*det+14*aff ≤ 11*(step+mn-gap) := by
  linarith only [g,s,m,d,a]

theorem five_families_impossible {L I A B F : ℚ} (i0 : 0 ≤ I)
    (g : 12*L+I+A+B+F=18) (s : 18*L+3*I+A=18) (m : 12*L+3*I+B+3*F=18)
    (d : 2*L+I+F≤3) (a : 13*L+4*I+F≤12) : False := by
  have h := missing_mass (gap:=0) (step:=0) (mn:=0) (det:=0) (aff:=0)
    (by simpa using g) (by simpa using s) (by simpa using m) (by simpa using d) (by simpa using a)
  linarith only [h,i0]

end Profile

#print axioms cof_is_adjugate_transpose
#print axioms cof_det
#print axioms recover_cof
#print axioms monomialGcd
#print axioms monomial_gcd_dvd
#print axioms monomial_gcd_product_dvd
#print axioms reducedDifference
#print axioms exact_reduced_difference
#print axioms reduced_product
#print axioms next_next
#print axioms prev_prev
#print axioms next_prev
#print axioms prev_next
#print axioms row_overlap_dvd
#print axioms unit_row_matching
#print axioms unit_col_matching
#print axioms transversalGcd
#print axioms transversal_gcd_dvd
#print axioms unused_coprime_retained
#print axioms full_ratio_budget
#print axioms replaceFirst
#print axioms first_row_update
#print axioms detSeed
#print axioms mixedSeed
#print axioms off_gap_det_seed
#print axioms off_gap_mixed_seed
#print axioms affineProduct
#print axioms pair_zero
#print axioms pair_one
#print axioms pair_two
#print axioms affine_product_cap
#print axioms affine_steps
#print axioms double_line_affine
#print axioms row_affine_parallel
#print axioms proportional_pair_affine
#print axioms equal_pair_affine
#print axioms two_steps_affine
#print axioms affine_product_transpose
#print axioms Profile.doubleColumns
#print axioms Profile.stripe
#print axioms Profile.point
#print axioms Profile.commonDepth
#print axioms Profile.consistentDJ
#print axioms Profile.local_depths
#print axioms Profile.mass
#print axioms Profile.minEntries
#print axioms Profile.all_places
#print axioms Profile.transversal_depths
#print axioms Profile.total_determinant_contents
#print axioms Profile.affine_overload
#print axioms Profile.missing_mass
#print axioms Profile.five_families_impossible

end OMA.SemiMagicCubes.WholeSquareAdjugateCofactorBudget
