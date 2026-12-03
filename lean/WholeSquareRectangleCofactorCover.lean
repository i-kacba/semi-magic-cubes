import WholeSquareCrossNormHeight
import WholeSquareCrossNormRectangle
import WholeSquareCrossNormSparse
import WholeSquareDeterminantPaid

/-! Reciprocal bounds for parallel norm blocks and their coverage of the
after-inert cofactor. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleCofactorCover

open ResearchClaims
open SixGapSharpness (indexPair)
open WholeSquareCrossNormCoupling (Q X)
open WholeSquareCrossNormHeight (boxMinor)
open WholeSquareDoubleLineCofactorAspect (afterInert)
open WholeSquareTwoAgreementResidual (Eligible)
open WholeSquarePhasePartition (determinantProduct)
open scoped BigOperators

private theorem one_side {a b c d G F : ℤ}
    (pa : 0 < a) (pc : 0 < c) (ab : a < b) (cd : c < d)
    (bd : b ≤ d) (balance : a^3+d^3=b^3+c^3)
    (gp : 0 < G)
    (ga : G ∣ Q a b) (gc : G ∣ Q c d)
    (fa : F ∣ Q a c) (fb : F ∣ Q b d) :
    G*F ≤ 6*d*(b^3-a^3) := by
  have pb := pa.trans ab
  have pd := pc.trans cd
  have norm_bound {x y : ℤ} (xp : 0 < x) (xy : x < y) (dvd : G ∣ Q x y) :
      G*(y-x) ≤ y^3-x^3 := by
    have yp := xp.trans xy
    have qp : 0 < Q x y := by unfold Q; positivity
    have le := Int.le_of_dvd qp dvd
    calc
      _ ≤ Q x y * (y-x) := mul_le_mul_of_nonneg_right le (sub_pos.mpr xy).le
      _ = _ := by unfold Q; ring
  have h₁ := norm_bound pa ab ga
  have h₂ := norm_bound pc cd gc
  have hdvd := dvd_sub fb fa
  have hdif : 0 < Q b d - Q a c := by
    unfold Q
    nlinarith only [mul_pos (sub_pos.mpr ab) (show 0 < b+a+d by positivity),
      mul_pos (sub_pos.mpr cd) (show 0 < d+c+a by positivity)]
  have diff_le : Q b d-Q a c ≤ 3*d*((b-a)+(d-c)) := by
    have h₃ : b+a+d ≤ 3*d := by linarith
    have h₄ : d+c+a ≤ 3*d := by linarith
    unfold Q
    nlinarith only [mul_le_mul_of_nonneg_right h₃ (sub_pos.mpr ab).le,
      mul_le_mul_of_nonneg_right h₄ (sub_pos.mpr cd).le]
  have steps : G*((b-a)+(d-c)) ≤ 2*(b^3-a^3) := by
    rw [mul_add]
    linarith
  calc
    _ ≤ G*(Q b d-Q a c) := mul_le_mul_of_nonneg_left (Int.le_of_dvd hdif hdvd) gp.le
    _ ≤ G*(3*d*((b-a)+(d-c))) := mul_le_mul_of_nonneg_left diff_le gp.le
    _ = (3*d)*(G*((b-a)+(d-c))) := by ring
    _ ≤ (3*d)*(2*(b^3-a^3)) := mul_le_mul_of_nonneg_left steps (by positivity)
    _ = _ := by ring

/-- Opposite parallel blocks bound each other using the full perpendicular
gap divided by the perpendicular block. The two divisors may be coprime. -/
theorem reciprocal {a b c d G F : ℤ}
    (pa : 0 < a) (ab : a < b) (ac : a < c) (bd : b < d) (cd : c < d)
    (balance : a^3+d^3=b^3+c^3)
    (gp : 0 < G) (fp : 0 < F)
    (ga : G ∣ Q a b) (gc : G ∣ Q c d)
    (fa : F ∣ Q a c) (fb : F ∣ Q b d) :
    G*F ≤ 6*d*(b^3-a^3) ∧ G*F ≤ 6*d*(c^3-a^3) := by
  refine ⟨one_side pa (pa.trans ac) ab cd bd.le balance gp ga gc fa fb, ?_⟩
  simpa only [mul_comm F G] using
    one_side pa (pa.trans ab) ac bd cd.le (by linarith : a^3+d^3=c^3+b^3)
      fp fa fb ga gc

/-- The product lends all nine perpendicular gap gcds and all nine ordinary
root minors to the cofactor, allowing their depths to add on overlaps. -/
def carrier (g : Grid ℤ) : ℤ :=
  ∏ i : Fin 3, ∏ j : Fin 3,
    (Int.gcd (SixGaps.gap g i) (SixGaps.gap (SixGaps.transpose g) j) : ℤ) * boxMinor g i j

noncomputable def covered (g : Grid ℤ) (S : Finset ℕ) : ℤ := Int.gcd (afterInert g S) (carrier g)

noncomputable def uncovered (g : Grid ℤ) (S : Finset ℕ) : ℤ := afterInert g S / covered g S

theorem factor (g : Grid ℤ) (S : Finset ℕ) :
    covered g S * uncovered g S = afterInert g S :=
  Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)

theorem uncovered_depth {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) {p : ℕ} [pr : Fact p.Prime] {r : Fin 3}
    (hi : p % 3 ≠ 2) (ho : p ∉ S)
    (single : WholeSquareSplitPhase.SingleRowCollision p g r)
    (miss : ∀ i j, ¬ (p : ℤ) ∣ boxMinor g i j) :
    padicValInt p (uncovered g S) =
      padicValInt p (SixGaps.gap g r) - padicValInt p (determinantProduct g) := by
  have hC : ¬ (p : ℤ) ∣ carrier g := by
    unfold carrier
    let hp := Nat.prime_iff_prime_int.mp pr.out
    apply hp.not_dvd_finsetProd
    intro i _
    apply hp.not_dvd_finsetProd
    intro j _
    exact hp.not_dvd_mul (fun h => single.2.2 j (h.trans (Int.gcd_dvd_right _ _))) (miss i j)
  have hG : ¬ (p : ℤ) ∣ covered g S :=
    fun h => hC (h.trans (Int.gcd_dvd_right _ _))
  have ep := WholeSquareUncreditedGap.Q_pos hg S
  have gn : covered g S ≠ 0 := by
    intro eq
    exact hG (eq ▸ dvd_zero _)
  have un : uncovered g S ≠ 0 := by
    intro eq
    have f := factor g S
    rw [eq, mul_zero] at f
    exact ep.ne' f.symm
  have vg : padicValInt p (covered g S) = 0 := padicValInt.eq_zero_of_not_dvd hG
  have hv := congrArg (padicValInt p) (factor g S)
  rw [padicValInt.mul gn un, vg, zero_add, WholeSquareUncreditedGap.Q_depth hg hs,
    if_pos ⟨hi,ho⟩] at hv
  rw [hv, ResidualGapProduct.val_gapProduct hg, Finset.sum_eq_single r]
  · simp only [fun j => padicValInt.eq_zero_of_not_dvd (single.2.2 j),
      Finset.sum_const_zero, add_zero]
  · intro j _ jr
    exact padicValInt.eq_zero_of_not_dvd (single.2.1 j jr)
  · simp

theorem full_remainder_floor {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    4*g 2 2^4*WholeSquareDeterminantPaid.unused g <
      covered g S * uncovered g S := by
  rw [factor]
  exact WholeSquareDeterminantPaid.quartic_unused hg prim hs

section Medians

open WholeSquarePhasePartition (c d lcmThree d_cast pair_nz gap_eq_mul
  lcmThree_ne_zero factorization_natAbs factorization_lcmThree)
open WholeSquareCrossNormHeight (boxMinor_pos crossMinors)

private def pairStep (g : Grid ℤ) (i j : Fin 3) : ℕ :=
  (d g i (indexPair j).1).gcd (d g i (indexPair j).2)

private def pairNorm (g : Grid ℤ) (i j : Fin 3) : ℕ :=
  (WholeSquarePhasePartition.q g i (indexPair j).1).gcd
    (WholeSquarePhasePartition.q g i (indexPair j).2)

private theorem pair_norm_ne {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    pairNorm g i j ≠ 0 :=
  Nat.gcd_ne_zero_left (pair_nz hg i (indexPair j).1).2

/-- The median norm is the lcm of the three overlapping pair contents. -/
def medianNorm (g : Grid ℤ) (i : Fin 3) : ℕ :=
  lcmThree (pairNorm g i 0) (pairNorm g i 1) (pairNorm g i 2)

theorem median_balance {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    (SixGaps.gap g i).natAbs = medianNorm g i * c g i := by
  have dn (j : Fin 3) := (pair_nz hg i j).1
  have qn (j : Fin 3) := (pair_nz hg i j).2
  have pn := pair_norm_ne hg i
  have sn (j : Fin 3) : pairStep g i j ≠ 0 := Nat.gcd_ne_zero_left (dn _)
  have eqc : c g i = lcmThree (pairStep g i 0) (pairStep g i 1) (pairStep g i 2) := rfl
  rw [eqc]
  apply Nat.factorization_inj (Int.natAbs_ne_zero.mpr (ResidualGapProduct.gap_pos hg i).1.ne')
    (mul_ne_zero (lcmThree_ne_zero (pn 0) (pn 1) (pn 2)) (lcmThree_ne_zero (sn 0) (sn 1) (sn 2)))
  ext p
  have h (j : Fin 3) := congrArg (fun m : ℕ => m.factorization p) (gap_eq_mul hg i j)
  simp only [Nat.factorization_mul (dn _) (qn _), Finsupp.add_apply] at h
  rw [Nat.factorization_mul (lcmThree_ne_zero (pn 0) (pn 1) (pn 2))
    (lcmThree_ne_zero (sn 0) (sn 1) (sn 2)), Finsupp.add_apply]
  rw [factorization_lcmThree (pn 0) (pn 1) (pn 2), factorization_lcmThree (sn 0) (sn 1) (sn 2)]
  have pair0 : indexPair 0 = (0,1) := rfl
  have pair1 : indexPair 1 = (0,2) := rfl
  have pair2 : indexPair 2 = (1,2) := rfl
  simp only [pairStep, pairNorm, pair0, pair1, pair2,
    Nat.factorization_gcd (dn _) (dn _), Nat.factorization_gcd (qn _) (qn _),
    Finsupp.inf_apply]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  omega

private theorem pair_steps_paid {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    (pairStep g i j : ℤ)*(pairStep (SixGaps.transpose g) j i : ℤ) ∣ boxMinor g i j := by
  let a := (indexPair i).1
  let b := (indexPair i).2
  let x := (indexPair j).1
  let y := (indexPair j).2
  let U : ℤ := pairStep g i j
  let V : ℤ := pairStep (SixGaps.transpose g) j i
  have du : U ≠ 0 := by
    change (pairStep g i j : ℤ) ≠ 0
    exact_mod_cast (Nat.gcd_ne_zero_left (pair_nz hg i x).1 : pairStep g i j ≠ 0)
  have ht := AxialSearch.transpose_grid hg
  have dv : V ≠ 0 := by
    change (pairStep (SixGaps.transpose g) j i : ℤ) ≠ 0
    exact_mod_cast (Nat.gcd_ne_zero_left (pair_nz ht j a).1 : pairStep (SixGaps.transpose g) j i ≠ 0)
  have dm := (boxMinor_pos hg i j).ne'
  change U*V ∣ boxMinor g i j
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr (mul_ne_zero du dv))
    (Int.natAbs_ne_zero.mpr dm)).mp
  intro p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    have order (r : Fin 3) : (indexPair r).1 < (indexPair r).2 := by fin_cases r <;> decide
    have eq : g a x^3+g b y^3=g a y^3+g b x^3 := by
      linarith only [AxialSearch.rectangle hg a b x y]
    have xu : X (g a x) (g a y) (g b x) (g b y) ≠ 0 := neg_ne_zero.mp dm
    have lift {f : Grid ℤ} (hf : SortedRootGrid f) (r t : Fin 3) :
        (p:ℤ)^padicValInt p (pairStep f r t : ℤ) ∣ f (indexPair r).2 (indexPair t).1 -
          f (indexPair r).1 (indexPair t).1 ∧
        (p:ℤ)^padicValInt p (pairStep f r t : ℤ) ∣ f (indexPair r).2 (indexPair t).2 -
          f (indexPair r).1 (indexPair t).2 := by
      rw [←d_cast hf, ←d_cast hf]
      exact ⟨(padicValInt_dvd _).trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)),
        (padicValInt_dvd _).trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _))⟩
    obtain ⟨ux,uy⟩ := lift hg i j
    obtain ⟨va,vb⟩ := lift ht j i
    have pay := WholeSquareCrossNormCoupling.common_step_credit
      (hg.2.1 a x).ne' (hg.2.1 a y).ne' (hg.2.1 b x).ne' (hg.2.1 b y).ne' xu
      (sub_ne_zero.mpr (hg.2.2.1 a (order j)).ne')
      (sub_ne_zero.mpr (hg.2.2.2.1 x (order i)).ne') eq va vb ux uy
    rw [factorization_natAbs, factorization_natAbs, padicValInt.mul du dv]
    rw [add_comm, show boxMinor g i j = -X (g a x) (g a y) (g b x) (g b y) from rfl]
    simpa only [padicValInt, Int.natAbs_neg] using
      (show padicValInt p V + padicValInt p U ≤ padicValInt p (X (g a x) (g a y) (g b x) (g b y)) from pay)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem median_step_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∏ i : Fin 3, (c g i : ℤ)) * (∏ j : Fin 3, (c (SixGaps.transpose g) j : ℤ)) ∣
      crossMinors g := by
  have axis (f : Grid ℤ) (i : Fin 3) : (c f i : ℤ) ∣ ∏ j : Fin 3, (pairStep f i j : ℤ) := by
    rw [Fin.prod_univ_three, ←Nat.cast_mul, ←Nat.cast_mul, Int.ofNat_dvd]
    change lcmThree (pairStep f i 0) (pairStep f i 1) (pairStep f i 2) ∣ _
    exact Nat.lcm_dvd (Nat.lcm_dvd ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
      ((dvd_mul_left _ _).trans (dvd_mul_right _ _))) (dvd_mul_left _ _)
  have one := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) _ _ (fun i _ => axis g i)
  have two := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) _ _ (fun j _ => axis (SixGaps.transpose g) j)
  apply (mul_dvd_mul one two).trans
  rw [Finset.prod_comm (f := fun j i => (pairStep (SixGaps.transpose g) j i : ℤ))]
  simp only [←Finset.prod_mul_distrib, crossMinors]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ =>
    Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => pair_steps_paid hg i j))

/-- After using all ordinary minors, the product of the six median norms
still covers the full remaining cofactor, with no restrictions on primes. -/
theorem uncovered_dvd_medians {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) :
    uncovered g S ∣ (∏ i : Fin 3, (medianNorm g i : ℤ)) *
      (∏ j : Fin 3, (medianNorm (SixGaps.transpose g) j : ℤ)) := by
  let A := (∏ i : Fin 3, (medianNorm g i : ℤ)) *
    (∏ j : Fin 3, (medianNorm (SixGaps.transpose g) j : ℤ))
  let B := (∏ i : Fin 3, (c g i : ℤ)) * (∏ j : Fin 3, (c (SixGaps.transpose g) j : ℤ))
  have eq : SixGaps.gapProduct g = A*B := by
    have one {f : Grid ℤ} (hf : SortedRootGrid f) (i : Fin 3) :
        SixGaps.gap f i = (medianNorm f i : ℤ)*(c f i : ℤ) := by
      exact_mod_cast (Int.natAbs_of_nonneg (ResidualGapProduct.gap_pos hf i).1.le).symm.trans
        (congrArg (fun x : ℕ => (x : ℤ)) (median_balance hf i))
    have vert (j : Fin 3) : SixGaps.gap (SixGaps.transpose g) j =
        (medianNorm (SixGaps.transpose g) j : ℤ)*(c (SixGaps.transpose g) j : ℤ) :=
      one (f := SixGaps.transpose g) (AxialSearch.transpose_grid hg) j
    simp only [SixGaps.gapProduct, one hg, vert, Finset.prod_mul_distrib, A, B]
    ring
  have bc : B ∣ carrier g := by
    apply (median_step_dvd hg).trans
    unfold carrier crossMinors
    simp only [Finset.prod_mul_distrib]
    exact dvd_mul_left _ _
  have h : afterInert g S ∣ SixGaps.gapProduct g := by
    rw [←WholeSquareDeterminantPaid.divisor_factor hg hs]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  rw [eq] at h
  have big : afterInert g S ∣ A * carrier g := h.trans (mul_dvd_mul_left A bc)
  have f : afterInert g S ∣ A * covered g S := by
    -- This uses only the gcd of the cofactor and the carrier, including
    -- at primes on both axes at once.
    apply Int.natAbs_dvd_natAbs.mp
    have b := Int.natAbs_dvd_natAbs.mpr big
    rw [Int.natAbs_mul] at b ⊢
    apply Nat.dvd_mul_gcd_iff_dvd_mul.mpr
    simpa [covered, Int.gcd_eq_natAbs] using b
  have gn : covered g S ≠ 0 := by
    have pos := Int.gcd_pos_of_ne_zero_left (carrier g) (WholeSquareUncreditedGap.Q_pos hg S).ne'
    unfold covered
    exact_mod_cast pos.ne'
  rw [←factor g S, mul_comm (covered g S) (uncovered g S)] at f
  exact (mul_dvd_mul_iff_right gn).mp f

end Medians

section Local

open WholeSquareCrossNormSparse

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

/-- This exact additive lift misses every ordinary minor as well as both
global determinants. The third row and column are included in the test. -/
theorem all_minor_unit_lift {s : ℕ} (sp : 0 < s) :
    ∃ g : Grid ℤ_[43],
      (∀ i j, g i j^3=(sparseValues (43^s) i j : ℤ_[43])) ∧
      (∀ i j, PadicInt.toZMod (g i j) = sparseResidue true i j) ∧
      PadicInt.toZMod (Matrix.of g).det ≠ 0 ∧
      PadicInt.toZMod (WholeSquareMixedMinor.minor g) ≠ 0 ∧
      ∀ i j : Fin 3,
        PadicInt.toZMod (X
          (g (indexPair i).1 (indexPair j).1) (g (indexPair i).1 (indexPair j).2)
          (g (indexPair i).2 (indexPair j).1) (g (indexPair i).2 (indexPair j).2)) ≠ 0 := by
  obtain ⟨g, cubes, res, d, k⟩ := sparse_lift true sp
  refine ⟨g, cubes, res, d, k, fun i j => ?_⟩
  simp only [X,map_sub,map_mul,res]
  exact fun eq => Bool.noConfusion ((sparse_channels true i j).1.mp eq).2.2

private def equalResidue : Grid (ZMod 43) :=
  ![![17,41,6],![16,31,36],![24,32,17]]

private def tangentSeed : Grid (ZMod 43) :=
  fun i j => if i=1 then (3 * (equalResidue 1 j)^2)⁻¹ else equalResidue i j

/-- The equal nontrivial phase has one vanishing root determinant, a unit
mixed determinant, and a unit first derivative of the root determinant. -/
theorem equal_phase_residues :
    (∀ i j, equalResidue i j ≠ 0 ∧ (equalResidue i j)^3=(sparseValues 0 i j : ZMod 43)) ∧
    (∀ j, equalResidue 1 j = 6 * equalResidue 0 j) ∧
    (Matrix.of equalResidue).det = 0 ∧
    WholeSquareMixedMinor.minor equalResidue ≠ 0 ∧
    (Matrix.of tangentSeed).det ≠ 0 := by
  simp only [Matrix.det_fin_three,Matrix.of_apply]
  decide +kernel

/-- In the equal phase the exact lift charges precisely one gap depth to
the root determinant. The mixed minor stays a unit. -/
theorem equal_phase_lift {s : ℕ} (sp : 0 < s) :
    ∃ (g : Grid ℤ_[43]) (u : ℤ_[43]),
      (∀ i j, g i j^3=(sparseValues (43^s) i j : ℤ_[43])) ∧
      (∀ i j, PadicInt.toZMod (g i j) = equalResidue i j) ∧
      (Matrix.of g).det = (43 : ℤ_[43])^s*u ∧ PadicInt.toZMod u ≠ 0 ∧
      PadicInt.toZMod (WholeSquareMixedMinor.minor g) ≠ 0 := by
  let red : ℤ_[43] →+* ZMod 43 := PadicInt.toZMod
  have pn : (((43:ℤ)^s:ℤ):ZMod 43) = 0 := by
    rw [Int.cast_pow, show ((43:ℤ):ZMod 43)=0 by decide, zero_pow sp.ne']
  have v0 (i j : Fin 3) : (sparseValues (43^s) i j : ZMod 43) = (sparseValues 0 i j : ZMod 43) := by
    fin_cases i <;> fin_cases j <;> simp [sparseValues, offset, pn] <;> norm_num
  obtain ⟨g, cubes, res⟩ := WholeSquareQuarticUnitSupport.phase_lift (p := 43) (by decide)
    (fun i j => (equal_phase_residues.1 i j).1)
    (fun i j => (equal_phase_residues.1 i j).2.trans (v0 i j).symm)
  change ∀ i j, red (g i j) = equalResidue i j at res
  obtain ⟨w, wc, wr⟩ := RowPrimePatternControl.root_near (p := 43) (u := 1) (A := 6)
    (by decide) (by decide)
  simp only [Int.cast_one] at wc
  have shift (j : Fin 3) : ∃ v : ℤ_[43], g 1 j = w*g 0 j+(43:ℤ_[43])^s*v ∧
      red v = (3*(equalResidue 1 j)^2)⁻¹ := by
    let b := equalResidue 1 j
    let q := Q (w*g 0 j) (g 1 j)
    have t : red (w*g 0 j) = b := by
      rw [map_mul, show red w = 6 by simpa [red] using wr, res, ←equal_phase_residues.2.1]
    have qr : red q = 3*b^2 := by
      simp only [q,Q,map_add,map_mul,map_pow,t,res,b]
      ring
    have br : 3*b^2 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ (equal_phase_residues.1 1 j).1)
    have unit : IsUnit q := by
      by_contra hn
      have div := (PadicInt.norm_lt_one_iff_dvd q).mp (PadicInt.not_isUnit_iff.mp hn)
      apply br
      rw [←qr]
      change PadicInt.toZMod q = 0
      rw [←RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
      exact div
    obtain ⟨v,hv⟩ := unit
    let z : ℤ_[43] := ↑v⁻¹
    have iz : q*z = 1 := by rw [←hv]; simp [z]
    have cr : (g 1 j-w*g 0 j)*q = (43:ℤ_[43])^s := by
      calc
        _ = g 1 j^3-(w*g 0 j)^3 := by unfold q Q; ring
        _ = _ := by
          rw [mul_pow,wc,one_mul,cubes,cubes]
          simp [sparseValues,offset]
    refine ⟨z, ?_, ?_⟩
    · calc
        g 1 j = w*g 0 j+((g 1 j-w*g 0 j)*q)*z := by rw [mul_assoc,iz,mul_one]; ring
        _ = _ := by rw [cr]
    · have h := congrArg red iz
      rw [map_mul,map_one,qr] at h
      apply mul_left_cancel₀ br
      rw [h, mul_inv_cancel₀ br]
  choose v hv rv using shift
  let f : Grid ℤ_[43] := fun i j => if i=1 then v j else g i j
  have rd : red.mapMatrix (Matrix.of f) = Matrix.of tangentSeed := by
    ext i j
    change red (f i j) = tangentSeed i j
    by_cases h : i=1
    · subst i; simp [f,tangentSeed,rv]
    · simp [f,tangentSeed,h,res]
  refine ⟨g, (Matrix.of f).det, cubes, res, ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_three, Matrix.of_apply, f, hv]
    ring
  · change red (Matrix.of f).det ≠ 0
    rw [RingHom.map_det,rd]
    exact equal_phase_residues.2.2.2.2
  · change red (WholeSquareMixedMinor.minor g) ≠ 0
    simp only [WholeSquareMixedMinor.minor, WholeSquareMixedMinor.m, map_sub, map_add, map_mul, res]
    exact equal_phase_residues.2.2.2.1

end Local

namespace Profile

def line : ℚ := 7/50
def digit : ℚ := 1/20
def oneStep : ℚ := 1-6*line-digit
def equalPhase : ℚ := (3-18*line-5*digit)/2
def repeatedPhase : ℚ := 3-(12*line+digit)-3*oneStep-equalPhase
def gap : ℚ := 12*line+digit+3*oneStep+repeatedPhase+equalPhase
def ordinaryMinor : ℚ := 8*line+2*digit+2*(equalPhase+repeatedPhase/3)
def parallelNorm : ℚ := 4*line+oneStep+repeatedPhase+equalPhase
def determinant : ℚ := 6*(2*line+digit+equalPhase)
def mixed : ℚ := 6*(2*line+digit)
def paid : ℚ := 6*(4*line+digit+equalPhase)
def removed : ℚ := 6*8*line
def retained : ℚ := 6*(3*oneStep+repeatedPhase)
def coveredPart : ℚ := 6*repeatedPhase
def remainder : ℚ := 18*oneStep
def numerator : ℚ := 5-paid

/-- The lower capacity of every complementary norm is included as an
equality. The two gap orientations use the same assignments. -/
theorem passes :
    0 < oneStep ∧ 0 < repeatedPhase ∧ 0 < equalPhase ∧
    gap = 3 ∧ 6*line+digit+oneStep = 1 ∧
    ordinaryMinor = 2 ∧ 2*gap-ordinaryMinor = 4 ∧
    2*parallelNorm < 1+gap ∧
    determinant < 3 ∧ mixed < 2 ∧ paid < determinant+mixed ∧ retained+removed+paid = 18 ∧
    coveredPart+remainder = retained ∧ 4+numerator < coveredPart ∧
    retained = 693/100 ∧ remainder = 99/50 ∧ numerator = 13/20 := by
  decide +kernel

/-- Checks the available root, cleaned secant and quartic numerator
capacities for the same profile. -/
theorem other_capacities :
    4*line < 1 ∧
    9*oneStep+6*(4*line+2*digit) < 6 ∧
    8 < 6*(3*oneStep+2*repeatedPhase) ∧
    6*(3*oneStep+2*repeatedPhase) < 2*retained ∧
    8*(6*(3*oneStep+2*repeatedPhase)) +
      6*(18+6*(4*line+digit)-6*(3*oneStep+2*repeatedPhase)) + 2*36 < 7*36 ∧
    8*(1/8:ℚ)+2*(1/20)+2*(17/20/3)=5/3 := by
  decide +kernel

end Profile

#print axioms one_side
#print axioms reciprocal
#print axioms carrier
#print axioms covered
#print axioms uncovered
#print axioms factor
#print axioms uncovered_depth
#print axioms full_remainder_floor
#print axioms pairStep
#print axioms pairNorm
#print axioms pair_norm_ne
#print axioms medianNorm
#print axioms median_balance
#print axioms pair_steps_paid
#print axioms median_step_dvd
#print axioms uncovered_dvd_medians
#print axioms all_minor_unit_lift
#print axioms equalResidue
#print axioms tangentSeed
#print axioms equal_phase_residues
#print axioms equal_phase_lift
#print axioms Profile.line
#print axioms Profile.digit
#print axioms Profile.oneStep
#print axioms Profile.equalPhase
#print axioms Profile.repeatedPhase
#print axioms Profile.gap
#print axioms Profile.ordinaryMinor
#print axioms Profile.parallelNorm
#print axioms Profile.determinant
#print axioms Profile.mixed
#print axioms Profile.paid
#print axioms Profile.removed
#print axioms Profile.retained
#print axioms Profile.coveredPart
#print axioms Profile.remainder
#print axioms Profile.numerator
#print axioms Profile.passes
#print axioms Profile.other_capacities

end OMA.SemiMagicCubes.WholeSquareRectangleCofactorCover
