import WholeSquareQuarticCofactor
import WholeSquareRamifiedCofactorBudget
import WholeSquareIncrementSplitBudget

/-! Exact cancellation of the two omitted spans at any pivot. -/
namespace OMA.SemiMagicCubes.WholeSquareCofactorPivot

open ResearchClaims WholeSquareTwoAgreementResidual WholeSquareDoubleLineCofactorAspect
open WholeSquareIncrementSplitBudget (splitGap hSpan vSpan pivotBudget pairBudget)
open WholeSquareOneLineHeight (otherPart splitPart other_pos parts_product other_support)
open WholeSquareNineCornerCharts (left right pairIndex)
open WholeSquareRamifiedCofactor (splitCofactor split_factor ramifiedPart)
open WholeSquareGapRemainder (remainder)
open WholeSquarePhasePartition (factorization_natAbs)
open scoped BigOperators

private theorem splitGap_pos (H : ℤ) : 0 < splitGap H :=
  Int.natCast_pos.mpr (WholeSquareOneLineHeight.split_pos _)

private theorem splitGap_depth {p : ℕ} [pr : Fact p.Prime] (H : ℤ) (hp : 0 < H) :
    padicValInt p (splitGap H) = if p%3=1 then padicValInt p H else 0 := by
  by_cases sp : p%3=1
  · have no : ¬ (p:ℤ) ∣ (otherPart H.natAbs : ℤ) := by
      intro h
      exact (other_support H.natAbs p pr.out (by exact_mod_cast h)) sp
    have e : H=(otherPart H.natAbs:ℤ)*splitGap H := calc
      _ = (H.natAbs:ℤ) := (Int.natAbs_of_nonneg hp.le).symm
      _ = _ := by
        change (H.natAbs:ℤ)=(otherPart H.natAbs:ℤ)*(splitPart H.natAbs:ℤ)
        exact_mod_cast parts_product (Int.natAbs_pos.mpr hp.ne')
    have d := congrArg (padicValInt p) e
    rw [padicValInt.mul (by exact_mod_cast (other_pos H.natAbs).ne') (splitGap_pos H).ne',
      padicValInt.eq_zero_of_not_dvd no,zero_add] at d
    rw [if_pos sp, d]
  · rw [if_neg sp]
    apply padicValInt.eq_zero_of_not_dvd
    intro h
    change (p:ℤ) ∣ (splitPart H.natAbs:ℤ) at h
    exact sp (WholeSquareOneLineHeight.split_support H.natAbs p pr.out (by exact_mod_cast h))

noncomputable def fullBudget (g : Grid ℤ) : ℤ :=
  (∏ j, splitGap (hSpan g j)) * ∏ i, splitGap (vSpan g i)

noncomputable def omittedBudget (g : Grid ℤ) (r c : Fin 3) : ℤ :=
  splitGap (hSpan g c)*splitGap (vSpan g r)

noncomputable def extracted (g : Grid ℤ) (S : Finset ℕ) : ℤ :=
  fullBudget g / splitCofactor g S

theorem full_factor (g : Grid ℤ) (r c : Fin 3) :
    fullBudget g = pivotBudget g r c * omittedBudget g r c := by
  have f (p : Fin 3) (w : Fin 3 → ℤ) : (∏ i, w i)=w (left p)*w (right p)*w p := by
    rw [Fin.prod_univ_three]
    fin_cases p
    · change w 0*w 1*w 2=w 1*w 2*w 0
      ring
    · change w 0*w 1*w 2=w 0*w 2*w 1
      ring
    · rfl
  unfold fullBudget omittedBudget pivotBudget pairBudget
  rw [f c,f r]
  ring

private theorem product_depth {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (v : ι → ℤ) (h : ∀ i, v i≠0) : padicValInt p (∏ i, v i) = ∑ i, padicValInt p (v i) := by
  classical
  have f (s : Finset ι) : padicValInt p (∏ i ∈ s, v i) = ∑ i ∈ s, padicValInt p (v i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ne ih =>
      rw [Finset.prod_insert ne,Finset.sum_insert ne,
        padicValInt.mul (h a) (Finset.prod_ne_zero_iff.mpr fun i _ => h i), ih]
  exact f Finset.univ

private theorem split_prod_pos {ι : Type*} [Fintype ι] (f : ι → ℤ) : 0 < ∏ i, splitGap (f i) :=
  Finset.prod_pos fun _ _ => splitGap_pos _

theorem full_depth {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} [Fact p.Prime] :
    padicValInt p (fullBudget g) = if p%3=1 then
      (∑ i, padicValInt p (SixGaps.gap g i)) +
      ∑ i, padicValInt p (SixGaps.gap (SixGaps.transpose g) i) else 0 := by
  have f (x : Fin 3 → ℤ) : (∑ i, padicValInt p (x (pairIndex i)))=∑ i, padicValInt p (x i) := by
    have c0 : pairIndex 0=2 := by decide
    have c1 : pairIndex 1=1 := by decide
    have c2 : pairIndex 2=0 := by decide
    simp only [Fin.sum_univ_three,c0,c1,c2]
    omega
  have hp (i : Fin 3) : 0 < hSpan g i := (ResidualGapProduct.gap_pos hg (pairIndex i)).2
  have vp (i : Fin 3) : 0 < vSpan g i := (ResidualGapProduct.gap_pos hg (pairIndex i)).1
  unfold fullBudget
  rw [padicValInt.mul (split_prod_pos (hSpan g)).ne' (split_prod_pos (vSpan g)).ne',
    product_depth _ (fun i => (splitGap_pos (hSpan g i)).ne'),
    product_depth _ (fun i => (splitGap_pos (vSpan g i)).ne')]
  simp_rw [splitGap_depth _ (hp _),splitGap_depth _ (vp _)]
  by_cases h : p%3=1
  · simp only [h,if_true]
    change (∑ i, padicValInt p (SixGaps.gap (SixGaps.transpose g) (pairIndex i))) +
        (∑ i, padicValInt p (SixGaps.gap g (pairIndex i))) = _
    rw [f,f,add_comm]
  · simp [h]

private theorem full_pos (g : Grid ℤ) : 0 < fullBudget g :=
  mul_pos (split_prod_pos (hSpan g)) (split_prod_pos (vSpan g))

private theorem omitted_pos (g : Grid ℤ) (r c : Fin 3) : 0 < omittedBudget g r c :=
  mul_pos (splitGap_pos _) (splitGap_pos _)

private theorem pivot_pos (g : Grid ℤ) (r c : Fin 3) : 0 < pivotBudget g r c :=
  mul_pos (mul_pos (splitGap_pos _) (splitGap_pos _)) (mul_pos (splitGap_pos _) (splitGap_pos _))

private theorem split_Q_depth {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    {p : ℕ} [pr : Fact p.Prime] (hs : p%3=1) :
    padicValInt p (splitCofactor g S) = padicValInt p (afterInert g S) := by
  have n3 : ¬ (p:ℤ)∣3 := by
    intro d
    have e : p=3 := (Nat.prime_dvd_prime_iff_eq pr.out Nat.prime_three).mp (by exact_mod_cast d)
    omega
  have nr : ¬ (p:ℤ)∣ramifiedPart g S := by
    intro d
    exact n3 ((Nat.prime_iff_prime_int.mp pr.out).dvd_of_dvd_pow d)
  have r0 : ramifiedPart g S ≠ 0 := fun h => nr (h ▸ dvd_zero _)
  rw [←split_factor g S,padicValInt.mul (WholeSquareRamifiedCofactor.split_pos hg S).ne' r0,
    padicValInt.eq_zero_of_not_dvd nr, add_zero]

theorem split_dvd_full {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S) :
    splitCofactor g S ∣ fullBudget g := by
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr
    (WholeSquareRamifiedCofactor.split_pos hg S).ne') (Int.natAbs_ne_zero.mpr (full_pos g).ne')).mp
  intro p
  by_cases pr : p.Prime
  · let : Fact p.Prime := ⟨pr⟩
    rw [factorization_natAbs,factorization_natAbs,full_depth hg]
    by_cases sp : p%3=1
    · rw [if_pos sp,split_Q_depth hg S sp]
      by_cases pn : p ∈ S
      · rw [WholeSquareUncreditedGap.Q_depth hg hs, if_neg (fun h => h.2 pn)]
        exact Nat.zero_le _
      · rw [WholeSquareUncreditedGap.Q_depth_axes hg hs (by omega) pn]
        omega
    · rw [padicValInt.eq_zero_of_not_dvd
        (fun d => sp (WholeSquareRamifiedCofactor.split_support hg S pr d))]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ pr]
    exact Nat.zero_le _

theorem extracted_factor {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S) :
    splitCofactor g S * extracted g S = fullBudget g :=
  Int.mul_ediv_cancel' (split_dvd_full hg hs)

private theorem remainder_dvd {A O t : ℤ} (hp : 0<A) :
    remainder A O ∣ t ↔ A ∣ O*t := by
  constructor
  · intro h
    have e := mul_dvd_mul (Int.gcd_dvd_right A O) h
    rwa [mul_comm (Int.gcd A O : ℤ) (remainder A O),remainder,
      Int.ediv_mul_cancel (Int.gcd_dvd_left A O)] at e
  · exact WholeSquareGapRemainder.complementary_dvd hp

private theorem remainder_pos {A O : ℤ} (ap : 0 < A) : 0 < remainder A O := by
  have e : remainder A O * (Int.gcd A O:ℤ)=A := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  exact pos_of_mul_pos_left (e.symm ▸ ap) (by positivity)

/-- After the two omitted spans are removed, the four retained spans have
exactly the cancellation coming from the already extracted part of the full budget. -/
theorem exact_remainder {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S)
    (r c : Fin 3) : remainder (splitCofactor g S) (omittedBudget g r c) =
      remainder (pivotBudget g r c) (extracted g S) := by
  let Q := splitCofactor g S
  let O := omittedBudget g r c
  let P := pivotBudget g r c
  let C := extracted g S
  have qp : 0<Q := WholeSquareRamifiedCofactor.split_pos hg S
  have op : 0<O := omitted_pos g r c
  have pp : 0<P := pivot_pos g r c
  have ec : Q*C=P*O := (extracted_factor hg hs).trans (full_factor g r c)
  have cp : 0<C := pos_of_mul_pos_right (ec.symm ▸ mul_pos pp op) qp.le
  have equiv (t : ℤ) : remainder Q O ∣ t ↔ remainder P C ∣ t := by
    rw [remainder_dvd qp,remainder_dvd pp]
    calc
      Q ∣ O*t ↔ C*Q ∣ C*(O*t) := (mul_dvd_mul_iff_left cp.ne').symm
      _ ↔ O*P ∣ O*(C*t) := by rw [mul_comm C Q,ec,mul_comm P O]; ring_nf
      _ ↔ P ∣ C*t := mul_dvd_mul_iff_left op.ne'
  exact le_antisymm (Int.le_of_dvd (remainder_pos (O:=C) pp) ((equiv _).mpr (dvd_refl _)))
    (Int.le_of_dvd (remainder_pos (O:=O) qp) ((equiv _).mp (dvd_refl _)))

/-- Equality with the four retained factors occurs exactly when the
previously extracted factor is coprime to this pivot budget. -/
theorem remainder_eq_budget_iff {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S)
    (r c : Fin 3) : remainder (splitCofactor g S) (omittedBudget g r c) = pivotBudget g r c ↔
      Int.gcd (pivotBudget g r c) (extracted g S) = 1 := by
  rw [exact_remainder hg hs]
  let P := pivotBudget g r c
  let C := extracted g S
  have fac : remainder P C * (Int.gcd P C:ℤ)=P :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  constructor
  · intro e
    have e' : remainder P C=P := e
    rw [e'] at fac
    exact_mod_cast (mul_left_cancel₀ (pivot_pos g r c).ne' (fac.trans (mul_one P).symm))
  · intro e
    change Int.gcd P C=1 at e
    change remainder P C=P
    simp [remainder,e]

private theorem rem_depth {p : ℕ} [pr : Fact p.Prime] {A O : ℤ} (ap : 0<A) (op : 0<O) :
    padicValInt p (remainder A O)=padicValInt p A-padicValInt p O := by
  have gp : 0<(Int.gcd A O:ℤ) := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left O ap.ne')
  have dg : padicValInt p (Int.gcd A O:ℤ) = min (padicValInt p A) (padicValInt p O) := by
    rw [padicValInt.of_nat,←Nat.factorization_def _ pr.out,Int.gcd_def,
      Nat.factorization_gcd (Int.natAbs_ne_zero.mpr ap.ne') (Int.natAbs_ne_zero.mpr op.ne')]
    simp only [Finsupp.inf_apply,factorization_natAbs]
  have eq : remainder A O*(Int.gcd A O:ℤ)=A := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have h := congrArg (padicValInt p) eq
  rw [padicValInt.mul (remainder_pos ap).ne' gp.ne',dg] at h
  omega

/-- At a retained split prime the two omitted depths are cancelled exactly.
Only the four retained depths compete with the two determinant credits. -/
theorem exact_remainder_depth {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ} (hs : Eligible g S)
    {p : ℕ} [Fact p.Prime] (sp : p%3=1) (out : p∉S) (r c : Fin 3) :
    padicValInt p (remainder (splitCofactor g S) (omittedBudget g r c)) =
      padicValInt p (pivotBudget g r c)-padicValInt p (Matrix.of g).det-
        padicValInt p (WholeSquareMixedMinor.minor g) := by
  have f := congrArg (padicValInt p) (full_factor g r c)
  rw [padicValInt.mul (pivot_pos g r c).ne' (omitted_pos g r c).ne',full_depth hg,if_pos sp] at f
  rw [rem_depth (WholeSquareRamifiedCofactor.split_pos hg S) (omitted_pos g r c),
    split_Q_depth hg S sp,WholeSquareUncreditedGap.Q_depth_axes hg hs (by omega) out,f]
  omega

/-- Selecting the two least depths among the three gap values of one
axis gives twice the common adjacent-gap depth. -/
theorem axis_min_depth {p : ℕ} [Fact p.Prime] {A B : ℤ} (ap : 0<A) (bp : 0<B) :
    let a := padicValInt p A
    let b := padicValInt p B
    let c := padicValInt p (A+B)
    min (a+b) (min (a+c) (b+c))=2*min a b := by
  dsimp only
  have lo : min (padicValInt p A) (padicValInt p B) ≤ padicValInt p (A+B) := by
    apply ((padicValInt_dvd_iff _ _).mp _).resolve_left (add_pos ap bp).ne'
    exact dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd A))
      ((pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd B))
  have a := NonunitGapDeterminant.min_le_diff (p:=p) (show A≠A+B by omega)
  have b := NonunitGapDeterminant.min_le_diff (p:=p) (show B≠A+B by omega)
  rw [show A+B-A=B by ring] at a
  rw [show A+B-B=A by ring] at b
  omega

#print axioms full_factor
#print axioms full_depth
#print axioms split_dvd_full
#print axioms extracted_factor
#print axioms exact_remainder
#print axioms remainder_eq_budget_iff
#print axioms exact_remainder_depth
#print axioms axis_min_depth

end OMA.SemiMagicCubes.WholeSquareCofactorPivot
