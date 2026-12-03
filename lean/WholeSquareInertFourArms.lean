import WholeSquareRamifiedNonunitsFour
import NonunitGapDeterminant
import WholeSquarePairContentHeightIncidences

/-! The mixed minor at an inert prime whose four nonunit cells form two disjoint arms. -/
namespace OMA.SemiMagicCubes.WholeSquareInertFourArms

open ResearchClaims NonunitGapDeterminant WholeSquareMixedDivisors WholeSquareLocalGapContent
open WholeSquareMixedMinor WholeSquareMixedVandermonde WholeSquarePairContentHeight
open WholeSquareRamifiedNonunits (complementPair)

/-- The pivot `(r,c)` is a unit. The other cells on its two axes are nonunits,
and the complementary rectangle consists of units. -/
def Layout (p : ℕ) (g : Grid ℤ) (r c : Fin 3) : Prop :=
  ∀ i j, (p : ℤ) ∣ g i j ↔ (i = r ∧ j ≠ c) ∨ (i ≠ r ∧ j = c)

theorem layout_transpose {p : ℕ} {g : Grid ℤ} {r c : Fin 3} (h : Layout p g r c) :
    Layout p (SixGaps.transpose g) c r := by
  intro i j
  change (p : ℤ) ∣ g j i ↔ _
  rw [h]
  tauto

private theorem complement_ne (r : Fin 3) :
    (indexPair (complementPair r)).1 ≠ r ∧ (indexPair (complementPair r)).2 ≠ r := by
  fin_cases r <;> decide

private theorem other_pairs (r s : Fin 3) (h : s ≠ complementPair r) :
    (indexPair s).1 = r ∨ (indexPair s).2 = r := by
  fin_cases r <;> fin_cases s <;> first | decide | exact (h (by decide)).elim

private theorem ordered (s : Fin 3) : (indexPair s).1 < (indexPair s).2 := by
  fin_cases s <;> decide

private theorem gap_at {g : Grid ℤ} (hg : SortedRootGrid g) (s j : Fin 3) :
    SixGaps.gap g s = g (indexPair s).2 j^3-g (indexPair s).1 j^3 := by
  unfold SixGaps.gap
  linarith only [AxialSearch.rectangle hg (indexPair s).1 (indexPair s).2 0 j]

variable {p : ℕ} [hp : Fact p.Prime]
local notation "w" => padicValInt p

private theorem val_unit_gap {x y : ℤ} (hx : (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y) :
    w (y^3-x^3)=0 := by
  apply padicValInt.eq_zero_of_not_dvd
  intro d
  have e : (p : ℤ) ∣ y^3 := by
    simpa using dvd_add d (dvd_pow hx (by decide : (3 : ℕ) ≠ 0))
  exact hy ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow e)

private theorem other_gap_val {g : Grid ℤ} (hg : SortedRootGrid g) {r c : Fin 3}
    (line : ∀ i, (p : ℤ) ∣ g i c ↔ i ≠ r) (s : Fin 3) (hs : s ≠ complementPair r) :
    w (SixGaps.gap g s) = 0 := by
  let i := (indexPair s).1
  let k := (indexPair s).2
  have ik : i ≠ k := (ordered s).ne
  rw [gap_at hg s c]
  change w (g k c^3-g i c^3)=0
  rcases other_pairs r s hs with h | h
  · have u : ¬ (p : ℤ) ∣ g i c := fun hd => ((line i).mp hd) h
    have d : (p : ℤ) ∣ g k c := (line k).mpr (by omega)
    rw [show g k c^3-g i c^3 = -(g i c^3-g k c^3) by ring]
    simpa only [padicValInt, Int.natAbs_neg] using val_unit_gap d u
  · have u : ¬ (p : ℤ) ∣ g k c := fun hd => ((line k).mp hd) h
    have d : (p : ℤ) ∣ g i c := (line i).mpr (by omega)
    exact val_unit_gap d u

private theorem spaced {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2) (r c : Fin 3)
    (hu : ∀ j ≠ c, ¬ (p : ℤ) ∣ g (indexPair (complementPair r)).1 j) (j : Fin 3) :
    (p : ℤ)^(w (SixGaps.gap g (complementPair r))-2*incidenceDepth g (complementPair r) c p) ∣
      g (indexPair (complementPair r)).2 j-g (indexPair (complementPair r)).1 j := by
  let i := (indexPair (complementPair r)).1
  let k := (indexPair (complementPair r)).2
  have ev := row_diff_eq (i := i) (k := k) hi hg (ordered (complementPair r)).ne j
  change w (g k j-g i j)+2*min (w (g i j)) (w (g k j)) = w (SixGaps.gap g (complementPair r)) at ev
  have mn : min (w (g i j)) (w (g k j)) ≤ incidenceDepth g (complementPair r) c p := by
    by_cases same : j=c
    · subst j
      exact le_rfl
    · rw [padicValInt.eq_zero_of_not_dvd (hu j same), Nat.zero_min]
      exact Nat.zero_le _
  exact (pow_dvd_pow _ (show w (SixGaps.gap g (complementPair r)) -
      2*incidenceDepth g (complementPair r) c p ≤ w (g k j-g i j) by omega)).trans (padicValInt_dvd _)

private theorem minor_credit_of_cross (g : Grid ℤ) (r c : Fin 3) (d e : ℤ)
    (row : ∀ j, d ∣ (rect g r j).mixed) (col : ∀ i, e ∣ (rect g i c).mixed)
    (crossing : d*e ∣ (rect g r c).mixed) : d*e ∣ minor g := by
  have diag (i j : Fin 3) : d*e ∣ (rect g r c).mixed*(rect g i j).mixed :=
    dvd_mul_of_dvd_left crossing _
  have diag' (i j : Fin 3) : d*e ∣ (rect g i j).mixed*(rect g r c).mixed :=
    dvd_mul_of_dvd_right crossing _
  have off (i j : Fin 3) : d*e ∣ (rect g r j).mixed*(rect g i c).mixed :=
    mul_dvd_mul (row j) (col i)
  have off' (i j : Fin 3) : d*e ∣ (rect g i c).mixed*(rect g r j).mixed := by
    rw [mul_comm (rect g i c).mixed (rect g r j).mixed]
    exact off i j
  let pick (i : Fin 3) : Fin 3 := ![0,0,1] i
  rw [← all_minors_eq g (pick r) (pick c)]
  fin_cases r <;> fin_cases c
  · exact dvd_sub (diag 1 1) (off 1 1)
  · exact dvd_sub (off 1 0) (diag 1 0)
  · exact dvd_sub (off 1 0) (diag 1 0)
  · exact dvd_sub (off' 0 1) (diag' 0 1)
  · exact dvd_sub (diag' 0 0) (off' 0 0)
  · exact dvd_sub (diag' 0 0) (off' 0 0)
  · exact dvd_sub (off' 0 1) (diag' 0 1)
  · exact dvd_sub (diag' 0 0) (off' 0 0)
  · exact dvd_sub (diag' 0 0) (off' 0 0)

omit hp in
/-- Both arms give qualifying incidences, one on each axis. -/
theorem arm_incidences {g : Grid ℤ} (hg : SortedRootGrid g) (hp : p.Prime) (hi : p % 3 = 2)
    {r c : Fin 3} (h : Layout p g r c) :
    p ∈ pairPrimes g (complementPair r) c ∧
      p ∈ pairPrimes (SixGaps.transpose g) (complementPair c) r := by
  have one {f : Grid ℤ} (hf : SortedRootGrid f) {i j : Fin 3} (h : Layout p f i j) :
      p ∈ pairPrimes f (complementPair i) j := by
    apply (mem_pairPrimes hf (complementPair i) j p).mpr
    have ne := complement_ne i
    refine ⟨hp, hi, (h _ _).mpr (Or.inr ⟨ne.1,rfl⟩),
      (h _ _).mpr (Or.inr ⟨ne.2,rfl⟩), ?_⟩
    intro l hl
    exact ⟨by simp [h _ _, ne.1, hl], by simp [h _ _, ne.2, hl]⟩
  exact ⟨one hg h, one (AxialSearch.transpose_grid hg) (layout_transpose h)⟩

/-- At most twice the least depth on each of the two arms is lost. -/
theorem residual_valuation_bound {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {r c : Fin 3} (layout : Layout p g r c) :
    w (residual g) ≤ 2*incidenceDepth g (complementPair r) c p +
      2*incidenceDepth (SixGaps.transpose g) (complementPair c) r p := by
  let T := SixGaps.transpose g
  have ht : SortedRootGrid T := AxialSearch.transpose_grid hg
  let s := complementPair r
  let t := complementPair c
  let A := w (SixGaps.gap g s)
  let B := w (SixGaps.gap T t)
  let u := incidenceDepth g s c p
  let v := incidenceDepth T t r p
  let n := A-2*u
  let m := B-2*v
  have line (i : Fin 3) : (p : ℤ) ∣ g i c ↔ i≠r := by simp [layout i c]
  have lineT (j : Fin 3) : (p : ℤ) ∣ T j r ↔ j≠c := by
    change (p : ℤ) ∣ g r j ↔ j≠c
    simp [layout r j]
  have unit (i j : Fin 3) (hi : i≠r) (hj : j≠c) : ¬ (p : ℤ) ∣ g i j := by
    simp [layout i j,hi,hj]
  have rowSpacing (j : Fin 3) : (p : ℤ)^n ∣ g (indexPair s).2 j-g (indexPair s).1 j :=
    spaced hg hi r c (fun j hj => unit _ _ (complement_ne r).1 hj) j
  have colSpacing (i : Fin 3) : (p : ℤ)^m ∣ g i (indexPair t).2-g i (indexPair t).1 :=
    spaced ht hi c r (fun i hi => unit _ _ hi (complement_ne c).1) i
  have row (j : Fin 3) : (p : ℤ)^n ∣ (rect g s j).mixed := by
    have e : (rect g s j).mixed =
      (g (indexPair s).2 (indexPair j).1-g (indexPair s).1 (indexPair j).1)-
      (g (indexPair s).2 (indexPair j).2-g (indexPair s).1 (indexPair j).2) := by
      unfold rect box Corners.mixed
      ring
    rw [e]
    exact dvd_sub (rowSpacing _) (rowSpacing _)
  have col (i : Fin 3) : (p : ℤ)^m ∣ (rect g i t).mixed := by
    have e : (rect g i t).mixed =
      (g (indexPair i).1 (indexPair t).2-g (indexPair i).1 (indexPair t).1)-
      (g (indexPair i).2 (indexPair t).2-g (indexPair i).2 (indexPair t).1) := by
      unfold rect box Corners.mixed
      ring
    rw [e]
    exact dvd_sub (colSpacing _) (colSpacing _)
  let i := (indexPair s).1
  let k := (indexPair s).2
  let j := (indexPair t).1
  let l := (indexPair t).2
  have all_units : (¬ (p : ℤ) ∣ g i j) ∧ (¬ (p : ℤ) ∣ g k j) ∧
      (¬ (p : ℤ) ∣ g i l) ∧ (¬ (p : ℤ) ∣ g k l) :=
    ⟨unit _ _ (complement_ne r).1 (complement_ne c).1,
      unit _ _ (complement_ne r).2 (complement_ne c).1,
      unit _ _ (complement_ne r).1 (complement_ne c).2,
      unit _ _ (complement_ne r).2 (complement_ne c).2⟩
  have full := mixed_dvd (p := p) (i := i) (k := k) (j := j) (l := l)
    hi hg (ordered s).ne (ordered t).ne
  rw [mixedVal, if_pos all_units] at full
  change (p : ℤ)^(A+B) ∣ _ at full
  have join : (p : ℤ)^n*(p : ℤ)^m ∣ (rect g s t).mixed := by
    rw [← pow_add]
    refine (pow_dvd_pow _ (Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _))).trans ?_
    have e : (rect g s t).mixed = -(g k l-g k j-g i l+g i j) := by
      dsimp [rect, box, Corners.mixed, i,k,j,l]
      ring
    rw [e, dvd_neg]
    exact full
  have credit := minor_credit_of_cross g s t ((p : ℤ)^n) ((p : ℤ)^m) row col join
  rw [← pow_add] at credit
  have sumR : (∑ i, w (SixGaps.gap g i))=A := by
    apply Finset.sum_eq_single s
    · intro i _ ne
      exact other_gap_val hg line i ne
    · simp
  have sumC : (∑ j, w (SixGaps.gap T j))=B := by
    apply Finset.sum_eq_single t
    · intro j _ ne
      exact other_gap_val ht lineT j ne
    · simp
  have val := ResidualGapProduct.val_gapProduct hg p
  change w (SixGaps.gapProduct g) = (∑ i, w (SixGaps.gap g i))+(∑ j, w (SixGaps.gap T j)) at val
  rw [sumR,sumC] at val
  have dvdΔ : (p : ℤ)^(n+m) ∣ SixGaps.gapProduct g := by
    refine (pow_dvd_pow _ ?_).trans (padicValInt_dvd _)
    rw [val]
    exact Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _)
  have dvdC : (p : ℤ)^(n+m) ∣ captured g := Int.dvd_coe_gcd dvdΔ credit
  have cp : 0 < captured g := by
    unfold captured
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (minor g) (ResidualGapProduct.gapProduct_pos hg).ne'
  have leC : n+m ≤ w (captured g) :=
    ((padicValInt_dvd_iff _ _).mp dvdC).resolve_left cp.ne'
  have fac := congrArg (padicValInt p) (residual_factor g)
  rw [padicValInt.mul cp.ne' (residual_pos hg).ne', val] at fac
  change w (residual g) ≤ 2*u+2*v
  dsimp only [n,m] at leC
  omega

#print axioms layout_transpose
#print axioms arm_incidences
#print axioms residual_valuation_bound

end OMA.SemiMagicCubes.WholeSquareInertFourArms
