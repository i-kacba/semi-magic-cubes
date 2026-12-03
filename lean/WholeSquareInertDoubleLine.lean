import WholeSquareInertDoubleLineSupport

/-! A valuation bound for two nonunit columns, and for two rows by transposition. -/
namespace OMA.SemiMagicCubes.WholeSquareInertDoubleLine

open ResearchClaims NonunitGapDeterminant WholeSquareMixedDivisors WholeSquareLocalGapContent
open WholeSquareMixedMinor WholeSquareMixedVandermonde WholeSquareLineContentHeight
open WholeSquareRamifiedNonunits (complementPair)

def DoubleColumn (p : ℕ) (g : Grid ℤ) (c : Fin 3) : Prop :=
  ∀ i j, (p : ℤ) ∣ g i j ↔ j ≠ c

def rowDepth (p : ℕ) (g : Grid ℤ) (c i : Fin 3) : ℕ :=
  min (padicValInt p (g i (indexPair (complementPair c)).1))
    (padicValInt p (g i (indexPair (complementPair c)).2))

def commonDepth (p : ℕ) (g : Grid ℤ) (c : Fin 3) : ℕ :=
  min (rowDepth p g c 0) (min (rowDepth p g c 1) (rowDepth p g c 2))

def maximalDepth (p : ℕ) (g : Grid ℤ) (c : Fin 3) : ℕ :=
  max (rowDepth p g c 0) (max (rowDepth p g c 1) (rowDepth p g c 2))

def unitSpacings (g : Grid ℤ) (c : Fin 3) : ℤ :=
  ∏ s : Fin 3, (g (indexPair s).2 c-g (indexPair s).1 c)

private theorem ordered (s : Fin 3) : (indexPair s).1 < (indexPair s).2 := by
  fin_cases s <;> decide

private theorem omit_ne (c : Fin 3) :
    (indexPair (complementPair c)).1 ≠ c ∧ (indexPair (complementPair c)).2 ≠ c := by
  fin_cases c <;> decide

private theorem other_pairs (c s : Fin 3) (h : s ≠ complementPair c) :
    (indexPair s).1 = c ∨ (indexPair s).2 = c := by
  fin_cases c <;> fin_cases s <;> first | decide | exact (h (by decide)).elim

private theorem val_mem_bounds (p : ℕ) (g : Grid ℤ) (c i : Fin 3) :
    commonDepth p g c ≤ rowDepth p g c i ∧ rowDepth p g c i ≤ maximalDepth p g c := by
  obtain rfl | rfl | rfl : i=0 ∨ i=1 ∨ i=2 := by omega
  all_goals unfold commonDepth maximalDepth; omega

private theorem maximal_attained (p : ℕ) (g : Grid ℤ) (c : Fin 3) :
    ∃ i : Fin 3, maximalDepth p g c = rowDepth p g c i := by
  unfold maximalDepth
  rcases max_choice (rowDepth p g c 0) (max (rowDepth p g c 1) (rowDepth p g c 2)) with h | h
  · exact ⟨0,h⟩
  · rcases max_choice (rowDepth p g c 1) (rowDepth p g c 2) with e | e
    · exact ⟨1,h.trans e⟩
    · exact ⟨2,h.trans e⟩

private theorem nonunit_columns (c j : Fin 3) (h : j ≠ c) :
    j = (indexPair (complementPair c)).1 ∨ j = (indexPair (complementPair c)).2 := by
  fin_cases c <;> fin_cases j <;> first | decide | exact (h rfl).elim

variable {p : ℕ} [hp : Fact p.Prime]
local notation "w" => padicValInt p
local notation "π" => (p : ℤ)

private theorem depth_le {z : ℤ} (hz : z ≠ 0) {n : ℕ} (dv : π^n ∣ z) : n ≤ w z :=
  ((padicValInt_dvd_iff _ _).mp dv).resolve_left hz

omit hp in
private theorem power_dvd {z : ℤ} {n : ℕ} (h : n ≤ w z) : π^n ∣ z :=
  (pow_dvd_pow _ h).trans (padicValInt_dvd _)

private theorem val_unit_gap {x y : ℤ} (hx : π ∣ x) (hy : ¬ π ∣ y) :
    w (y^3-x^3)=0 := by
  apply padicValInt.eq_zero_of_not_dvd
  intro d
  have e : π ∣ y^3 := by
    simpa using dvd_add d (dvd_pow hx (by decide : (3 : ℕ) ≠ 0))
  exact hy ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow e)

omit hp in
private theorem unit_column {g : Grid ℤ} {c : Fin 3} (h : DoubleColumn p g c) (i : Fin 3) :
    ¬ π ∣ g i c := fun hd => ((h i c).mp hd) rfl

private theorem root_gap_eq {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {c : Fin 3} (h : DoubleColumn p g c) (s : Fin 3) :
    w (g (indexPair s).2 c-g (indexPair s).1 c) = w (SixGaps.gap g s) := by
  have e := row_diff_eq hi hg (ordered s).ne c
  simpa [rootVal, rowGapVal, SixGaps.gap, padicValInt.eq_zero_of_not_dvd (unit_column h _)] using e

/-- All three differences between the unit roots carry the cube of the common
nonunit content, and have exactly the valuations of the corresponding cube gaps. -/
theorem unit_spacings_credit {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {c : Fin 3} (h : DoubleColumn p g c) (s : Fin 3) :
    π^(3*commonDepth p g c) ∣ g (indexPair s).2 c-g (indexPair s).1 c := by
  let j := (indexPair (complementPair c)).1
  let a := (indexPair s).1
  let b := (indexPair s).2
  let t := commonDepth p g c
  have depth (i : Fin 3) : t ≤ w (g i j) :=
    (val_mem_bounds p g c i).1.trans (min_le_left _ _)
  have e : SixGaps.gap g s = g b j^3-g a j^3 := by
    unfold SixGaps.gap
    linarith only [AxialSearch.rectangle hg a b 0 j]
  have dvdG : π^(3*t) ∣ SixGaps.gap g s := by
    rw [e, Nat.mul_comm, pow_mul]
    exact dvd_sub (pow_dvd_pow_of_dvd (power_dvd (depth b)) _) (pow_dvd_pow_of_dvd (power_dvd (depth a)) _)
  exact power_dvd ((depth_le (ResidualGapProduct.gap_pos hg s).1.ne' dvdG).trans
    (root_gap_eq hg hi h s).ge)

private theorem gap_valuation {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {c : Fin 3} (h : DoubleColumn p g c) :
    w (SixGaps.gapProduct g) = w (unitSpacings g c)+
      w (SixGaps.gap (SixGaps.transpose g) (complementPair c)) := by
  let T := SixGaps.transpose g
  let k := complementPair c
  have sumC : (∑ s, w (SixGaps.gap T s)) = w (SixGaps.gap T k) := by
    apply Finset.sum_eq_single k
    · intro s _ ne
      let i := (indexPair s).1
      let j := (indexPair s).2
      have ij : i ≠ j := (ordered s).ne
      change w (g 0 j^3-g 0 i^3)=0
      rcases other_pairs c s ne with e | e
      · have d : π ∣ g 0 j := (h 0 j).mpr (by omega)
        have u : ¬ π ∣ g 0 i := fun hd => ((h 0 i).mp hd) e
        rw [show g 0 j^3-g 0 i^3 = -(g 0 i^3-g 0 j^3) by ring]
        simpa only [padicValInt,Int.natAbs_neg] using val_unit_gap d u
      · exact val_unit_gap ((h 0 i).mpr (by omega)) (fun hd => ((h 0 j).mp hd) e)
    · simp
  have sumR : (∑ s, w (SixGaps.gap g s)) = w (unitSpacings g c) := by
    let d (s : Fin 3) := g (indexPair s).2 c-g (indexPair s).1 c
    have nz (s : Fin 3) : d s ≠ 0 := (sub_pos.mpr (hg.2.2.2.1 c (ordered s))).ne'
    have rv (s : Fin 3) : w (SixGaps.gap g s)=w (d s) := (root_gap_eq hg hi h s).symm
    simp only [rv, unitSpacings, Fin.prod_univ_three, Fin.sum_univ_three]
    change w (d 0)+w (d 1)+w (d 2) = w (d 0*d 1*d 2)
    rw [padicValInt.mul (mul_ne_zero (nz 0) (nz 1)) (nz 2), padicValInt.mul (nz 0) (nz 1)]
  have e := ResidualGapProduct.val_gapProduct hg p
  change w (SixGaps.gapProduct g) = (∑ s, w (SixGaps.gap g s)) + (∑ s, w (SixGaps.gap T s)) at e
  rwa [sumR,sumC] at e

private theorem minor_credit_of_column (g : Grid ℤ) (s : Fin 3) (d t : ℤ)
    (col : ∀ i, d ∣ (rect g i s).mixed) (all : ∀ i j, t ∣ (rect g i j).mixed) :
    d*t ∣ minor g := by
  have left (i k j : Fin 3) : d*t ∣ (rect g i s).mixed*(rect g k j).mixed :=
    mul_dvd_mul (col i) (all k j)
  have right (i k j : Fin 3) : d*t ∣ (rect g k j).mixed*(rect g i s).mixed := by
    rw [mul_comm (rect g k j).mixed (rect g i s).mixed]
    exact left i k j
  let pick (i : Fin 3) : Fin 3 := ![0,0,1] i
  rw [← all_minors_eq g 0 (pick s)]
  fin_cases s
  · exact dvd_sub (left 0 1 1) (right 1 0 1)
  · exact dvd_sub (right 1 0 0) (left 0 1 0)
  · exact dvd_sub (right 1 0 0) (left 0 1 0)

/-- The repeated column gap contributes its full root-step floor, in addition
to one common factor from the nonunit roots. -/
theorem minor_credit {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {c : Fin 3} (h : DoubleColumn p g c) :
    π^((w (SixGaps.gap (SixGaps.transpose g) (complementPair c)) - 2*maximalDepth p g c)
      + commonDepth p g c) ∣ minor g := by
  let T := SixGaps.transpose g
  let s := complementPair c
  let C := w (SixGaps.gap T s)
  let t := commonDepth p g c
  let M := maximalDepth p g c
  let d := C-2*M
  have col (i : Fin 3) : π^d ∣ (rect g i s).mixed := by
    have step (k : Fin 3) : π^d ∣ g k (indexPair s).2-g k (indexPair s).1 := by
      have e := col_diff_eq hi hg (ordered s).ne k
      change w (g k (indexPair s).2-g k (indexPair s).1)+2*rowDepth p g c k=C at e
      have deep : rowDepth p g c k ≤ M := (val_mem_bounds p g c k).2
      exact power_dvd (show d ≤ w (g k (indexPair s).2-g k (indexPair s).1) by dsimp [d]; omega)
    have e : (rect g i s).mixed =
      (g (indexPair i).1 (indexPair s).2-g (indexPair i).1 (indexPair s).1)-
      (g (indexPair i).2 (indexPair s).2-g (indexPair i).2 (indexPair s).1) := by
      unfold rect box Corners.mixed
      ring
    rw [e]
    exact dvd_sub (step _) (step _)
  have all (i j : Fin 3) : π^t ∣ (rect g i j).mixed := by
    have step (l : Fin 3) : π^t ∣ g (indexPair i).2 l-g (indexPair i).1 l := by
      by_cases hl : l = c
      · subst l
        exact (pow_dvd_pow _ (show t ≤ 3*t by omega)).trans (unit_spacings_credit hg hi h i)
      · have depth (k : Fin 3) : t ≤ w (g k l) := by
          have b := (val_mem_bounds p g c k).1
          rcases nonunit_columns c l hl with e | e
          · rw [e]; exact b.trans (min_le_left _ _)
          · rw [e]; exact b.trans (min_le_right _ _)
        exact dvd_sub (power_dvd (depth _)) (power_dvd (depth _))
    have e : (rect g i j).mixed =
      (g (indexPair i).2 (indexPair j).1-g (indexPair i).1 (indexPair j).1)-
      (g (indexPair i).2 (indexPair j).2-g (indexPair i).1 (indexPair j).2) := by
      unfold rect box Corners.mixed
      ring
    rw [e]
    exact dvd_sub (step _) (step _)
  rw [pow_add]
  exact minor_credit_of_column g s _ _ col all

/-- A bound for the full contribution to the residual from a double line. -/
theorem residual_valuation_bound {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {c : Fin 3} (h : DoubleColumn p g c) :
    w (residual g) ≤ w (unitSpacings g c) + 2*maximalDepth p g c-commonDepth p g c := by
  let T := SixGaps.transpose g
  let s := complementPair c
  let C := w (SixGaps.gap T s)
  let t := commonDepth p g c
  let M := maximalDepth p g c
  let d := C-2*M
  have tm : t ≤ M := (val_mem_bounds p g c 0).1.trans (val_mem_bounds p g c 0).2
  have CB : 3*M ≤ C := by
    obtain ⟨i,hi⟩ := maximal_attained p g c
    change M = rowDepth p g c i at hi
    let j := (indexPair s).1
    let l := (indexPair s).2
    have eq : SixGaps.gap T s = g i l^3-g i j^3 := by
      unfold SixGaps.gap
      change g 0 l^3-g 0 j^3 = _
      linarith only [AxialSearch.rectangle hg i 0 j l]
    have dv : π^(3*M) ∣ SixGaps.gap T s := by
      rw [eq, Nat.mul_comm, pow_mul, hi]
      exact dvd_sub (pow_dvd_pow_of_dvd (power_dvd (min_le_right (w (g i j)) _)) _)
        (pow_dvd_pow_of_dvd (power_dvd (min_le_left _ (w (g i l)))) _)
    exact depth_le (ResidualGapProduct.gap_pos (AxialSearch.transpose_grid hg) s).1.ne' dv
  have kr : π^(d+t) ∣ minor g := minor_credit hg hi h
  have val := gap_valuation hg hi h
  change w (SixGaps.gapProduct g) = w (unitSpacings g c)+C at val
  have dΔ : π^(d+t) ∣ SixGaps.gapProduct g := by
    apply power_dvd
    dsimp only [d]
    omega
  have dC : π^(d+t) ∣ captured g := Int.dvd_coe_gcd dΔ kr
  have cp : 0 < captured g := by
    unfold captured
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (minor g) (ResidualGapProduct.gapProduct_pos hg).ne'
  have leC := depth_le cp.ne' dC
  have fac := congrArg (padicValInt p) (residual_factor g)
  rw [padicValInt.mul cp.ne' (residual_pos hg).ne',val] at fac
  change w (residual g) ≤ w (unitSpacings g c)+2*M-t
  dsimp only [d] at leC
  omega

theorem residual_valuation_bound_rows {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {r : Fin 3} (h : ∀ i j, π ∣ g i j ↔ i ≠ r) :
    w (residual g) ≤ w (unitSpacings (SixGaps.transpose g) r) +
      2*maximalDepth p (SixGaps.transpose g) r-commonDepth p (SixGaps.transpose g) r := by
  rw [← WholeSquareLineResidual.residual_transpose g]
  exact residual_valuation_bound (AxialSearch.transpose_grid hg) hi (fun i j => h j i)

#print axioms unit_spacings_credit
#print axioms minor_credit
#print axioms residual_valuation_bound
#print axioms residual_valuation_bound_rows

end OMA.SemiMagicCubes.WholeSquareInertDoubleLine
