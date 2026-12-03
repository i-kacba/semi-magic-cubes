import WholeSquareDoubleLineCofactorAspect
import WholeSquareRamifiedNonunitsFour
import WholeSquareRowProductCredit
import WholeSquareThreeMixed

/-! Root-step accounting at the ramified prime and the contribution of the mixed minor. -/
namespace OMA.SemiMagicCubes.WholeSquareRamifiedCofactor

open ResearchClaims WholeSquareMixedMinor WholeSquareMixedDivisors WholeSquareLocalGapContent
open WholeSquareLineContentHeight WholeSquarePairContentHeight
open WholeSquareDoubleLineCofactorAspect WholeSquareTwoAgreementResidual

local notation "v" => padicValInt 3

def step (g : Grid ℤ) (r j : Fin 3) : ℤ :=
  g (indexPair r).2 j - g (indexPair r).1 j

theorem ordered (r : Fin 3) : (indexPair r).1 < (indexPair r).2 := by decide +revert

theorem step_pos {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    0 < step g r j := sub_pos.mpr (hg.2.2.2.1 j (ordered r))

theorem axis_prod (g : Grid ℤ) : (∏ r : Fin 3, ∏ j : Fin 3, step g r j) = allRootSteps g :=
  Fin.prod_univ_three _

theorem steps_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < rootSteps g := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) : 0 < allRootSteps f := by
    rw [← axis_prod]
    exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => step_pos hf i j
  exact mul_pos (axis hg) (axis (AxialSearch.transpose_grid hg))

private theorem val_product {ι : Type} (S : Finset ι) (f : ι → ℤ)
    (nz : ∀ i ∈ S, f i ≠ 0) :
    (∏ i ∈ S, f i) ≠ 0 ∧ v (∏ i ∈ S, f i) = ∑ i ∈ S, v (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ind =>
    have i0 := nz i (Finset.mem_insert_self _ _)
    have h := ind (fun j hj => nz j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValInt.mul i0 h.1, h.2]
    exact ⟨mul_ne_zero i0 h.1,rfl⟩

theorem val_axis {g : Grid ℤ} (hg : SortedRootGrid g) :
    allRootSteps g ≠ 0 ∧ v (allRootSteps g) = ∑ r : Fin 3, ∑ j : Fin 3, v (step g r j) := by
  rw [← axis_prod]
  have each (r) := val_product Finset.univ (step g r) (fun j _ => (step_pos hg r j).ne')
  obtain ⟨nz,w⟩ := val_product Finset.univ (fun r => ∏ j, step g r j) (fun r _ => (each r).1)
  exact ⟨nz,w.trans (Finset.sum_congr rfl fun r _ => (each r).2)⟩

theorem val_steps {g : Grid ℤ} (hg : SortedRootGrid g) :
    v (rootSteps g) = v (allRootSteps g)+v (allRootSteps (SixGaps.transpose g)) :=
  padicValInt.mul (val_axis hg).1 (val_axis (AxialSearch.transpose_grid hg)).1

theorem gap_at {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    SixGaps.gap g r = g (indexPair r).2 j^3-g (indexPair r).1 j^3 := by
  unfold SixGaps.gap
  linarith only [AxialSearch.rectangle hg (indexPair r).1 (indexPair r).2 0 j]

def edgeDepth (g : Grid ℤ) (r j : Fin 3) : ℕ :=
  min (v (g (indexPair r).1 j)) (v (g (indexPair r).2 j))

theorem edge_floor {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    let a := edgeDepth g r j
    let d := v (step g r j)
    let e := v (SixGaps.gap g r)
    a ≤ d ∧ d+2*a ≤ e ∧ e ≤ d+2*a+1 := by
  let i := (indexPair r).1
  let k := (indexPair r).2
  have h := hg.2.2.2.1 j (ordered r)
  have ex := cube_sub_val (hg.2.1 k j).ne' (hg.2.1 i j).ne' h.ne'
  rw [← gap_at hg r j, min_comm] at ex
  have d := NonunitGapDeterminant.min_le_diff (p := 3) h.ne
  have lead := sameLead_le_one (g k j) (g i j)
  change edgeDepth g r j ≤ v (step g r j) at d
  change v (SixGaps.gap g r) = v (step g r j)+2*edgeDepth g r j+sameLead (g k j) (g i j) at ex
  dsimp only
  omega

theorem depth_le {z : ℤ} (nz : z ≠ 0) {n : ℕ} (h : (3 : ℤ)^n ∣ z) : n ≤ v z :=
  ((padicValInt_dvd_iff _ _).mp h).resolve_left nz

theorem depth_dvd {z : ℤ} {n : ℕ} (h : n ≤ v z) : (3 : ℤ)^n ∣ z :=
  (pow_dvd_pow _ h).trans (padicValInt_dvd _)

theorem minor_transpose (g : Grid ℤ) : minor (SixGaps.transpose g) = minor g := by
  simp only [minor, m, SixGaps.transpose]
  ring

theorem det_transpose (g : Grid ℤ) :
    (Matrix.of (SixGaps.transpose g)).det = (Matrix.of g).det :=
  Matrix.det_transpose _

theorem steps_transpose (g : Grid ℤ) : rootSteps (SixGaps.transpose g) = rootSteps g :=
  mul_comm _ _

theorem mixed_eq_steps (g : Grid ℤ) (i j : Fin 3) : (rect g i j).mixed =
    step g i (indexPair j).1-step g i (indexPair j).2 := by
  unfold rect box Corners.mixed step
  ring

theorem mixed_transpose (g : Grid ℤ) (i j : Fin 3) :
    (rect (SixGaps.transpose g) i j).mixed = (rect g j i).mixed := by
  unfold rect box Corners.mixed SixGaps.transpose
  ring

/-- A fixed pair of rows supplies one factor to the mixed minor. A common
factor of all the mixed differences supplies the other. -/
theorem minor_credit {g : Grid ℤ} (r : Fin 3) {N T : ℤ}
    (strong : ∀ j, N ∣ step g r j) (common : ∀ i j, T ∣ (rect g i j).mixed) :
    N*T ∣ minor g := by
  have strong' (j : Fin 3) : N ∣ (rect g r j).mixed := by
    rw [mixed_eq_steps]
    exact dvd_sub (strong _) (strong _)
  have left (i j l : Fin 3) : N*T ∣ (rect g r j).mixed*(rect g i l).mixed :=
    mul_dvd_mul (strong' _) (common _ _)
  have right (i j l : Fin 3) : N*T ∣ (rect g i l).mixed*(rect g r j).mixed :=
    mul_comm ((rect g r j).mixed) _ ▸ left i j l
  let pick : Fin 3 → Fin 3 := ![0,0,1]
  rw [← all_minors_eq g (pick r) 0]
  fin_cases r
  · exact dvd_sub (left 1 0 1) (left 1 1 0)
  · exact dvd_sub (right 0 1 0) (right 0 0 1)
  · exact dvd_sub (right 0 1 0) (right 0 0 1)

theorem minor_gap_credit {g : Grid ℤ} (hg : SortedRootGrid g) (r : Fin 3) :
    v (SixGaps.gap g r)/3 ≤ v (minor g) := by
  apply depth_le (minor_pos_int hg).ne'
  simpa only [mul_one] using minor_credit r
    (N := (3 : ℤ)^(v (SixGaps.gap g r)/3)) (T := 1)
    (fun j => depth_dvd (by have := edge_floor hg r j; omega)) (fun _ _ => one_dvd _)

abbrev OpenEdge (z : Fin 3 → Fin 3 → Prop) (r j : Fin 3) : Prop :=
  ¬ z (indexPair r).1 j ∨ ¬ z (indexPair r).2 j

/-- At most one pair on this axis has only one edge with a unit endpoint. -/
abbrev AxisLayout (z : Fin 3 → Fin 3 → Prop) : Prop :=
  ∃ q : Fin 3, (∀ r, ∃ j, OpenEdge z r j) ∧
    ∀ r ≠ q, ∃ j k, j ≠ k ∧ OpenEdge z r j ∧ OpenEdge z r k

theorem sum_reorder (f : Fin 3 → ℕ) {a b c : Fin 3} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (∑ j, f j) = f a+f b+f c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [Fin.sum_univ_three] <;> omega

private theorem other_two : ∀ a : Fin 3, ∃ b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide
private theorem third : ∀ a b : Fin 3, ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by decide

/-- An exceptional pair spends one copy of the minor valuation. All other
pairs cost only the bounded leading-digit correction. -/
theorem normal_axis_bound {g : Grid ℤ} (hg : SortedRootGrid g)
    (layout : AxisLayout (fun i j => (3 : ℤ) ∣ g i j)) :
    2*(∑ r, v (SixGaps.gap g r)) ≤ v (allRootSteps g)+v (minor g)+9 := by
  obtain ⟨q,one,two⟩ := layout
  let e (r : Fin 3) := v (SixGaps.gap g r)
  let W (r : Fin 3) := ∑ j, v (step g r j)
  have open_bound {r j : Fin 3}
      (h : OpenEdge (fun i j => (3 : ℤ) ∣ g i j) r j) : e r ≤ v (step g r j)+1 := by
    have d := (edge_floor hg r j).2.2
    have dz : edgeDepth g r j=0 := by
      rcases h with l | h
      · simp [edgeDepth,padicValInt.eq_zero_of_not_dvd l]
      · simp [edgeDepth,padicValInt.eq_zero_of_not_dvd h]
    rw [dz] at d
    dsimp [e]
    omega
  have B (r : Fin 3) : 2*e r ≤ W r + 3 + (if r=q then v (minor g) else 0) := by
    by_cases h : r=q
    · obtain ⟨a,ha⟩ := one r
      obtain ⟨b,c,ab,ac,bc⟩ := other_two a
      rw [if_pos h, show W r = _ from sum_reorder _ ab ac bc]
      have ea := open_bound ha
      have eb := edge_floor hg r b
      have ec := edge_floor hg r c
      have k := minor_gap_credit hg r
      change e r/3 ≤ v (minor g) at k
      dsimp [e] at *
      omega
    · obtain ⟨a,b,ab,ha,hb⟩ := two r h
      obtain ⟨c,ac,bc⟩ := third a b
      rw [if_neg h, show W r = _ from sum_reorder _ ab ac bc]
      have ea := open_bound ha
      have eb := open_bound hb
      omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun r _ => B r)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  have s : (∑ r : Fin 3, if r=q then v (minor g) else 0)=v (minor g) := by simp
  rw [s, show (∑ _ : Fin 3, (3:ℕ))=9 by decide +kernel] at h
  exact (by simpa only [← (val_axis hg).2, e,W,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)

theorem after_inert_val_le {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    v (afterInert g S) ≤ v (SixGaps.gapProduct g) -
      (v (minor g)+v (Matrix.of g).det) := by
  have a : afterInert g S ∣ cofactor g S := ⟨_, (after_inert_factor g S).symm⟩
  have b : v (afterInert g S) ≤ v (cofactor g S) :=
    depth_le (WholeSquareCubicCofactor.pos hg S).ne' ((padicValInt_dvd _).trans a)
  have c := WholeSquareRowProduct.cofactor_val_le (p := 3) hg S
  rw [padicValInt.mul (RootDeterminant.det_pos_int hg).ne' (minor_pos_int hg).ne'] at c
  exact b.trans (by simpa only [Nat.add_comm] using c)

theorem normal_grid_budget {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ)
    (rows : AxisLayout (fun i j => (3 : ℤ) ∣ g i j))
    (cols : AxisLayout (fun i j => (3 : ℤ) ∣ g j i)) :
    2*v (afterInert g S) ≤ v (rootSteps g)+18 := by
  have a := normal_axis_bound hg rows
  have b := normal_axis_bound (g := SixGaps.transpose g) (AxialSearch.transpose_grid hg) cols
  rw [minor_transpose] at b
  have q := after_inert_val_le hg S
  have val := ResidualGapProduct.val_gapProduct hg 3
  change v (SixGaps.gapProduct g) = (∑ r, v (SixGaps.gap g r)) +
    (∑ r, v (SixGaps.gap (SixGaps.transpose g) r)) at val
  have steps := val_steps hg
  omega

#print axioms edge_floor
#print axioms minor_credit
#print axioms normal_grid_budget

end OMA.SemiMagicCubes.WholeSquareRamifiedCofactor
