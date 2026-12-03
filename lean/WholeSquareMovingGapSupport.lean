import WholeSquareFibreJointBudget
import WholeSquarePerpendicularLabelHeight

/-! Height and finite-fibre transfers for prime support of reduced corner gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareMovingGapSupport
open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareFibreHeight
open WholeSquareFibreJointBudget (overlap overlap_exact overlap_saving)
open WholeSquareProjectiveUniform (normalize normalize_mem normalize_inj normalized withRow
  ShiftFiniteness fixed_row_finite tr tr_normalized)
open scoped BigOperators

/-- For a ratio n/d > 1 in lowest terms, the reduced cube gap is n³ − d³. -/
def reducedGap (q : ℚ) : ℕ := q.num.natAbs^3 - q.den^3

def gapSupport (q : ℚ) : Finset ℕ := (reducedGap q).primeFactors

private theorem axis_gt_one {g : Grid ℤ} (hg : g ∈ candidates) (i : Fin 4) :
    1 < axis g i := by
  have p : (0 : ℚ) < g 0 0 := by exact_mod_cast hg.1.2.1 0 0
  unfold axis
  rw [lt_div_iff₀ p, one_mul]
  fin_cases i
  · exact_mod_cast hg.1.2.2.1 0 (by decide : (0 : Fin 3) < 1)
  · exact_mod_cast hg.1.2.2.1 0 (by decide : (0 : Fin 3) < 2)
  · exact_mod_cast hg.1.2.2.2.1 0 (by decide : (0 : Fin 3) < 1)
  · exact_mod_cast hg.1.2.2.2.1 0 (by decide : (0 : Fin 3) < 2)

private theorem overlap_pos (g : Grid ℤ) : 0 < overlap g := by
  have d : 0 < WholeSquareFibreJointBudget.denominatorProduct g :=
    Finset.prod_pos fun i _ => (axis g i).den_pos
  rw [← overlap_exact] at d
  exact Nat.pos_of_ne_zero (right_ne_zero_of_mul d.ne')

/-- The overlap of the actual reduced denominators saves one logarithmic
term in the aggregate of the four individual height estimates. -/
theorem four_axis_log_budget {g : Grid ℤ} (hg : g ∈ candidates) :
    Real.log (Z g) + Real.log (overlap g : ℝ) <
      Real.log 2 / 3 + ∑ i : Fin 4, Real.log (Height.mulHeight₁ (axis g i)) := by
  have zp : 0 < Z g := by unfold Z; exact_mod_cast hg.1.2.1 2 2
  have ov : (0 : ℝ) < overlap g := by exact_mod_cast overlap_pos g
  have hp (i : Fin 4) : 0 < Height.mulHeight₁ (axis g i) :=
    zero_lt_one.trans_le (Height.one_le_mulHeight₁ _)
  have pd : 0 < ∏ i : Fin 4, Height.mulHeight₁ (axis g i) :=
    Finset.prod_pos fun i _ => hp i
  have h := Real.log_lt_log (mul_pos (pow_pos zp 3) (pow_pos ov 3)) (overlap_saving hg)
  rw [Real.log_mul (pow_pos zp 3).ne' (pow_pos ov 3).ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_pos pd 3).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_prod (fun i _ => (hp i).ne')] at h
  norm_num at h
  linarith

/-- External effective unit-equation estimate, with the height cost of
returning from the Eisenstein linear-factor ratio included explicitly. -/
def GapLogBound (E : Finset ℕ → ℝ) : Prop :=
  ∀ q : ℚ, 1 < q →
    Real.log (Height.mulHeight₁ q) ≤ E (gapSupport q) + Real.log 2

theorem support_log_budget {g : Grid ℤ} (hg : g ∈ candidates)
    {E : Finset ℕ → ℝ} (unitBound : GapLogBound E) :
    Real.log (Z g) + Real.log (overlap g : ℝ) <
      13*Real.log 2/3 + ∑ i : Fin 4, E (gapSupport (axis g i)) := by
  have sum := Finset.sum_le_sum (s := Finset.univ)
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => unitBound (axis g i) (axis_gt_one hg i))
  rw [Finset.sum_add_distrib] at sum
  simp at sum
  linarith only [four_axis_log_budget hg, sum]

theorem support_height_cutoff {g : Grid ℤ} (hg : g ∈ candidates)
    {E : Finset ℕ → ℝ} (unitBound : GapLogBound E) {ε B : ℝ} (ep : 0 < ε)
    (margin : (∑ i : Fin 4, E (gapSupport (axis g i))) - Real.log (overlap g : ℝ) ≤
      (1-ε)*Real.log (Z g)+B) :
    Z g < Real.exp ((B + 13*Real.log 2/3)/ε) := by
  have zp : 0 < Z g := by unfold Z; exact_mod_cast hg.1.2.1 2 2
  have h := support_log_budget hg unitBound
  apply (Real.log_lt_iff_lt_exp zp).mp
  apply (lt_div_iff₀ ep).mpr
  linarith

noncomputable def logPrimeProduct (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, max 1 (Real.log p)

/-- A bound for the product of truncated prime logarithms already confines
every prime to one finite interval, even when the support itself varies. -/
theorem prime_le_exp_log_product {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (mem : p ∈ S) :
    (p : ℝ) ≤ Real.exp (logPrimeProduct S) := by
  have ppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have prod : 1 ≤ ∏ q ∈ S.erase p, max 1 (Real.log q) :=
    Finset.one_le_prod fun _ _ => le_max_left _ _
  apply (Real.log_le_iff_le_exp ppos).mp
  calc
    Real.log p ≤ max 1 (Real.log p) := le_max_right _ _
    _ ≤ max 1 (Real.log p) * ∏ q ∈ S.erase p, max 1 (Real.log q) :=
      le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) prod
    _ = logPrimeProduct S := by
      exact Finset.mul_prod_erase S (fun q : ℕ => max 1 (Real.log q)) mem

theorem log_prime_product_mono {T S : Finset ℕ} (sub : T ⊆ S) :
    logPrimeProduct T ≤ logPrimeProduct S :=
  Finset.prod_le_prod_of_subset_of_one_le sub
    (fun _ _ => zero_le_one.trans (le_max_left _ _)) (fun _ _ _ => le_max_left _ _)

/-- Three prime ideals can come from two rational primes only if one
prime splits, so its rational logarithm carries the full threshold. -/
theorem two_prime_log_cost {S : Finset ℕ} {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S)
    (pq : p ≠ q) {L : ℝ} (lp : L ≤ Real.log p) (lq : L/2 ≤ Real.log q) (L0 : 0 ≤ L) :
    L^2 ≤ 2*logPrimeProduct S := by
  have sub : ({p,q} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff, hp, hq]
  have m := log_prime_product_mono sub
  simp [logPrimeProduct, pq] at m
  have h := mul_le_mul (lp.trans (le_max_right 1 _)) (lq.trans (le_max_right 1 _))
    (div_nonneg L0 (by norm_num)) (zero_le_one.trans (le_max_left _ _))
  unfold logPrimeProduct
  nlinarith only [m,h]

/-- If the three ideals come from three different rational primes, their
ordinary logarithms are each at least half the ideal threshold. -/
theorem three_prime_log_cost {S : Finset ℕ} {p q r : ℕ} (hp : p ∈ S) (hq : q ∈ S)
    (hr : r ∈ S) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) {L : ℝ}
    (lp : L/2 ≤ Real.log p) (lq : L/2 ≤ Real.log q) (lr : L/2 ≤ Real.log r) (L0 : 0 ≤ L) :
    L^3 ≤ 8*logPrimeProduct S := by
  have sub : ({p,q,r} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff, hp, hq, hr]
  have m := log_prime_product_mono sub
  simp [logPrimeProduct, pq, pr, qr] at m
  have nn : 0 ≤ L/2 := div_nonneg L0 (by norm_num)
  have h := mul_le_mul (lp.trans (le_max_right 1 _)) (lq.trans (le_max_right 1 _))
    nn (zero_le_one.trans (le_max_left _ _))
  have h' := mul_le_mul h (lr.trans (le_max_right 1 _)) nn
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (zero_le_one.trans (le_max_left _ _)))
  unfold logPrimeProduct
  nlinarith only [m,h']

/-- At the growing support threshold, either distribution of the three
large ideals bounds their third logarithm by the same upper envelope. -/
theorem third_ideal_log_envelope {W L U : ℝ} (W0 : 0 ≤ W) (U0 : 0 ≤ U)
    (small : 2*W ≤ U^2) (cost : L^2 ≤ 2*W ∨ L^3 ≤ 8*W) : L ≤ max 4 U := by
  by_contra! h
  have four := (le_max_left 4 U).trans_lt h
  have sq : U^2 < L^2 :=
    pow_lt_pow_left₀ ((le_max_right 4 U).trans_lt h) U0 (by decide)
  have large := small.trans_lt sq
  rcases cost with two | three
  · exact (not_lt_of_ge two) large
  have cube : 8*W < L^3 := by
    calc
      _ = (2*W)*4 := by ring
      _ < L^2*L := mul_lt_mul'' large four (mul_nonneg (by norm_num) W0) (by norm_num)
      _ = _ := by ring
  exact (not_lt_of_ge three) cube

/-- The gap itself only charges a prime at the scale of the square of the
larger reduced root. -/
theorem largest_prime_cost {A B p : ℤ} (ha : 0 < A) (ab : A < B)
    (prime : Prime p) (dv : p ∣ B^3-A^3) :
    p < 3*B^2 := by
  have split : p ∣ (B-A)*(B^2+B*A+A^2) := by
    rw [show (B-A)*(B^2+B*A+A^2) = B^3-A^3 by ring]
    exact dv
  have bp := ha.trans ab
  rcases prime.dvd_mul.mp split with lin | quad
  · have h := Int.le_of_dvd (sub_pos.mpr ab) lin
    have b : B ≤ B^2 := by nlinarith only [mul_nonneg bp.le (show 0 ≤ B-1 by omega)]
    linarith
  · have qp : 0 < B^2+B*A+A^2 := by positivity
    have h := Int.le_of_dvd qp quad
    nlinarith only [h, mul_pos bp (sub_pos.mpr ab),
      mul_pos (add_pos bp ha) (sub_pos.mpr ab)]

/-- A finite menu for the two ratios in one row suffices. The genus-two
finiteness premise is supplied by the existing fixed-first-row reduction. -/
theorem finite_first_row_menu (shiftFin : ShiftFiniteness) {T : Set ℚ} (fin : T.Finite) :
    {g ∈ normalized | g 0 1 ∈ T ∧ g 0 2 ∈ T}.Finite := by
  apply (fin.biUnion fun b _ => fin.biUnion fun c _ => fixed_row_finite shiftFin b c).subset
  rintro g ⟨⟨hg, one⟩, hb, hc⟩
  exact Set.mem_iUnion₂.mpr ⟨g 0 1, hb,
    Set.mem_iUnion₂.mpr ⟨g 0 2, hc, hg, one, rfl, rfl⟩⟩

/-- The same-axis pair may be chosen on either axis for each grid. -/
theorem finite_same_axis_menu (shiftFin : ShiftFiniteness) {T : Set ℚ} (fin : T.Finite) :
    {g ∈ candidates |
      (axis g 0 ∈ T ∧ axis g 1 ∈ T) ∨ (axis g 2 ∈ T ∧ axis g 3 ∈ T)}.Finite := by
  let R : Set (Grid ℚ) := {g ∈ normalized | g 0 1 ∈ T ∧ g 0 2 ∈ T}
  have f : R.Finite := finite_first_row_menu shiftFin fin
  apply Set.Finite.of_injOn (f := normalize) (ht := f.union (f.image tr))
  · rintro g ⟨hg, h | h⟩
    · exact Or.inl ⟨normalize_mem hg, h⟩
    · refine Or.inr ⟨tr (normalize g), ⟨tr_normalized (normalize_mem hg), h⟩, ?_⟩
      rfl
  · exact normalize_inj.mono fun _ h => h.1

/-- External effective height premise restricted to a bound on the largest
prime. The menu takes the finite rectangle of possible numerators and
denominators. -/
theorem finite_two_smooth_gaps (shiftFin : ShiftFiniteness) {P H : ℕ}
    (unitBound : ∀ q : ℚ, 1 < q →
      (∀ p ∈ gapSupport q, p ≤ P) → q.num.natAbs ≤ H ∧ q.den ≤ H) :
    let smooth (g : Grid ℤ) (i : Fin 4) := ∀ p ∈ gapSupport (axis g i), p ≤ P
    {g ∈ candidates | (smooth g 0 ∧ smooth g 1) ∨ (smooth g 2 ∧ smooth g 3)}.Finite := by
  let T := (fun x : ℕ × ℕ => (x.1 : ℚ)/x.2) ''
      (Set.Icc 0 H ×ˢ Set.Icc 0 H)
  have tf : T.Finite := ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _
  have mem (q : ℚ) (hq : 1 < q) (hs : ∀ p ∈ gapSupport q, p ≤ P) : q ∈ T := by
    have bounds := unitBound q hq hs
    have num : 0 ≤ q.num := Rat.num_nonneg.mpr (zero_le_one.trans hq.le)
    refine ⟨(q.num.natAbs,q.den), ⟨⟨Nat.zero_le _,bounds.1⟩,⟨Nat.zero_le _,bounds.2⟩⟩, ?_⟩
    change (q.num.natAbs : ℚ)/q.den = q
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg num]
    exact q.num_div_den
  apply (finite_same_axis_menu shiftFin tf).subset
  rintro g ⟨hg, h | h⟩
  exacts [⟨hg, Or.inl ⟨mem _ (axis_gt_one hg _) h.1, mem _ (axis_gt_one hg _) h.2⟩⟩,
    ⟨hg, Or.inr ⟨mem _ (axis_gt_one hg _) h.1, mem _ (axis_gt_one hg _) h.2⟩⟩]

/-- All supports with a fixed largest-prime cap occur in a fixed powerset. -/
theorem uniform_support_cap (E : Finset ℕ → ℝ) (P : ℕ) :
    ∃ B : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, p ≤ P) → E S ≤ B := by
  let supports := (Finset.range (P+1)).powerset
  obtain ⟨B, bound⟩ := (supports.finite_toSet.image E).bddAbove
  refine ⟨B, fun S h => bound ?_⟩
  exact ⟨S, Finset.mem_powerset.mpr (fun p hp => Finset.mem_range.mpr (by
    have le := h p hp
    omega)), rfl⟩

/-- A fixed bound on the product of prime logarithms gives a uniform
height cutoff even if each grid has its own support. -/
theorem four_gaps_log_product_bounded {E : Finset ℕ → ℝ} (unitBound : GapLogBound E) (W : ℝ) :
    ∃ H : ℝ, ∀ g ∈ candidates,
      (∀ i : Fin 4, logPrimeProduct (gapSupport (axis g i)) ≤ W) → Z g < H := by
  obtain ⟨P, p⟩ := exists_nat_ge (Real.exp W)
  obtain ⟨B, bound⟩ := uniform_support_cap E P
  refine ⟨Real.exp (4*B + 13*Real.log 2/3), fun g hg hw => ?_⟩
  have e (i : Fin 4) : E (gapSupport (axis g i)) ≤ B := by
    apply bound
    intro q hq
    have prim := (Nat.mem_primeFactors.mp hq).1
    exact_mod_cast (prime_le_exp_log_product prim hq).trans ((Real.exp_le_exp.mpr (hw i)).trans p)
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => e i)
  simp at s
  have ovn : 1 ≤ overlap g := overlap_pos g
  have ov : (1 : ℝ) ≤ overlap g := by exact_mod_cast ovn
  simpa using support_height_cutoff hg unitBound (ε := 1) (B := 4*B) (by norm_num) (by
    simp only [sub_self, zero_mul, zero_add]
    linarith only [s, Real.log_nonneg ov])

/-- A finite unit-equation menu counts full primitive grids over the
given support via the four original normalized corner ratios. -/
theorem count_grids_over_support (S : Finset ℕ)
    (fin : {q : ℚ | 1 < q ∧ gapSupport q ⊆ S}.Finite) :
    let G := {g ∈ candidates | ∀ i : Fin 4, gapSupport (axis g i) ⊆ S}
    G.Finite ∧ G.ncard ≤ {q : ℚ | 1 < q ∧ gapSupport q ⊆ S}.ncard^4 := by
  let G := {g ∈ candidates | ∀ i : Fin 4, gapSupport (axis g i) ⊆ S}
  let T := {q : ℚ | 1 < q ∧ gapSupport q ⊆ S}
  let code (g : Grid ℤ) := (axis g 0, axis g 1, axis g 2, axis g 3)
  have maps : Set.MapsTo code G (T ×ˢ (T ×ˢ (T ×ˢ T))) := by
    rintro g ⟨hg, hs⟩
    exact ⟨⟨axis_gt_one hg 0, hs 0⟩, ⟨axis_gt_one hg 1, hs 1⟩,
      ⟨axis_gt_one hg 2, hs 2⟩, ⟨axis_gt_one hg 3, hs 3⟩⟩
  have inj : Set.InjOn code G := by
    intro g hg h hh e
    apply WholeSquarePerpendicularLabel.anchored_axes_injective hg.1 hh.1
    · intro j
      fin_cases j
      · exact (normalize_mem hg.1).2.trans (normalize_mem hh.1).2.symm
      · exact congrArg Prod.fst e
      · exact congrArg (fun x => x.2.1) e
    · intro i
      fin_cases i
      · exact (normalize_mem hg.1).2.trans (normalize_mem hh.1).2.symm
      · exact congrArg (fun x => x.2.2.1) e
      · exact congrArg (fun x => x.2.2.2) e
  have product := fin.prod (fin.prod (fin.prod fin))
  refine ⟨product.of_injOn maps inj, ?_⟩
  calc
    _ ≤ (T ×ˢ (T ×ˢ (T ×ˢ T))).ncard := Set.ncard_le_ncard_of_injOn _ maps inj product
    _ = _ := by simp only [Set.ncard_prod]; ring

#print axioms four_axis_log_budget
#print axioms support_log_budget
#print axioms support_height_cutoff
#print axioms prime_le_exp_log_product
#print axioms log_prime_product_mono
#print axioms two_prime_log_cost
#print axioms three_prime_log_cost
#print axioms third_ideal_log_envelope
#print axioms largest_prime_cost
#print axioms finite_first_row_menu
#print axioms finite_same_axis_menu
#print axioms finite_two_smooth_gaps
#print axioms uniform_support_cap
#print axioms four_gaps_log_product_bounded
#print axioms count_grids_over_support
end OMA.SemiMagicCubes.WholeSquareMovingGapSupport
