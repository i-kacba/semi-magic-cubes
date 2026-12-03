import WholeSquareNineCornerCharts
import WholeSquarePhysicalScale
import WholeSquareAdaptiveLineRadical

/-! The exact gcd of the six transversals of a 3×3 residual array. -/
namespace OMA.SemiMagicCubes.WholeSquareResidualMatching

open ResearchClaims PrimitiveRoots WholeSquarePhysicalScale
open WholeSquareAdaptiveLineRadical (rowLine)
open scoped BigOperators

abbrev I := Fin 3
abbrev Cell := I × I
abbrev Perm := Equiv.Perm I

def residual (g : Grid ℤ) : Grid ℕ := crossGcd g

def chart (a : Grid ℕ) (i j : I) : ℕ :=
  WholeSquareNineCornerCharts.scale (fun r c => (a r c : ℤ)) i j

theorem chart_dvd_iff (a : Grid ℕ) (i j : I) (d : ℕ) :
    d ∣ chart a i j ↔ ∀ r c, r ≠ i → c ≠ j → d ∣ a r c := by
  unfold chart
  rw [WholeSquareNineCornerCharts.scale_dvd_iff]
  simp only [Int.natCast_dvd_natCast]

theorem chart_pos {a : Grid ℕ} (pos : ∀ i j, 0<a i j) (i j : I) : 0<chart a i j := by
  unfold chart WholeSquareNineCornerCharts.scale
  simpa only [Int.natAbs_natCast] using Nat.gcd_pos_of_pos_left _
    (pos (WholeSquareNineCornerCharts.left i) (WholeSquareNineCornerCharts.left j))

def entryProduct (a : Grid ℕ) (σ : Perm) : ℕ := ∏ i : I, a i (σ i)
def common (a : Grid ℕ) : ℕ := (Finset.univ : Finset Perm).gcd (entryProduct a)
def chartProduct (a : Grid ℕ) : ℕ := ∏ x : Cell, chart a x.1 x.2

private abbrev blocked (u : Grid Bool) (i j : I) : Prop :=
  ∀ r c, r≠i → c≠j → u r c=false

private abbrev rowHits (u : Grid Bool) : Prop := ∀ i, ∃ j, u i j=true
private abbrev colHits (u : Grid Bool) : Prop := ∀ j, ∃ i, u i j=true

set_option maxHeartbeats 0 in
private theorem matching_or_block :
    ∀ u : Grid Bool, rowHits u → colHits u →
      (∃ σ : Perm, ∀ i, u i (σ i)=true) ∨ ∃ i j, blocked u i j := by
  simp only [rowHits,colHits,blocked]
  decide +kernel

set_option maxHeartbeats 0 in
/-- All four arms are forced to be units by the row and column conditions.
A matching through any prescribed corner uses two of those arms. -/
private theorem arm_matching :
    ∀ u : Grid Bool, rowHits u → colHits u →
      ∀ i j, blocked u i j → ∀ r c, r≠i → c≠j →
        ∃ σ : Perm, σ r=c ∧ ∀ t, t≠r → u t (σ t)=true := by
  simp only [rowHits,colHits,blocked]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem distinct_blocks :
    ∀ u : Grid Bool, rowHits u → colHits u →
      ∀ i j r c, blocked u i j → blocked u r c → i=r ∧ j=c := by
  simp only [rowHits,colHits,blocked]
  decide +kernel

private theorem matching_hits_corner (σ : Perm) (i j : I) :
    ∃ r, r≠i ∧ σ r≠j := by
  by_contra! h
  have t : ∀ r : I, r ≠ i → σ r = j := fun r hr => h r hr
  let l := WholeSquareNineCornerCharts.left i
  let r := WholeSquareNineCornerCharts.right i
  have lh : l≠i := by fin_cases i <;> decide
  have rh : r≠i := by fin_cases i <;> decide
  have lr : l≠r := by fin_cases i <;> decide
  exact lr (σ.injective ((t l lh).trans (t r rh).symm))

private def unitTable (a : Grid ℕ) (p : ℕ) : Grid Bool := fun i j => decide (¬p∣a i j)

private theorem unit_rows {a : Grid ℕ} {p : ℕ} (h : ∀ i, ∃ j, ¬p∣a i j) :
    rowHits (unitTable a p) := by simpa [rowHits,unitTable] using h

private theorem unit_cols {a : Grid ℕ} {p : ℕ} (h : ∀ j, ∃ i, ¬p∣a i j) :
    colHits (unitTable a p) := by simpa [colHits,unitTable] using h

private theorem block_iff (a : Grid ℕ) (p : ℕ) (i j : I) :
    blocked (unitTable a p) i j ↔ p∣chart a i j := by
  simp [blocked,unitTable,chart_dvd_iff]

/-- Every prime power in the common transversal divisor comes from
one complementary rectangle, at its full corner gcd depth. -/
theorem prime_power_iff {a : Grid ℕ} {p n : ℕ} (hp : p.Prime) (hn : 0<n)
    (rr : ∀ i, ∃ j, ¬p∣a i j) (cc : ∀ j, ∃ i, ¬p∣a i j) :
    p^n ∣ common a ↔ ∃ i j, p^n ∣ chart a i j := by
  have univ : ∀ σ : Perm, common a ∣ entryProduct a σ :=
    fun σ => Finset.gcd_dvd (Finset.mem_univ σ)
  constructor
  · intro h
    rcases matching_or_block (unitTable a p) (unit_rows rr) (unit_cols cc) with yes|no
    · obtain ⟨σ,s⟩ := yes
      have uu : ∀ i : I, ¬p∣a i (σ i) := by simpa [unitTable] using s
      have d : p∣entryProduct a σ := (dvd_pow_self _ hn.ne').trans (h.trans (univ σ))
      unfold entryProduct at d
      exact False.elim (hp.prime.not_dvd_finsetProd (fun i _ => uu i) d)
    · obtain ⟨i,j,b⟩ := no
      refine ⟨i,j,(chart_dvd_iff a i j _).mpr ?_⟩
      intro r c hr hc
      obtain ⟨σ,sc,us⟩ := arm_matching (unitTable a p) (unit_rows rr) (unit_cols cc) i j b r c hr hc
      have rem : ¬p ∣ ∏ t ∈ Finset.univ.erase r, a t (σ t) := by
        apply hp.prime.not_dvd_finsetProd
        intro t ht
        simpa [unitTable] using us t (Finset.mem_erase.mp ht).1
      have co : (p^n).Coprime (∏ t ∈ Finset.univ.erase r, a t (σ t)) :=
        (hp.coprime_iff_not_dvd.mpr rem).pow_left n
      have d := h.trans (univ σ)
      unfold entryProduct at d
      rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ r),sc] at d
      exact co.dvd_of_dvd_mul_left d
  · rintro ⟨i,j,h⟩
    apply Finset.dvd_gcd
    intro σ _
    obtain ⟨r,hr,hc⟩ := matching_hits_corner σ i j
    exact ((chart_dvd_iff a i j _).mp h r _ hr hc).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))

theorem charts_pairwise {a : Grid ℕ}
    (rr : ∀ p : ℕ, p.Prime → ∀ i, ∃ j, ¬p∣a i j)
    (cc : ∀ p : ℕ, p.Prime → ∀ j, ∃ i, ¬p∣a i j)
    {x y : Cell} (ne : x≠y) : Nat.Coprime (chart a x.1 x.2) (chart a y.1 y.2) := by
  apply Nat.coprime_of_dvd
  intro p hp hx hy
  have bx := (block_iff a p x.1 x.2).mpr hx
  have by' := (block_iff a p y.1 y.2).mpr hy
  obtain ⟨ei,ej⟩ := distinct_blocks (unitTable a p) (unit_rows (rr p hp)) (unit_cols (cc p hp))
    x.1 x.2 y.1 y.2 bx by'
  exact ne (Prod.ext ei ej)

theorem common_pos {a : Grid ℕ} (pos : ∀ i j, 0<a i j) : 0<common a := by
  apply Nat.pos_of_ne_zero
  intro h
  have d : common a ∣ entryProduct a 1 := Finset.gcd_dvd (Finset.mem_univ _)
  rw [h] at d
  exact (Finset.prod_pos (fun i _ => pos i ((1:Perm) i))).ne' (Nat.eq_zero_of_zero_dvd d)

/-- Pairwise coprime chart contents give the exact common product. -/
theorem common_eq_charts {a : Grid ℕ} (pos : ∀ i j, 0<a i j)
    (rr : ∀ p : ℕ, p.Prime → ∀ i, ∃ j, ¬p∣a i j)
    (cc : ∀ p : ℕ, p.Prime → ∀ j, ∃ i, ¬p∣a i j) :
    common a = chartProduct a := by
  have pp : 0<chartProduct a := Finset.prod_pos fun w _ => chart_pos pos w.1 w.2
  have cp := common_pos pos
  apply Nat.dvd_antisymm
  · apply (Nat.factorization_le_iff_dvd cp.ne' pp.ne').mp
    intro p
    by_cases hp : p.Prime
    · let n := (common a).factorization p
      by_cases hn : 0<n
      · have d : p^n ∣ common a := (hp.pow_dvd_iff_le_factorization cp.ne').mpr le_rfl
        obtain ⟨i,j,h⟩ := (prime_power_iff hp hn (rr p hp) (cc p hp)).mp d
        exact (hp.pow_dvd_iff_le_factorization pp.ne').mp
          (h.trans (Finset.dvd_prod_of_mem (fun x : Cell => chart a x.1 x.2) (Finset.mem_univ (i,j))))
      · change n ≤ _
        omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  · unfold chartProduct
    apply Fintype.prod_dvd_of_isRelPrime
    · intro x y ne
      exact Nat.coprime_iff_isRelPrime.mp (charts_pairwise rr cc ne)
    · intro w
      apply Finset.dvd_gcd
      intro σ _
      obtain ⟨r,hr,hc⟩ := matching_hits_corner σ w.1 w.2
      exact ((chart_dvd_iff a _ _ _).mp dvd_rfl r _ hr hc).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))

theorem unit_in_row {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime)
    (i : I) : ∃ j, ¬p∣rowRoot g i j := by
  by_contra! h
  have e (j : I) : g i j = (rowScale g i:ℤ)*(rowRoot g i j:ℤ) := (rowLine hg i).eq j
  have d (j : I) : rowScale g i*p ∣ (g i j).natAbs := by
    rw [e,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact mul_dvd_mul dvd_rfl (h j)
  have pay : rowScale g i*p ∣ rowScale g i :=
    Nat.dvd_gcd (d 0) (Nat.dvd_gcd (d 1) (d 2))
  have sp : 0<rowScale g i := by
    exact_mod_cast (show (0:ℤ)<(rowScale g i:ℤ) from (rowLine hg i).pos)
  have lt := Nat.mul_lt_mul_of_pos_left hp.one_lt sp
  rw [mul_one] at lt
  exact lt.not_ge (Nat.le_of_dvd sp pay)

theorem residual_rows {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime)
    (i : I) : ∃ j, ¬p∣residual g i j := by
  obtain ⟨j,h⟩ := unit_in_row hg hp i
  exact ⟨j,fun d => h (d.trans (Nat.gcd_dvd_left ..))⟩

theorem residual_cols {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ} (hp : p.Prime)
    (j : I) : ∃ i, ¬p∣residual g i j := by
  obtain ⟨i,h⟩ := unit_in_row (AxialSearch.transpose_grid hg) hp j
  exact ⟨i,fun d => h (d.trans (Nat.gcd_dvd_right ..))⟩

theorem residual_pos {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) : 0<residual g i j := by
  have nz := Int.natAbs_pos.mpr (hg.2.1 i j).ne'
  rw [cell_factors hg prim i j] at nz
  exact Nat.pos_of_mul_pos_left nz

theorem residual_common_eq_charts {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    common (residual g) = chartProduct (residual g) :=
  common_eq_charts (residual_pos hg prim) (fun _ hp => residual_rows hg hp)
    (fun _ hp => residual_cols hg hp)

#print axioms prime_power_iff
#print axioms charts_pairwise
#print axioms common_eq_charts
#print axioms residual_common_eq_charts

end OMA.SemiMagicCubes.WholeSquareResidualMatching
