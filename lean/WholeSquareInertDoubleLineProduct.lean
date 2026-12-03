import WholeSquareInertDoubleLineCoverage

/-! A finite integral divisor for the inert part left on double lines. -/
namespace OMA.SemiMagicCubes.WholeSquareInertDoubleLine

open ResearchClaims WholeSquareMixedVandermonde
open WholeSquareRamifiedNonunits (complementPair)

def rowContent (g : Grid ℤ) (c i : Fin 3) : ℤ :=
  Int.gcd (g i (indexPair (complementPair c)).1)
    (g i (indexPair (complementPair c)).2)

def lineContent (g : Grid ℤ) (c : Fin 3) : ℤ :=
  Int.gcd (rowContent g c 0) (Int.gcd (rowContent g c 1) (rowContent g c 2) : ℤ)

def columnCharge (g : Grid ℤ) (c : Fin 3) : ℤ :=
  unitSpacings g c * Finset.univ.lcm fun i : Fin 3 => (rowContent g c i)^2 / lineContent g c

/-- Only six charges are needed, one for each possible marked unit line. -/
noncomputable def doubleLineBudget (g : Grid ℤ) : ℤ :=
  Finset.univ.lcm fun a : Bool × Fin 3 =>
    columnCharge (if a.1 then SixGaps.transpose g else g) a.2

private theorem row_content_pos {g : Grid ℤ} (hg : SortedRootGrid g) (c i : Fin 3) :
    0 < rowContent g c i := by
  unfold rowContent
  exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (hg.2.1 i _).ne'

private theorem line_content_pos {g : Grid ℤ} (hg : SortedRootGrid g) (c : Fin 3) :
    0 < lineContent g c := by
  unfold lineContent
  exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (row_content_pos hg c 0).ne'

private theorem line_dvd_row (g : Grid ℤ) (c i : Fin 3) :
    lineContent g c ∣ rowContent g c i := by
  obtain rfl | rfl | rfl : i=0 ∨ i=1 ∨ i=2 := by omega
  · exact Int.gcd_dvd_left _ _
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)

variable {p : ℕ} [hp : Fact p.Prime]
local notation "w" => padicValInt p
local notation "π" => (p : ℤ)

private theorem depth_le {z : ℤ} (hz : z ≠ 0) {n : ℕ} (dv : π^n ∣ z) : n ≤ w z :=
  ((padicValInt_dvd_iff _ _).mp dv).resolve_left hz

omit hp in
private theorem power_dvd {z : ℤ} {n : ℕ} (h : n ≤ w z) : π^n ∣ z :=
  (pow_dvd_pow _ h).trans (padicValInt_dvd _)

private theorem val_gcd {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (Int.gcd x y : ℤ) = min (w x) (w y) := by
  have hc : (Int.gcd x y : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left y hx).ne'
  apply le_antisymm
  · exact le_min (depth_le hx ((padicValInt_dvd (Int.gcd x y : ℤ)).trans (Int.gcd_dvd_left _ _)))
      (depth_le hy ((padicValInt_dvd (Int.gcd x y : ℤ)).trans (Int.gcd_dvd_right _ _)))
  · exact depth_le hc (Int.dvd_coe_gcd (power_dvd (min_le_left _ _)) (power_dvd (min_le_right _ _)))

private theorem val_row_content {g : Grid ℤ} (hg : SortedRootGrid g) (c i : Fin 3) :
    w (rowContent g c i) = rowDepth p g c i :=
  val_gcd (hg.2.1 i _).ne' (hg.2.1 i _).ne'

private theorem val_line_content {g : Grid ℤ} (hg : SortedRootGrid g) (c : Fin 3) :
    w (lineContent g c) = commonDepth p g c := by
  have e : (Int.gcd (rowContent g c 1) (rowContent g c 2) : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left _ (row_content_pos hg c 1).ne').ne'
  unfold lineContent commonDepth
  rw [val_gcd (row_content_pos hg c 0).ne' e,
    val_gcd (row_content_pos hg c 1).ne' (row_content_pos hg c 2).ne',
    val_row_content hg c 0, val_row_content hg c 1, val_row_content hg c 2]

private theorem val_charge_term {g : Grid ℤ} (hg : SortedRootGrid g) (c i : Fin 3) :
    w ((rowContent g c i)^2 / lineContent g c) = 2*rowDepth p g c i - commonDepth p g c := by
  let a := rowContent g c i
  let b := lineContent g c
  let q := a^2/b
  have az : a ≠ 0 := (row_content_pos hg c i).ne'
  have bz : b ≠ 0 := (line_content_pos hg c).ne'
  have e : b*q = a^2 := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel ((line_dvd_row g c i).trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
  have qz : q ≠ 0 := fun h => (pow_ne_zero 2 az) (by rw [← e,h,mul_zero])
  have v := congrArg (padicValInt p) e
  rw [padicValInt.mul bz qz, WholeSquareBlackboard.padicValInt_pow az,
    show w a = rowDepth p g c i from val_row_content hg c i,
    show w b = commonDepth p g c from val_line_content hg c] at v
  change w q = _
  omega

theorem double_column_prime_power_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    {c : Fin 3} (h : DoubleColumn p g c) :
    π^w (residual g) ∣ columnCharge g c := by
  let M := maximalDepth p g c
  let t := commonDepth p g c
  have hiM : ∃ i : Fin 3, M = rowDepth p g c i := by
    dsimp only [M, maximalDepth]
    rcases max_choice (rowDepth p g c 0) (max (rowDepth p g c 1) (rowDepth p g c 2)) with e | e
    · exact ⟨0,e⟩
    · rcases max_choice (rowDepth p g c 1) (rowDepth p g c 2) with f | f
      · exact ⟨1,e.trans f⟩
      · exact ⟨2,e.trans f⟩
  have tm : t ≤ M := by dsimp [t,M,commonDepth,maximalDepth]; omega
  have bound := residual_valuation_bound hg hi h
  change w (residual g) ≤ w (unitSpacings g c)+2*M-t at bound
  refine (pow_dvd_pow _ (show w (residual g) ≤ w (unitSpacings g c)+(2*M-t) by omega)).trans ?_
  rw [pow_add]
  apply mul_dvd_mul (padicValInt_dvd _)
  obtain ⟨i,hiM⟩ := hiM
  rw [hiM]
  refine (power_dvd (z := (rowContent g c i)^2/lineContent g c) ?_).trans
    (Finset.dvd_lcm (f := fun i : Fin 3 => (rowContent g c i)^2/lineContent g c) (Finset.mem_univ i))
  rw [val_charge_term hg c i]

theorem double_line_prime_power_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2)
    (layout : (∃ c, DoubleColumn p g c) ∨ (∃ r, DoubleColumn p (SixGaps.transpose g) r)) :
    π^w (residual g) ∣ doubleLineBudget g := by
  rcases layout with ⟨c,h⟩ | ⟨r,h⟩
  · have a : columnCharge g c ∣ doubleLineBudget g := by
      exact Finset.dvd_lcm (f := fun a : Bool × Fin 3 =>
        columnCharge (if a.1 then SixGaps.transpose g else g) a.2) (Finset.mem_univ (false,c))
    exact (double_column_prime_power_dvd hg hi h).trans a
  · have a : columnCharge (SixGaps.transpose g) r ∣ doubleLineBudget g := by
      exact Finset.dvd_lcm (f := fun a : Bool × Fin 3 =>
        columnCharge (if a.1 then SixGaps.transpose g else g) a.2) (Finset.mem_univ (true,r))
    rw [← WholeSquareLineResidual.residual_transpose g]
    exact (double_column_prime_power_dvd (AxialSearch.transpose_grid hg) hi h).trans a

/-- Full prime powers at the inert primes of the remaining integer. -/
noncomputable def inertRemainder (g : Grid ℤ) : ℤ :=
  ∏ p ∈ (beyondRectangles g).natAbs.primeFactors.filter (fun p => p % 3 = 2),
    (p : ℤ)^padicValInt p (beyondRectangles g)

theorem inert_remainder_dvd_budget {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) : inertRemainder g ∣ doubleLineBudget g := by
  apply DeterminantCredit.combine_primes
  · intro p h
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  · intro p h
    obtain ⟨h,hi⟩ := Finset.mem_filter.mp h
    obtain ⟨prime,hd,_⟩ := Nat.mem_primeFactors.mp h
    let : Fact p.Prime := ⟨prime⟩
    have d : (p : ℤ) ∣ beyondRectangles g := by
      apply Int.natAbs_dvd_natAbs.mp
      simpa using hd
    have layout := beyond_only_double hg prim prime hi d
    have le : padicValInt p (beyondRectangles g) ≤ padicValInt p (residual g) :=
      depth_le (residual_pos hg).ne' ((padicValInt_dvd _).trans (beyond_dvd_residual hg))
    exact (pow_dvd_pow _ le).trans (double_line_prime_power_dvd hg hi layout)

theorem inert_remainder_dvd (g : Grid ℤ) : inertRemainder g ∣ beyondRectangles g := by
  apply DeterminantCredit.combine_primes
  · intro p h
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  · intro p h
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1⟩
    exact padicValInt_dvd _

noncomputable def beyondInert (g : Grid ℤ) : ℤ := beyondRectangles g / inertRemainder g

theorem inert_factor (g : Grid ℤ) : inertRemainder g * beyondInert g = beyondRectangles g := by
  rw [beyondInert,mul_comm]
  exact Int.ediv_mul_cancel (inert_remainder_dvd g)

/-- The preceding divisor bound covers the entire inert part of the remainder. -/
theorem beyond_inert_not_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (hi : p % 3 = 2) :
    ¬ π ∣ beyondInert g := by
  intro d
  have nz : beyondRectangles g ≠ 0 := by
    intro e
    have dv := beyond_dvd_residual hg
    rw [e, zero_dvd_iff] at dv
    exact (residual_pos hg).ne' dv
  have hr : π ∣ beyondRectangles g := by
    rw [← inert_factor g]
    exact dvd_mul_of_dvd_right d _
  have pd : p ∈ (beyondRectangles g).natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp.out, by simpa using Int.natAbs_dvd_natAbs.mpr hr,
      Int.natAbs_ne_zero.mpr nz⟩
  let n := w (beyondRectangles g)
  have inv : π^n ∣ inertRemainder g :=
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨pd,hi⟩)
  have impossible : π^(n+1) ∣ beyondRectangles g := by
    rw [pow_succ, ← inert_factor g]
    exact mul_dvd_mul inv d
  have e : n+1 ≤ n := depth_le nz impossible
  omega

#print axioms double_column_prime_power_dvd
#print axioms double_line_prime_power_dvd
#print axioms inert_remainder_dvd_budget
#print axioms inert_factor
#print axioms beyond_inert_not_dvd

end OMA.SemiMagicCubes.WholeSquareInertDoubleLine
