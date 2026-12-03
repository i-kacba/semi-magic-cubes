import WholeSquareRepeatedPhase

/-! A single colliding row pair with exactly two phase values forces the
ordinary root determinant to be a unit. -/
namespace OMA.SemiMagicCubes.WholeSquareTwoPhaseUnit

open ResearchClaims WholeSquareSplitPhase WholeSquareRepeatedPhase
open WholeSquareRectangleContent (blockPair)

-- Pair of the first row of the collision and the row outside it, sorted.
private def outsidePair (r : Fin 3) : Fin 3 := ![1,0,0] r

private def minorAt {R : Type} [CommRing R] (f : Grid R) (r s : Fin 3) : R :=
  f (indexPair r).1 (indexPair s).2 * f (indexPair r).2 (indexPair s).1 -
  f (indexPair r).1 (indexPair s).1 * f (indexPair r).2 (indexPair s).2

private theorem det_zero_factor {R : Type} [CommRing R] (f : Grid R)
    (r s : Fin 3) (u v : R)
    (a : f (indexPair r).2 (indexPair s).1 = u*f (indexPair r).1 (indexPair s).1)
    (b : f (indexPair r).2 (indexPair s).2 = u*f (indexPair r).1 (indexPair s).2)
    (c : f (indexPair r).2 (blockPair s) = v*f (indexPair r).1 (blockPair s))
    (zero : (Matrix.of f).det = 0) :
    (v-u)*f (indexPair r).1 (blockPair s)*minorAt f (outsidePair r) s = 0 := by
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.det_fin_three,minorAt,indexPair,blockPair,outsidePair] at a b c zero ⊢ <;>
    rw [a,b,c] at zero <;> first | linear_combination zero | linear_combination -zero

private theorem outside_minor_unit {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    [hp : Fact p.Prime] {r : Fin 3} (hr : SingleRowCollision p g r) (s : Fin 3) :
    ¬ (p:ℤ) ∣ crossMinor g (outsidePair r) s := by
  intro d
  have neq : outsidePair r ≠ r := (by decide : ∀ i, outsidePair i ≠ i) r
  apply ((Nat.prime_iff_prime_int.mp hp.out).not_dvd_mul (hr.2.1 _ neq) (hr.2.2 s))
  calc
    (p : ℤ) ∣ crossMinor g (outsidePair r) s * _ := dvd_mul_of_dvd_left d _
    _ = _ := cross_identity hg (outsidePair r) s

theorem det_unit_of_repeated_pair {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    [Fact p.Prime] (units : ∀ i j, ¬ (p:ℤ) ∣ g i j) {r : Fin 3}
    (hr : SingleRowCollision p g r) (s : Fin 3)
    (same : ratio p g r (indexPair s).1 = ratio p g r (indexPair s).2)
    (diff : ratio p g r (blockPair s) ≠ ratio p g r (indexPair s).1) :
    ¬ (p:ℤ) ∣ (Matrix.of g).det := by
  let f : Grid (ZMod p) := fun i j => g i j
  have nz (i j : Fin 3) : f i j ≠ 0 :=
    fun h => units i j ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have row (j : Fin 3) : f (indexPair r).2 j = ratio p g r j * f (indexPair r).1 j :=
    ((div_eq_iff (nz _ _)).mp (rfl : f (indexPair r).2 j / f (indexPair r).1 j = ratio p g r j))
  intro d
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  have zero : (Matrix.of f).det = 0 := by
    simpa only [f, Matrix.det_fin_three, Matrix.of_apply,Int.cast_add,Int.cast_sub,Int.cast_mul] using z
  have bad := det_zero_factor f r s _ _ (row _) (by rw [same]; exact row _) (row _) zero
  have mz := (mul_eq_zero.mp bad).resolve_left (mul_ne_zero (sub_ne_zero.mpr diff) (nz _ _))
  apply outside_minor_unit hg hr s
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa only [crossMinor,minorAt,Int.cast_sub,Int.cast_mul,f] using mz

private theorem find_pair {α : Type*} (q : Fin 3 → α)
    (noninj : ¬ Function.Injective q) (nonconst : ¬ ∀ j, q j=q 0) :
    ∃ s, q (indexPair s).1=q (indexPair s).2 ∧ q (blockPair s)≠q (indexPair s).1 := by
  classical
  by_cases a : q 0=q 1
  · refine ⟨0,a,?_⟩
    change q 2≠q 0
    intro b
    exact nonconst (fun j => by fin_cases j <;> first | rfl | exact a.symm | exact b)
  by_cases b : q 0=q 2
  · exact ⟨1,b,Ne.symm a⟩
  have c : q 1=q 2 := by
    by_contra h
    apply noninj
    intro j k eq
    fin_cases j <;> fin_cases k <;> first | rfl | exact (a eq).elim | exact (a eq.symm).elim | exact (b eq).elim | exact (b eq.symm).elim | exact (h eq).elim | exact (h eq.symm).elim
  exact ⟨2,c,a⟩

/-- Two distinct values among the three ratios (any positions). -/
theorem det_unit_of_two_values {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    [Fact p.Prime] (units : ∀ i j, ¬ (p:ℤ) ∣ g i j) {r : Fin 3}
    (hr : SingleRowCollision p g r) (noninj : ¬ Function.Injective (ratio p g r))
    (nonconst : ¬ ∀ j, ratio p g r j=ratio p g r 0) :
    ¬ (p:ℤ) ∣ (Matrix.of g).det := by
  obtain ⟨s,a,b⟩ := find_pair _ noninj nonconst
  exact det_unit_of_repeated_pair hg units hr s a b

/-- Abstract branch triples on three labels, with each position distinguished. -/
theorem branch_counts :
    (Finset.univ.filter (fun t : Fin 3 → Fin 3 => ¬ ∀ j, t j=t 0)).card = 24 ∧
    (Finset.univ.filter (fun t : Fin 3 → Fin 3 => (¬ ∀ j, t j=t 0) ∧ ¬ Function.Injective t)).card = 18 := by
  decide +kernel

#print axioms det_unit_of_repeated_pair
/-- For split primes in these patterns, only the mixed determinant K can reduce the exponent in V. -/
theorem rectangleFree_valuation {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    [hp : Fact p.Prime] (split : p % 3 = 1) (units : ∀ i j, ¬ (p:ℤ) ∣ g i j) {r : Fin 3}
    (hr : SingleRowCollision p g r) (noninj : ¬ Function.Injective (ratio p g r))
    (nonconst : ¬ ∀ j, ratio p g r j=ratio p g r 0) :
    padicValInt p (WholeSquareJointRectangleResidual.rectangleFree g) =
      padicValInt p (SixGaps.gapProduct g) - padicValInt p (WholeSquareMixedMinor.minor g) := by
  rw [WholeSquareJointRectangleResidual.valuation_of_not_inert hg hp.out (by omega),
    WholeSquareJointValuation.beyond_valuation_split hg hp.out split,
    padicValInt.eq_zero_of_not_dvd (det_unit_of_two_values hg units hr noninj nonconst),add_zero]

#print axioms rectangleFree_valuation
#print axioms det_unit_of_two_values
#print axioms branch_counts

end OMA.SemiMagicCubes.WholeSquareTwoPhaseUnit
