import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! The two-torsion gap in the rank-two Heron catalogue and the finite
multiplicity step of its short parallel Cayley relation repair. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronDirectionAudit

open scoped BigOperators

/-- The nonzero rational two-torsion point on the twist of parameter -4
normalizes to a point moved by a common scalar with nontrivial square. -/
theorem normalized_two_torsion_moves {F : Type*} [Field F] [CharZero F]
    {δ η : F} (radical : δ ^ 6 = -4) (scalar : η ^ 6 = 1) (moves : η ^ 2 ≠ 1) :
    (0 : F) ^ 2 = 4 ^ 3 + 16 * (-4) ∧
    (0 : F) ^ 2 = (4 / δ ^ 2) ^ 3 + 16 ∧
    4 / (η * δ) ^ 2 ≠ 4 / δ ^ 2 := by
  have hd : δ ≠ 0 := by
    intro hz
    rw [hz] at radical
    norm_num at radical
  have he : η ≠ 0 := by
    intro hz
    rw [hz] at scalar
    norm_num at scalar
  constructor
  · norm_num
  constructor
  · rw [div_pow, ← pow_mul, radical]
    norm_num
  · intro eq
    apply moves
    have cross := (div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero he hd)) (pow_ne_zero 2 hd)).mp eq
    rw [mul_pow] at cross
    have cancel : (η ^ 2 - 1) * (4 * δ ^ 2) = 0 := by linear_combination -cross
    exact sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_right (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 hd)))

/-- A factor at multiplier n can have divisor points of order dividing
this level. The zero offset has level 3n and the nonzero ones level 6n. -/
def level (n : ℕ) (t : Option (Fin 3)) : ℕ :=
  match t with
  | none => 3 * n
  | some _ => 6 * n

theorem equal_level {n m : ℕ} {t u : Option (Fin 3)} (h : level n t = level m u) :
    (t = none ∧ u = none ∧ n = m) ∨
    (t.isSome = true ∧ u.isSome = true ∧ n = m) ∨
    (t = none ∧ u.isSome = true ∧ n = 2 * m) ∨
    (t.isSome = true ∧ u = none ∧ m = 2 * n) := by
  cases t <;> cases u <;> simp [level] at h ⊢ <;> omega

/-- Primitive divisor points cannot detect a factor of smaller level. -/
theorem smaller_level_invisible {a b : ℕ} (lt : b < a) (bPositive : 0 < b) : ¬ a ∣ b := by
  exact fun dvd => (not_le_of_gt lt) (Nat.le_of_dvd bPositive dvd)

/-- A four-factor maximal block with a common nonzero signed exponent
exhausts the entire mass budget. The lower-level test then rules it out. -/
theorem paired_level_impossible {J : Type*} [Fintype J] [DecidableEq J]
    (e : J → ℤ) (a : Fin 4 → J) (distinct : Function.Injective a)
    (same : ∀ i, e (a i) = e (a 0))
    (mass : (∑ j, (e j).natAbs) ≤ 4)
    (lower : (∀ j, (∀ i, j ≠ a i) → e j = 0) → e (a 0) = 0) :
    e (a 0) = 0 := by
  by_contra active
  apply active
  apply lower
  intro j outside
  by_contra residual
  let s := Finset.univ.image a
  have notin : j ∉ s := by simpa [s, Finset.mem_image, eq_comm] using outside
  have block : (∑ k ∈ s, (e k).natAbs) = 4 * (e (a 0)).natAbs := by
    rw [Finset.sum_image (fun x _ y _ same => distinct same)]
    simp [same]
  have budget := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert j s))
    (fun k _ _ => Nat.zero_le ((e k).natAbs))
  rw [Finset.sum_insert notin, block] at budget
  have hblock : 1 ≤ (e (a 0)).natAbs := by
    have nonzero : (e (a 0)).natAbs ≠ 0 := fun h => active (Int.natAbs_eq_zero.mp h)
    omega
  have hj : 1 ≤ (e j).natAbs := by
    have nonzero : (e j).natAbs ≠ 0 := fun h => residual (Int.natAbs_eq_zero.mp h)
    omega
  omega

#print axioms normalized_two_torsion_moves
#print axioms equal_level
#print axioms smaller_level_invisible
#print axioms paired_level_impossible

end OMA.SemiMagicCubes.WholeSquareHeronDirectionAudit
