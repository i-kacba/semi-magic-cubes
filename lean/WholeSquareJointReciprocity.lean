import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic
import CubeProgressions

namespace OMA.SemiMagicCubes.WholeSquareJointReciprocity
open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

private theorem binomial_pow (r : ℚ) (n : ℕ) :
    (binomialSeries K r)^n = binomialSeries K ((n : ℚ)*r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, binomialSeries_add]

/-- Every series taking the value one at the boundary has a pointed n-th root. -/
theorem pointed_formal_root (f : PowerSeries K) (hf : constantCoeff f = 1)
    (n : ℕ) (hn : 0 < n) :
    ∃ g : PowerSeries K, constantCoeff g = 1 ∧ g^n = f := by
  let r : ℚ := 1/(n:ℚ)
  let B := binomialSeries K r
  have a0 : constantCoeff (f-1) = 0 := by simp [hf]
  let ha := HasSubst.of_constantCoeff_zero' a0
  let φ : PowerSeries K →ₐ[K] PowerSeries K := substAlgHom ha
  have b0 : constantCoeff (B-1) = 0 := by simp [B]
  have z0 := constantCoeff_subst_eq_zero a0 (B-1) b0
  rw [← coe_substAlgHom ha] at z0
  change constantCoeff (φ (B-1)) = 0 at z0
  have hp : B^n = 1+X := by
    have ne : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show B = binomialSeries K r from rfl, binomial_pow, show (n:ℚ)*r=1 by
      dsimp [r]; field_simp]
    simpa using (binomialSeries_nat (R:=ℚ) (A:=K) 1)
  refine ⟨φ B, ?_, ?_⟩
  · simpa only [map_sub, map_one, sub_eq_zero] using z0
  · rw [← map_pow, hp, map_add, map_one, show φ X = f-1 from substAlgHom_X ha]
    ring

/-- All marked cell roots on one formal branch, including arbitrary ramification t = X^m. -/
theorem formal_grid {I : Type*} (c : I → K) (m : ℕ) (hm : 0 < m) :
    ∃ z : I → PowerSeries K, ∀ i, constantCoeff (z i) = 1 ∧
      (z i)^3 = 1 + C (c i) * (X ^ m)^3 := by
  choose z hz using fun i => pointed_formal_root (1+C (c i)*(X^m)^3)
    (by simp [hm.ne']) 3 (by decide)
  exact ⟨z,hz⟩

/-- Polynomial and normalized Eisenstein slots along any ordered edge. -/
theorem eisenstein_slots {k : Type*} [Field k] [CharZero k] (ω a b : k)
    (hω : ω^2+ω+1=0) :
    (b-ω*a)/(1-ω) * ((b-ω^2*a)/(1-ω^2)) = (b^2+b*a+a^2)/3 ∧
    (b-a)*(b^2+b*a+a^2)=b^3-a^3 := by
  have h1 : 1-ω ≠ 0 := by
    intro e
    have : ω=1 := by linear_combination -e
    rw [this] at hω
    norm_num at hω
  have h2 : 1-ω^2 ≠ 0 := by
    intro e
    have w : ω = -2 := by linear_combination hω + e
    rw [w] at hω
    norm_num at hω
  constructor
  · field_simp
    linear_combination (a^2*(2*ω-1) - a*b*(ω+1) + b^2*(2-ω)) * hω
  · ring

def controlA : Fin 3 → ℤ := ![0,665,936]
def controlB : Fin 3 → ℤ := ![0,1330,1727]

/-- Both one-axis triples have positive integral witnesses. The nine offsets are distinct. -/
theorem control_marks :
    (∀ i : Fin 3, (![4,9,10] i : ℚ)^3 = 4^3 + controlA i) ∧
    (∀ j : Fin 3, (![1,11,12] j : ℚ)^3 = 1 + controlB j) ∧
    (∀ u v : Fin 3 × Fin 3, controlA u.1 + controlB u.2 =
      controlA v.1 + controlB v.2 → u=v) := by decide +kernel

/-- Every offset difference in the positive-rank control is a unit at both test primes. -/
theorem control_good_residues :
    (∀ u v : Fin 3 × Fin 3,
      (controlA u.1 + controlB u.2 : ZMod 17) =
      (controlA v.1 + controlB v.2 : ZMod 17) → u=v) ∧
    (∀ u v : Fin 3 × Fin 3,
      (controlA u.1 + controlB u.2 : ZMod 53) =
      (controlA v.1 + controlB v.2 : ZMod 53) → u=v) := by decide +kernel

/-- The oblique three-term progression excludes every positive rational translation. -/
theorem control_no_positive_translation (x : Fin 3 × Fin 3 → ℚ) (T : ℚ)
    (pos : ∀ i, 0<x i) (hx : ∀ i, (x i)^3=T+controlA i.1+controlB i.2) : False := by
  have a := hx (0,0)
  have b := hx (1,0)
  have c := hx (0,1)
  norm_num [controlA,controlB] at a b c
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  apply CubeProgressions.no_positive_rational_cube_progression (pos (0,0))
    (mono.lt_iff_lt.mp (show (x (0,0))^3 < (x (1,0))^3 by linarith))
    (mono.lt_iff_lt.mp (show (x (1,0))^3 < (x (0,1))^3 by linarith))
  linarith

#print axioms pointed_formal_root
#print axioms formal_grid
#print axioms eisenstein_slots
#print axioms control_marks
#print axioms control_good_residues
#print axioms control_no_positive_translation
end OMA.SemiMagicCubes.WholeSquareJointReciprocity
