import WholeSquarePrymCount

/-! Reconstruction and separation of the two squared-Frobenius spectra.
The trace is a unit modulo 11 for every positive power of each quadratic root. -/
namespace OMA.SemiMagicCubes.WholeSquarePrymSpectrum

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def trace (a : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => -a
  | n+2 => -a*trace a (n+1)-121*trace a n

theorem trace_of_roots {a : ℤ} {x y : ℂ} (s : x+y= -(a:ℂ)) (p : x*y=121) :
    ∀ n : ℕ, (trace a n : ℂ)=x^n+y^n
  | 0 => by norm_num [trace]
  | 1 => by simpa [trace] using s.symm
  | n+2 => by
    rw [trace]; push_cast
    rw [trace_of_roots s p (n+1),trace_of_roots s p n,←s,←p,pow_succ x (n+1),
      pow_succ y (n+1),pow_succ x n,pow_succ y n]
    ring

theorem trace_mod (a : ℤ) : ∀ n : ℕ, (trace a (n+1) : ZMod 11) = (-(a:ZMod 11))^(n+1)
  | 0 => by simp [trace]
  | n+1 => by
    rw [trace]
    push_cast
    rw [show (121:ZMod 11)=0 by decide,zero_mul,sub_zero,trace_mod a n,pow_succ _ (n+1),mul_comm]

theorem powers_distinct {a : ℤ} (unit : (a : ZMod 11)≠0) {x y : ℂ}
    (s : x+y= -(a:ℂ)) (p : x*y=121) (n : ℕ) : x^(n+1)≠y^(n+1) := by
  intro eq
  have iv : (trace a (n+1))^2 = 4*121^(n+1) := by
    have e : ((trace a (n+1):ℤ):ℂ)^2=4*(121:ℂ)^(n+1) := by
      rw [trace_of_roots s p,←p,mul_pow,eq]
      ring
    exact_mod_cast e
  have iv' := congrArg (fun z : ℤ => (z:ZMod 11)) iv
  push_cast at iv'
  rw [trace_mod] at iv'
  rw [show (121:ZMod 11)=0 by decide,zero_pow (by omega : n+1≠0),mul_zero] at iv'
  exact (pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr unit))) iv'

def first : Fin 2 → ℤ := ![1,15]
def second : Fin 2 → ℤ := ![19,-3]

theorem quadratic_data (X : ℤ) :
    (X^2+X+121)*(X^2+15*X+121)=X^4+16*X^3+257*X^2+1936*X+14641 ∧
    (X^2+19*X+121)*(X^2-3*X+121)=X^4+16*X^3+185*X^2+1936*X+14641 := by
  constructor <;> ring

theorem newton_data :
    (-(32:ℤ)+2*16=0) ∧ ((-516:ℤ)+16*(-32)+4*257=0) ∧
    ((-228:ℤ)+16*(-32)+4*185=0) := by decide +kernel

/-- 23, respectively 37, divides the first discriminant exactly once and
divides neither second discriminant. -/
theorem square_classes : ∀ i j : Fin 2,
    let p : ℤ := (![23,37] : Fin 2 → ℤ) i
    (first i : ZMod 11)≠0 ∧ (second j : ZMod 11)≠0 ∧
    p∣(first i)^2-484 ∧ ¬p^2∣(first i)^2-484 ∧ ¬p∣(second j)^2-484 := by decide +kernel

/-- Bezout identities for the two pairs hold after every residue field extension. -/
theorem geometric_branch_separation {R : Type*} [CommRing R] (p : (11:R)=0) (k : R) :
    (1+9*k)*(8+4*k+7*k^2)+(6+7*k)*(8+2*k^2)=1 ∧
    (7+3*k)*(8+4*k+7*k^2)+10*k*(8+6*k+10*k^2)=1 := by
  constructor
  · linear_combination (5+12*k+5*k^2+7*k^3)*p
  · linear_combination (5+12*k+11*k^2+11*k^3)*p

/-- Leading coefficients, individual discriminants, and ordinary opposite-pole fibers. -/
theorem good_slope_data : ∀ i : Fin 3,
    let s := (![2,4,8] : Fin 3 → ZMod 11) i
    let m := 6*s*(2-3*s+2*s^2)
    let n := -3*s^4
    let d := fun k : ZMod 11 => -3+m*k+n*k^2
    m=(![4,0,6] : Fin 3 → ZMod 11) i ∧ n=(![7,2,10] : Fin 3 → ZMod 11) i ∧
    s*(1-s)*(s^2-s+1)*n*(m^2+12*n)≠0 ∧
    (i=0 → d (1/4)≠0 ∧ d (1/8)≠0) ∧ (i≠0 → d (1/2)≠0) := by decide +kernel

#print axioms geometric_branch_separation
#print axioms good_slope_data
#print axioms trace_of_roots
#print axioms trace_mod
#print axioms powers_distinct
#print axioms quadratic_data
#print axioms newton_data
#print axioms square_classes
end OMA.SemiMagicCubes.WholeSquarePrymSpectrum

