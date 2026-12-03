import Mathlib

/-! Exact constants and polynomial identities for the fixed-fibre GRH audit. -/
namespace OMA.SemiMagicCubes.FixedFibreGRHArithmetic

def p : ℤ := 152551
def q : ℤ := 8727992

/-- Square classes, discriminant witnesses, and separating primes of the
two quadratic resolvents of the H2 and H3 two-division sextics. -/
theorem sextic_data :
    p*(p-q) = 133^2*(-73955119) ∧ p*q = 266^2*18817682 ∧
    (-73955119:ℤ)%31 = 0 ∧ (-73955119:ℤ)%31^2 ≠ 0 ∧
    (18817682:ℤ)%31 = 0 ∧ (18817682:ℤ)%31^2 ≠ 0 ∧
    q % 13 = 0 ∧ q % 13^2 ≠ 0 ∧ p % 13 ≠ 0 ∧
    (p*(p-q)) % 13 = p^2 % 13 ∧
    (q-p) % 61 = 0 ∧ (q-p) % 61^2 ≠ 0 ∧ p % 61 ≠ 0 ∧
    (p*q) % 61 = p^2 % 61 := by decide +kernel

theorem sextic_factor {R : Type*} [CommRing R] {a b r s x : R}
    (sum : r+s = -a) (prod : r*s=b^2) :
    (x^3-r)*(x^3-s) = x^6+a*x^3+b^2 := by
  linear_combination -x^3*sum+prod

/-- For the normalized elliptic parameter t = 2-a/b, these are the two
quadratic resolvents and the discriminant of the elliptic two-division cubic. -/
theorem discriminants {R : Type*} [CommRing R] {a b δ : R} (h : a^2-4*b^2=16*δ) :
    27*(2*b-a)^3*(2*b+a) = -432*(2*b-a)^2*δ := by
  linear_combination -27*(2*b-a)^2*h

theorem sextic_coeffs :
    let a₂ := 4*p-2*q
    let a₃ := -2*(p+q)
    a₂^2-4*q^2 = 16*p*(p-q) ∧ a₃^2-4*(q-p)^2 = 16*p*q ∧
    a₂ = -16845780 ∧ q^2 = 76177844352064 ∧
    a₃ = -17761086 ∧ (q-p)^2 = 73538188344481 := by decide +kernel

/-- Denominator-cleared elliptic two-division cubics have no root at the
shown good primes. Their leading coefficients are units at those primes. -/
theorem elliptic_cubic_witnesses :
    ((16406:ℕ)%19 ≠ 0 ∧ (64477:ℕ)%19 = 18*(16406%19)%19 ∧
      (∀ x : Fin 19, (x.val^3+(3*x.val+18)^2)%19 ≠ 0)) ∧
    ((64477:ℕ)%5 ≠ 0 ∧ (262496:ℕ)%5 = 3*(64477%5)%5 ∧
      (∀ x : Fin 5, (x.val^3+(3*x.val+3)^2)%5 ≠ 0)) := by decide +kernel

theorem depressed_cubic {R : Type*} [CommRing R] {r s : R} (h : r*s=1) :
    (-r-s)^3-3*(-r-s) = -r^3-s^3 := by linear_combination -3*(r+s)*h

theorem elliptic_change {R : Type*} [CommRing R] (u t : R) :
    t^3+(3*t+t*(u-2))^2*(u-2) = t^2*(u^3-3*u+t-2) := by ring

def ellipticJ (t : ℚ) : ℚ := 6912*(9-2*t)^3/(t^3*(4-t))

theorem elliptic_j_nonintegral :
    (ellipticJ (64477/16406)).den ≠ 1 ∧ (ellipticJ (262496/64477)).den ≠ 1 := by
  decide +kernel

theorem pair_search_cubic : (432*537562907^2 : ℕ)%32 = 16 := by decide +kernel

/-- Numeric square comparison for the Minkowski radius, taking π < 22/7
and the independently computed maximal-order discriminant as inputs. -/
theorem minkowski_comparison :
    (10^19:ℕ)^2*(46656*121)^2 <
      168434063459704281965918764963551251599872*(720*196)^2 := by decide +kernel

#print axioms sextic_data
#print axioms sextic_factor
#print axioms discriminants
#print axioms sextic_coeffs
#print axioms elliptic_cubic_witnesses
#print axioms depressed_cubic
#print axioms elliptic_change
#print axioms elliptic_j_nonintegral
#print axioms pair_search_cubic
#print axioms minkowski_comparison

end OMA.SemiMagicCubes.FixedFibreGRHArithmetic
