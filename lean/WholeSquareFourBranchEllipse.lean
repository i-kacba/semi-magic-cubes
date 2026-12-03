import WholeSquarePivotDenominatorEscape

/-! Simple ordinary contacts in all nine corner parameters of the eight-cube ellipse. -/
namespace OMA.SemiMagicCubes.WholeSquareFourBranchEllipse

open WholeSquarePivotDenominatorBalance (Grid I arms numerator)
open WholeSquarePivotDenominatorEscape (ellipse)

def prime (i j : I) : ℕ := ![![71,107,101],![107,107,101],![101,101,83]] i j
def parameterValue (i j : I) : ℤ := ![![12,0,25],![88,55,16],![0,61,30]] i j
def derivative (i j : I) : ℤ := ![![35,5,16],![29,29,65],![75,64,70]] i j
def ninthRoot (i j : I) : ℤ := ![![24,55,47],![32,70,44],![95,89,73]] i j

def contact (i j : I) (n : ℤ) := numerator (ellipse n) i j + arms (ellipse n) i j

theorem simple_contacts : ∀ i j : I,
    let p : ℤ := prime i j
    let n := parameterValue i j
    (prime i j).Prime ∧ 43<p ∧ contact i j n % p=0 ∧
    (contact i j (n+p)-contact i j n) % (p^2) = p*derivative i j ∧
    0<derivative i j ∧ derivative i j<p := by
  decide +kernel

theorem unit_contacts : ∀ i j : I,
    let p : ℤ := prime i j
    let n := parameterValue i j
    (∀ a b : I, ellipse n a b % p≠0) ∧
    (ninthRoot i j)^3 ≡ ellipse n 2 2 [ZMOD p] := by
  decide +kernel

def transversal (F : Grid) (o : Bool) (shift : I) : ℤ :=
  ∏ k, F k (if o then shift-k else shift+k)

theorem score_units : ∀ i j : I, ∀ o : Bool, Function.Injective (fun shift : I =>
    transversal (ellipse (parameterValue i j)) o shift % (prime i j : ℤ)) := by
  decide +kernel

/-- At the contact for one pivot every other pivot avoids all four branch values. -/
theorem other_pivots : ∀ i j a b : I, (a≠i ∨ b≠j) →
    let F := ellipse (parameterValue i j)
    let N := numerator F a b
    let W := arms F a b
    ((N+W)*(2*W-N)*(N+4*W)*(5*W-N)) % (prime i j : ℤ)≠0 := by
  decide +kernel

#print axioms simple_contacts
#print axioms unit_contacts
#print axioms score_units
#print axioms other_pivots
end OMA.SemiMagicCubes.WholeSquareFourBranchEllipse
