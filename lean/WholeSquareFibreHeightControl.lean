import WholeSquareMovingUnits

/-! A residue certificate for coprime polynomial coordinates in the
eight-rational-root test of simultaneous large heights. -/
namespace OMA.SemiMagicCubes.WholeSquareFibreHeightControl

open WholeSquareMovingUnits

def coefficients : Fin 8 → ℤ × ℤ × ℤ :=
  ![(26048,26048,-21904), (136456,168424,46546), (113220,178932,45177),
    (103452,80364,-12321), (181596,414252,220335), (195064,418840,221038),
    (140676,1332,-20535), (157048,35224,-2738)]

abbrev Residue := Fin 13

def residue (n : ℤ) : Residue :=
  Fin.ofNat 13 (n % 13).toNat

def residuePow (x : Residue) (n : ℕ) : Residue :=
  Fin.ofNat 13 (x.val^n)

def modCoefficients (i : Fin 8) : Residue × Residue × Residue :=
  (residue (coefficients i).1, residue (coefficients i).2.1,
    residue (coefficients i).2.2)

theorem coordinates (i : Fin 8) (n : ℤ) :
    rawRoot n i = (coefficients i).1*n^2+(coefficients i).2.1*n+(coefficients i).2.2 := by
  fin_cases i <;> rfl

def monicCoefficients (i : Fin 8) : Residue × Residue :=
  let (a,b,c) := modCoefficients i
  let inv := residuePow a 11
  (b*inv,c*inv)

/-- The eight quadratics preserve degree and reduce to distinct
irreducible quadratics up to leading coefficient. -/
theorem quadratic_certificate :
    (∀ i, (modCoefficients i).1 ≠ 0) ∧
    (∀ i, (modCoefficients i).1 * residuePow (modCoefficients i).1 11 = 1) ∧
    (∀ i (x : Residue), x*x+(monicCoefficients i).1*x+(monicCoefficients i).2 ≠ 0) ∧
    (∀ i j, monicCoefficients i = monicCoefficients j → i=j) := by
  decide +kernel

abbrev Pair := Residue × Residue

/-- Remainders are encoded by their constant and linear coefficients. -/
def reduceQuadratic (i j : Fin 8) : Pair :=
  let (a,b,c) := modCoefficients j
  let (d,e) := monicCoefficients i
  (c-a*e,b-a*d)

def remMul (i : Fin 8) (u v : Pair) : Pair :=
  let (b,c) := monicCoefficients i
  (u.1*v.1-c*u.2*v.2,u.1*v.2+u.2*v.1-b*u.2*v.2)

def remCube (i j : Fin 8) : Pair :=
  let v := reduceQuadratic i j
  remMul i (remMul i v v) v

/-- The sextic is nonzero modulo each irreducible quadratic and keeps
a nonzero leading coefficient at the same prime. -/
theorem ninth_certificate :
    residuePow (modCoefficients 4).1 3 + residuePow (modCoefficients 6).1 3 -
      residuePow (modCoefficients 0).1 3 ≠ 0 ∧
    ∀ i, ((remCube i 4).1 + (remCube i 6).1 - (remCube i 0).1,
      (remCube i 4).2 + (remCube i 6).2 - (remCube i 0).2) ≠ (0,0) := by
  decide +kernel

#print axioms coordinates
#print axioms quadratic_certificate
#print axioms ninth_certificate

end OMA.SemiMagicCubes.WholeSquareFibreHeightControl
