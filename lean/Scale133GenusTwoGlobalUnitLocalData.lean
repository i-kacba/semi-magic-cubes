import Scale133GenusTwoGlobalOrdinaryCubicData

/-! One rational abscissa and simultaneous congruences for the ten rational primes. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitLocal
open CubicUnitData

def P : ℕ := 243874844145114
def Xnum : ℤ := 1044974794478187
def Yaux : ℤ := 344445639552289
def Waux : Triple := ⟨-822148126762239,-1293270153575549,462131830351846⟩
def znum : Triple := ⟨Xnum+3*1147^2,1147,4588⟩
def adjusted : Triple := mul (mul u znum) (mul Waux Waux)
def residual : Triple :=
  ⟨(adjusted.x-4)/(16*P:ℤ),adjusted.y/(16*P:ℤ),adjusted.z/(16*P:ℤ)⟩

theorem cubic_certificate :
    adjusted.x=4+16*(P:ℤ)*residual.x ∧ adjusted.y=16*(P:ℤ)*residual.y ∧
    adjusted.z=16*(P:ℤ)*residual.z := by decide +kernel

def scaledRhs : ℤ := Xnum^3+(3*1147*Xnum-257908*1147^2)^2
def scalarResidual : ℤ := (scaledRhs*Yaux^2-4)/(16*P:ℤ)

theorem scalar_certificate : scaledRhs*Yaux^2=4+16*(P:ℤ)*scalarResidual := by decide +kernel

theorem primes : P.primeFactors={2,3,7,13,31,37,61,67,151,631} := by
  rw [show P=2*3*7*13*31*37*61*67*151*631 by decide]
  repeat rw [Nat.primeFactors_mul (by decide) (by decide)]
  decide +kernel

theorem aux_nonzero : Yaux≠0 ∧ CubicUnitData.norm Waux≠0 := by decide +kernel

#print axioms P
#print axioms Xnum
#print axioms Yaux
#print axioms Waux
#print axioms znum
#print axioms adjusted
#print axioms residual
#print axioms cubic_certificate
#print axioms scaledRhs
#print axioms scalarResidual
#print axioms scalar_certificate
#print axioms primes
#print axioms aux_nonzero

end OMA.SemiMagicCubes.Scale133Global.UnitLocal
