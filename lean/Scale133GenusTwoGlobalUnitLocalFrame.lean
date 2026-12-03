import Scale133GenusTwoGlobalUnitLocalData
import Scale133GenusTwoGlobalOrdinaryCubicNorm

/-! Exact rational identities linking the CRT certificate to the elliptic
abscissa and the ordinary unit in the division cubic. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitLocal
open CubicUnits CubicUnitData Scale133Local
noncomputable section

def abscissa (R : Type*) [Field R] [CharZero R] : R := (Xnum:R)/1147^2
def amplitude (R : Type*) [Field R] [CharZero R] : R := 2/((1147:R)^3*(Yaux:R))

theorem rhs_frame (R : Type) [Field R] [CharZero R] :
    rhs (k R) (abscissa R)=amplitude R^2*(1+4*P*(scalarResidual:R)) := by
  have e := congrArg (Int.castRingHom R) scalar_certificate
  change ((scaledRhs*Yaux^2:ℤ):R)=((4+16*(P:ℤ)*scalarResidual:ℤ):R) at e
  dsimp only [scaledRhs] at e
  push_cast at e
  have hk : k R=257908/1147 := by norm_num [k,N,D]
  have yn : (Yaux:R)≠0 := by exact_mod_cast aux_nonzero.1
  unfold rhs abscissa amplitude
  rw [hk]
  field_simp [yn]
  linear_combination e

theorem znum_value : value znum=(Xnum:K)+(1147+beta)^2 := by
  dsimp only [value,znum]
  push_cast
  linear_combination -table.1

theorem x_frame : abscissa K-tK=value znum/1147^2 := by
  rw [znum_value,show (1147:K)+beta=1147*s by unfold beta; norm_num [m]; ring,
    mul_pow,s_rel.1]
  unfold abscissa
  ring

theorem adjusted_value : (unit.val:K)*value znum*(value Waux)^2 =
    4+16*P*value residual := by
  have e : value adjusted=4+16*P*value residual := by
    simp only [value,cubic_certificate.1,cubic_certificate.2.1,cubic_certificate.2.2]
    push_cast
    ring
  change value u*value znum*(value Waux)^2=_
  simpa only [adjusted,value_mul,pow_two] using e

theorem W_nonzero : value Waux≠0 := by
  intro h
  have e := value_adj Waux
  rw [h,zero_mul] at e
  exact aux_nonzero.2 (by exact_mod_cast e.symm)

def amplitudeK : K := 2/(1147*(unit.val:K)*value Waux)

theorem unit_frame : abscissa K-tK=(unit.val:K)*amplitudeK^2*(1+4*P*value residual) := by
  have un := (UnitBound.fieldUnit K unit).ne_zero
  change (unit.val:K)≠0 at un
  rw [x_frame,amplitudeK]
  field_simp [un,W_nonzero]
  linear_combination adjusted_value

#print axioms abscissa
#print axioms amplitude
#print axioms rhs_frame
#print axioms znum_value
#print axioms x_frame
#print axioms adjusted_value
#print axioms W_nonzero
#print axioms amplitudeK
#print axioms unit_frame

end
end OMA.SemiMagicCubes.Scale133Global.UnitLocal
