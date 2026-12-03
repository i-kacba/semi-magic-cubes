import Scale133GenusTwoGlobalOrdinaryCubicUnit

/-! The concrete norm of the cubic unit after extension to L. -/
namespace OMA.SemiMagicCubes.Scale133Global.CubicUnits
open CubicUnitData UnitImage UnitBound
noncomputable section

def c1 (R : Type*) [Field R] [CharZero R] : R := 11840481/257908
def c2 (R : Type*) [Field R] [CharZero R] : R := 1315609/257908

theorem beta_elem : inc beta=elem (-4588) (c1 F) (c2 F) := by
  have tn : θ≠0 := by intro e; apply x_sub_ne 0; rw [map_zero,e,sub_zero]
  apply mul_right_cancel₀ tn
  have e := congrArg inc beta_identity
  have nk : inc (k K)=k L := by simp only [k,map_div₀,map_natCast]
  simp only [map_mul,map_sub,map_ofNat,map_natCast,inc_root,nk,m] at e
  rw [e]
  simp only [elem,c1,c2,map_neg,map_ofNat,map_div₀]
  have z := theta_equation
  change θ^3+9*θ^2-6*κ*θ+κ^2=0 at z
  have t : ι (k F)=(257908:L)/1147 := reduced_k.1
  change θ^3+9*θ^2-6*(ι (k F))*θ+(ι (k F))^2=0 at z
  rw [t] at z
  norm_num [k,N,D] at z ⊢
  linear_combination -(1315609/257908:L)*z

theorem gamma_elem : inc gamma= -(1147*θ+inc beta+3441)/4 := by
  have e : gamma= -(1147*tK+beta+3441)/4 := by
    unfold gamma beta
    linear_combination (1147:K)/4*s_rel.1
  simpa only [map_div₀,map_neg,map_add,map_mul,map_ofNat,inc_root] using congrArg inc e

theorem norm_value (v : Triple) : Algebra.norm F (inc (value v))=(CubicUnitData.norm v:F) := by
  let a : F := (v.x:F)-4588*(v.y:F)+1147/4*(v.z:F)
  let b : F := c1 F*(v.y:F)-(1147+c1 F)/4*(v.z:F)
  let c : F := c2 F*(v.y:F)-c2 F/4*(v.z:F)
  have he : inc (value v)=elem a b c := by
    simp only [value,map_add,map_mul,map_intCast,gamma_elem,beta_elem,elem,a,b,c,c1,c2,
      map_sub,map_div₀,map_neg,map_ofNat]
    ring
  rw [he,norm_elem]
  dsimp only [normForm,a,b,c,c1,c2,CubicUnitData.norm,mul,adj]
  push_cast
  norm_num [k,N,D]
  ring

theorem norm_unit : Algebra.norm F (inc (unit.val:K))=1 := by
  change Algebra.norm F (inc (value u))=1
  rw [norm_value,norm_one,Int.cast_one]

theorem in_ordinary : (unitClass L (intoL unit:ModSq (U L)))∈ordinary :=
  ⟨intoL unit,rfl,1,by change Algebra.norm F (inc (unit.val:K))=(1:F)^2; rw [norm_unit,one_pow]⟩

#print axioms c1
#print axioms c2
#print axioms beta_elem
#print axioms gamma_elem
#print axioms norm_value
#print axioms norm_unit
#print axioms in_ordinary

end
end OMA.SemiMagicCubes.Scale133Global.CubicUnits
