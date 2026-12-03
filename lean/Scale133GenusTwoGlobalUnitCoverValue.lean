import Scale133GenusTwoGlobalUnitCoverData
import Scale133GenusTwoGlobalUnitLocalFinite

/-! Four rational twists give actual local affine representatives wherever
the corresponding rational number has a square root. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitCover
open CubicUnits CubicUnitData UnitLocal Scale133Local
noncomputable section

theorem prior_value : value small*(value prior)^2=(offset:K)^2*(unit.val:K) := by
  change _=(offset:K)^2*value u
  rw [pow_two (value prior),←value_mul,←value_mul,prior_certificate]
  dsimp only [value]
  push_cast
  ring

theorem offset_ne : offset≠0 := by decide +kernel

theorem prior_ne : value prior≠0 := by
  intro h
  have e := prior_value
  rw [h,zero_pow (by decide : 2≠0),mul_zero] at e
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast offset_ne : (offset:K)≠0))
    (UnitBound.fieldUnit K unit).ne_zero e.symm

theorem root_coordinates : -tK=3+beta/1147+4*gamma/1147 := by
  have e : ((1147:K)+beta)^2=1147^2*(-tK) := by
    rw [show (1147:K)+beta=1147*s by unfold beta; norm_num [m]; ring,mul_pow,s_rel.1]
  linear_combination (-e+table.1)/1147^2

theorem entry_value (i : Fin 4) : value small*(value (row i).w)^2=
    ((row i).d:K)*(row i).c^2*(((row i).x:K)-tK) := by
  let r := row i
  let z := mul small (mul r.w r.w)
  obtain ⟨rx,ry,rz,_⟩ := row_certificate i
  change (z.x:ℚ)=(r.x+3)*r.d*r.c^2 at rx
  change z.y*1147=(r.d:ℤ)*r.c^2 at ry
  change z.z*1147=4*(r.d:ℤ)*r.c^2 at rz
  have hx := congrArg (algebraMap ℚ K) rx
  simp only [map_add,map_mul,map_intCast,map_natCast,map_ofNat,map_pow] at hx
  change (z.x:K)=((r.x:K)+3)*r.d*r.c^2 at hx
  have hy : (z.y:K)*1147=(r.d:K)*r.c^2 := by exact_mod_cast ry
  have hz : (z.z:K)*1147=4*(r.d:K)*r.c^2 := by exact_mod_cast rz
  change value small*(value r.w)^2=_
  rw [pow_two,←value_mul,←value_mul,sub_eq_add_neg,root_coordinates]
  change (z.x:K)+(z.y:K)*beta+(z.z:K)*gamma=(r.d:K)*r.c^2*((r.x:K)+(3+beta/1147+4*gamma/1147))
  linear_combination hx+(beta/1147)*hy+(gamma/1147)*hz

def frame (i : Fin 4) : K :=
  (offset:K)*value (row i).w/(value prior*(row i).d*(row i).c)

theorem frame_spec (i : Fin 4) : ((row i).x:K)-tK=(row i).d*(unit.val:K)*(frame i)^2 := by
  let r := row i
  have cn : (r.c:K)≠0 := by exact_mod_cast (row_certificate i).2.2.2.2.1
  have dn : (r.d:K)≠0 := by exact_mod_cast (row_certificate i).2.2.2.2.2
  have onz : (offset:K)≠0 := by exact_mod_cast offset_ne
  have x : (r.x:K)-tK=value small*(value r.w)^2/((r.d:K)*r.c^2) := by
    apply (eq_div_iff (mul_ne_zero dn (pow_ne_zero _ cn))).mpr
    rw [mul_comm]; exact (entry_value i).symm
  have un : (unit.val:K)=value small*(value prior)^2/(offset:K)^2 := by
    apply (eq_div_iff (pow_ne_zero _ onz)).mpr; rw [mul_comm]; exact prior_value.symm
  change (r.x:K)-tK=(r.d:K)*(unit.val:K)*((offset:K)*value r.w/(value prior*r.d*r.c))^2
  rw [x,un]
  field_simp [prior_ne,cn,dn,onz]

theorem row_rhs (R : Type) [Field R] [CharZero R] (i : Fin 4) :
    rhs (k R) ((row i).x:R)=(row i).d*((row i).y:R)^2 := by
  have e := congrArg (algebraMap ℚ R) (row_certificate i).2.2.2.1
  have hk : k R=257908/1147 := by norm_num [k,N,D]
  rw [rhs,hk]
  simp only [map_add,map_sub,map_pow,map_mul,map_div₀,map_ofNat,map_natCast] at e
  change ((row i).x:R)^3+(3*((row i).x:R)-257908/1147)^2=(row i).d*((row i).y:R)^2 at e
  linear_combination e

theorem affine_of_root (R : Type) [Field R] [CharZero R] (i : Fin 4) (v : R)
    (hv : v^2=(row i).d) : AffineAt R ((row i).x:R) := by
  refine ⟨⟨v*((row i).y:R),by rw [mul_pow,hv,row_rhs]⟩,?_⟩
  intro A _ l j
  have same := DFunLike.congr_fun
    (Subsingleton.elim (j.comp (algebraMap ℚ K)) (l.comp (algebraMap ℚ R))) (row i).x
  have same' : j ((row i).x:K)=l ((row i).x:R) := same
  have eq := congrArg j (frame_spec i)
  simp only [map_sub,map_mul,map_natCast,map_pow,same'] at eq
  have h := congrArg l hv
  rw [map_pow,map_natCast] at h
  refine ⟨l v*j (frame i),?_⟩
  rw [mul_pow,h,eq]
  ring

#print axioms prior_value
#print axioms offset_ne
#print axioms prior_ne
#print axioms root_coordinates
#print axioms entry_value
#print axioms frame
#print axioms frame_spec
#print axioms row_rhs
#print axioms affine_of_root

end
end OMA.SemiMagicCubes.Scale133Global.UnitCover
