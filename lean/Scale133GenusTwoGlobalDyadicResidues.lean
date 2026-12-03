import Scale133GenusTwoGlobalDyadicPlace
import Scale133GenusTwoGlobalDyadicCensus

/-! Integral charts at the dyadic branch, including the complete finite residue check. -/

namespace OMA.SemiMagicCubes.Scale133Global.Dyadic

open Polynomial Scale133Local

noncomputable section

abbrev r8 := PadicInt.toZModPow (p:=2) 3
abbrev r1024 := PadicInt.toZModPow (p:=2) 10
abbrev down2 : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide) _

theorem down8_spec (z : O) : down8 (r1024 z)=r8 z :=
  DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p:=2) 3 10 (by decide)) z

theorem down2_spec (z : O) : down2 (r8 z)=PadicInt.toZMod z := by
  have h := DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p:=2) 1 3 (by decide)) z
  have e : PadicInt.toZModPow (p:=2) 1=PadicInt.toZMod := by
    apply ZMod.ringHom_eq_of_ker_eq
    rw [PadicInt.ker_toZModPow,PadicInt.ker_toZMod,pow_one,PadicInt.maximalIdeal_eq_span_p]
  exact h.trans (DFunLike.congr_fun e z)

theorem ki1024 : r1024 ki=540 := by
  have eq : ki*1147=(257908:O) := Subtype.ext (by change k Q*1147=257908; norm_num [k,N,D])
  have e := congrArg r1024 eq
  rw [map_mul,map_ofNat,map_ofNat] at e
  calc r1024 ki = r1024 ki*(1147*691) := by rw [show (1147:ZMod 1024)*691=1 by decide,mul_one]
       _ = 540 := by rw [←mul_assoc,e]; decide

theorem ki8 : r8 ki=4 := by rw [←down8_spec,ki1024,map_ofNat]; decide

theorem tint_root : tint^3+9*tint^2-6*ki*tint+ki^2=0 := by
  apply Subtype.ext
  have e := congrArg place theta_equation
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,mapped_k,place_spec.1] at e
  exact e

theorem tint8 : r8 tint=7 := by
  have e := congrArg r8 tint_root
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,ki8] at e
  exact (by decide +kernel : ∀ t : ZMod 8, down2 t=1 → t^3+9*t^2-6*4*t+4^2=0 → t=7)
    _ ((down2_spec tint).trans place_spec.2) e

theorem integral_residues (x y : O) (on : y^2=x^3+(3*x-ki)^2) :
    r8 x=0 ∨ r8 x=3 ∨ r8 x=7 := by
  have e := congrArg r1024 on
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,ki1024] at e
  have h := square_mask (r1024 y)
  rw [e] at h
  simpa only [down8_spec] using residue_mask _ h

theorem residue_square (z : O) (h : r8 z=1) : ∃ w : Q, (z:Q)=w^2 := by
  have eq : z-1∈(RingHom.ker r8) := by change r8 (z-1)=0; rw [map_sub,map_one,h,sub_self]
  rw [PadicInt.ker_toZModPow,←PadicInt.norm_le_pow_iff_mem_span_pow] at eq
  let f : O[X] := X^2-C z
  have ef : aeval (1:O) f=1-z := by simp [f]
  have df : aeval (1:O) f.derivative=2 := by simp [f]; norm_num
  have c : ‖aeval (1:O) f‖<‖aeval (1:O) f.derivative‖^2 := by
    rw [ef,df,norm_sub_rev,show ‖(2:O)‖=(2:ℝ)⁻¹ from Padic.norm_p]
    exact eq.trans_lt (by norm_num)
  obtain ⟨w,hw,_,_,_⟩ := hensels_lemma c
  have e : w^2=z := sub_eq_zero.mp (by simpa [f] using hw)
  exact ⟨w,congrArg (fun z : O => (z:Q)) e.symm⟩

#print axioms r8
#print axioms r1024
#print axioms down2
#print axioms down8_spec
#print axioms down2_spec
#print axioms ki1024
#print axioms ki8
#print axioms tint_root
#print axioms tint8
#print axioms integral_residues
#print axioms residue_square

end
end OMA.SemiMagicCubes.Scale133Global.Dyadic
