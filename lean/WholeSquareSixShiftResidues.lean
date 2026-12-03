import WholeSquareSixShiftSaturation
import ExclusiveDiagonalPhi

/-! Good reduction at 7 and 13 selects the signed orbit of a rational shift. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftResidues

open WholeSquareSixShiftArithmetic
open WholeSquareSixShiftSaturation
open WholeSquareSixShiftBands
open ExclusiveDiagonalMW (curve coords coords_add coords_nsmul mulN addN zsmul_emod eq_zero_of_coords)
open ExclusiveDiagonalReduction

theorem integral_shift {p : ℕ} [pr : Fact p.Prime] {r x : ℚ} (e : r^3+2=3*x^3)
    (anis : ∀ a b : ZMod p, a^3=3*b^3 → a=0 ∧ b=0) : Intg p r ∧ Intg p x := by
  obtain ⟨a,b,c,prim,cp,ra,xb⟩ := ExclusiveDiagonalPhi.exists_primitive' r x
  have cq : (c:ℚ)≠0 := by exact_mod_cast cp.ne'
  rw [ra,xb] at e
  field_simp [cq] at e
  have intEq : a^3+2*c^3=3*b^3 := by rw [mul_comm (2:ℤ)]; exact_mod_cast e
  have ringEq := congrArg (Int.castRingHom (ZMod p)) intEq
  simp only [map_add,map_mul,map_pow,map_ofNat,Int.coe_castRingHom] at ringEq
  have unit : (c:ZMod p)≠0 := by
    intro z
    rw [z] at ringEq
    simp at ringEq
    obtain ⟨ha,hb⟩ := anis _ _ ringEq
    exact prim p pr.out ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ha,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hb,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z⟩
  have iz (t : ℤ) : Intg p (t:ℚ) := by simp [Intg]
  have cq' : ((c:ℚ):ZMod p)≠0 := by simpa using unit
  exact ⟨ra ▸ (intg_div (iz a) (iz c) cq').1,xb ▸ (intg_div (iz b) (iz c) cq').1⟩

theorem residue_orbit {p N : ℕ} [Fact p.Prime] (g : Good p (9:ℚ) (9:ZMod p))
    (p2 : p≠2) (np : 0<N)
    (period : mulN p (some ((3:ZMod p).val,(6:ZMod p).val)) N=none)
    (anis : ∀ a b : ZMod p, a^3=3*b^3 → a=0 ∧ b=0)
    {r x : ℚ} (e : r^3+2=3*x^3) {n j : ℤ}
    (rep : point (3*r*x) (3*(r^3+1)) (shift_curve e)=n • B+j • T) :
    ∃ a b : ZMod p, a^3+2=3*b^3 ∧
      (addN p (mulN p (some ((3:ZMod p).val,(6:ZMod p).val)) (n%N).toNat)
        (mulN p (some (0,(3:ZMod p).val)) (j%3).toNat)).map Prod.snd=some (3*(a^3+1)).val := by
  obtain ⟨ir,ix⟩ := integral_shift e anis
  have rd {u v : ℚ} (e : v^2=u^3+9) (i : Intg p u) :
      coords (redHom g (point u v e))=some ((u:ZMod p).val,(v:ZMod p).val) := by
    change coords (redP g (.some u v (nonsingular e)))=_
    rw [redP_some_int g _ i]; rfl
  have rb : coords (redHom g B)=some ((3:ZMod p).val,(6:ZMod p).val) := by
    simpa only [B,Rat.cast_ofNat] using rd (u:=3) (v:=6) (by norm_num) (intg_ofNat 3)
  have rt : coords (redHom g T)=some (0,(3:ZMod p).val) := by
    simpa only [T,Rat.cast_zero,Rat.cast_ofNat,ZMod.val_zero] using rd (u:=0) (v:=3) (by norm_num) intg_zero
  have ann := eq_zero_of_coords ((coords_nsmul p2 rb N).trans period)
  have annT : (3:ℕ) • redHom g T=0 := by
    have d := congrArg (redHom g) three_T
    rw [←natCast_zsmul]
    simpa only [map_zsmul,map_zero,Nat.cast_ofNat] using d
  have pt := congrArg (fun Q => coords (redHom g Q)) rep
  simp only [map_add,map_zsmul,coords_add p2,zsmul_emod np ann n,
    zsmul_emod (by decide : 0<3) annT j,coords_nsmul p2 rb,coords_nsmul p2 rt,
    rd _ (by intg_tac : Intg p (3*r*x))] at pt
  have cc := congrArg (fun q : ℚ => (q:ZMod p)) e
  rw [cast_add (intg_pow ir _) (intg_ofNat 2),cast_pow ir,cast_mul (intg_ofNat 3) (intg_pow ix _),
    cast_pow ix] at cc
  refine ⟨r,x,by simpa using cc,?_⟩
  simp only [Nat.cast_ofNat] at pt
  rw [←pt]
  simp [cast_mul (intg_ofNat 3) (intg_add (intg_pow ir 3) intg_one),
    cast_add (intg_pow ir 3) intg_one,cast_pow ir]

def yAllowed (p : ℕ) (u : Option ℕ) : Prop :=
  if p=7 then u=some 6 else u=some 1 ∨ u=some 3 ∨ u=some 6

instance (p : ℕ) (u : Option ℕ) : Decidable (yAllowed p u) := by unfold yAllowed; infer_instance

theorem allowed7 : ∀ a b : ZMod 7, a^3+2=3*b^3 → yAllowed 7 (some (3*(a^3+1)).val) := by decide
theorem allowed13 : ∀ a b : ZMod 13, a^3+2=3*b^3 → yAllowed 13 (some (3*(a^3+1)).val) := by decide +kernel

theorem sieve7 : ∀ n j : Fin 3,
    yAllowed 7 ((addN 7 (mulN 7 (some (3,6)) n) (mulN 7 (some (0,3)) j)).map Prod.snd) → n.val=1 := by decide
theorem sieve13 : ∀ (n : Fin 21) (j : Fin 3), n.val%3=1 →
    yAllowed 13 ((addN 13 (mulN 13 (some (3,6)) n) (mulN 13 (some (0,3)) j)).map Prod.snd) → j.val=0 := by decide +kernel

theorem chart_indices {r x : ℚ} (e : r^3+2=3*x^3) {n j : ℤ}
    (rep : point (3*r*x) (3*(r^3+1)) (shift_curve e)=n • B+j • T) : n%3=1 ∧ j%3=0 := by
  have g7 : Good 7 (9:ℚ) (9:ZMod 7) := ⟨intg_ofNat _,by norm_num,by decide,by decide,by decide⟩
  have g13 : Good 13 (9:ℚ) (9:ZMod 13) := ⟨intg_ofNat _,by norm_num,by decide,by decide,by decide⟩
  obtain ⟨a,b,f,res⟩ := residue_orbit (N:=3) g7 (by decide) (by decide) (by decide)
    (by decide) e rep
  have nr := sieve7 ⟨(n%3).toNat,by omega⟩ ⟨(j%3).toNat,by omega⟩ (res ▸ allowed7 a b f)
  have n3 : n%3=1 := by change (n%3).toNat=1 at nr; omega
  obtain ⟨c,d,t,rr⟩ := residue_orbit (N:=21) g13 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) e rep
  have jr := sieve13 ⟨(n%21).toNat,by omega⟩ ⟨(j%3).toNat,by omega⟩ (by dsimp; omega)
    (rr ▸ allowed13 c d t)
  exact ⟨n3,by change (j%3).toNat=0 at jr; omega⟩

theorem shift_multiple {r x : ℚ} (e : r^3+2=3*x^3)
    (span : ∃ n j : ℤ, point (3*r*x) (3*(r^3+1)) (shift_curve e)=n • B+j • T) :
    ∃ n : ℤ, n%3=1 ∧ point (3*r*x) (3*(r^3+1)) (shift_curve e)=n • B := by
  obtain ⟨n,j,rep⟩ := span
  obtain ⟨n3,j3⟩ := chart_indices e rep
  obtain ⟨k,hk⟩ := (Int.dvd_iff_emod_eq_zero).mpr j3
  rw [hk,mul_comm (3:ℤ),mul_zsmul,three_T,zsmul_zero,add_zero] at rep
  exact ⟨n,n3,rep⟩

#print axioms integral_shift
#print axioms residue_orbit
#print axioms allowed7
#print axioms allowed13
#print axioms sieve7
#print axioms sieve13
#print axioms chart_indices
#print axioms shift_multiple

end OMA.SemiMagicCubes.WholeSquareSixShiftResidues
