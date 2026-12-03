import Scale133GenusTwoGlobalOrdinaryCubicUnit

/-! A simple completion at 29 detects the cubic unit after extension to L. -/

namespace OMA.SemiMagicCubes.Scale133Global.At29

open Polynomial Scale133Local

noncomputable section

instance prime29 : Fact (Nat.Prime 29) := ⟨by decide⟩
abbrev Q := ℚ_[29]
abbrev O := ℤ_[29]
abbrev red := PadicInt.toZMod (p:=29)

theorem lift_digit (f : O[X]) (a : O) (h : red (aeval a f)=0)
    (hu : red (aeval a f.derivative)≠0) :
    ∃ t : O, aeval t f=0 ∧ red t=red a := by
  have sm (z : O) : ‖z‖<1 ↔ red z=0 := by
    rw [←RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,PadicInt.mem_nonunits]
  have un : ‖aeval a f.derivative‖=1 := le_antisymm (aeval a f.derivative).2
    (le_of_not_gt (fun e => hu ((sm _).mp e)))
  have cond : ‖aeval a f‖<‖aeval a f.derivative‖^2 := by rw [un,one_pow]; exact (sm _).mpr h
  obtain ⟨t,rt,near,_,_⟩ := hensels_lemma cond
  rw [un] at near
  exact ⟨t,rt,sub_eq_zero.mp (by simpa only [map_sub] using (sm _).mp near)⟩

def ki : O := ⟨k Q,by
  rw [show k Q=257908/1147 by norm_num [k,N,D],norm_div,
    show ‖(1147:Q)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide),div_one]
  exact Padic.norm_int_le_one (p:=29) 257908⟩

theorem ki_red : red ki=17 := by
  have e : ki*1147=(257908:O) := Subtype.ext (by change k Q*1147=257908; norm_num [k,N,D])
  have r := congrArg red e
  simp only [map_mul,map_ofNat] at r
  exact (by decide +kernel : ∀ a : ZMod 29, a*1147=257908 → a=17) _ r

abbrev tau := AdjoinRoot.root defining

theorem embedding : ∃ (j : L →+* Q) (T t : O),
    j (ι tau)=(T:Q) ∧ j θ=(t:Q) ∧ red T=15 ∧ red t=24 := by
  let f : O[X] := X^3-C 152551
  let a : O := 15
  have fe : aeval a f=a^3-152551 := by simp [f]
  have fd : aeval a f.derivative=3*a^2 := by simp [f]; norm_num
  obtain ⟨s,hs,rs⟩ := lift_digit f a (by rw [fe]; simp only [a,map_sub,map_pow,map_ofNat]; decide)
    (by rw [fd]; simp only [a,map_mul,map_pow,map_ofNat]; decide)
  have sc : s^3=(152551:O) := sub_eq_zero.mp (by simpa [f] using hs)
  let g : O[X] := X^3+C 9*X^2-C (6*ki)*X+C (ki^2)
  let b : O := 24
  have ge : aeval b g=b^3+9*b^2-6*ki*b+ki^2 := by simp [g]
  have gd : aeval b g.derivative=3*b^2+18*b-6*ki := by
    simp only [g,derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_X,derivative_C]
    simp
    ring
  obtain ⟨t,ht,rt⟩ := lift_digit g b (by rw [ge]; simp only [b,map_add,map_sub,map_mul,map_pow,map_ofNat,ki_red]; decide)
    (by rw [gd]; simp only [b,map_add,map_sub,map_mul,map_pow,map_ofNat,ki_red]; decide)
  have tc : (t:Q)^3+9*(t:Q)^2-6*k Q*(t:Q)+(k Q)^2=0 := by
    exact congrArg (fun z : O => (z:Q)) (show t^3+9*t^2-6*ki*t+ki^2=0 from by simpa [g] using ht)
  let h : F →+* Q := AdjoinRoot.lift (algebraMap ℚ Q) (s:Q) (by
    change aeval (s:Q) (X^3-C (152551:ℚ))=0
    rw [map_sub,map_pow,aeval_X,aeval_C,map_ofNat,sub_eq_zero]
    exact congrArg (fun z : O => (z:Q)) sc)
  have hk : h (k F)=k Q := by simp only [k,map_div₀,map_natCast]
  let j : L →+* Q := AdjoinRoot.lift h t (by
    simpa only [divisionPoly,eval₂_add,eval₂_sub,eval₂_pow,eval₂_C,eval₂_X,eval₂_mul,
      eval₂_ofNat,map_mul,map_pow,map_ofNat,hk] using tc)
  have es : j (ι tau)=(s:Q) := (AdjoinRoot.lift_of _).trans (AdjoinRoot.lift_root _)
  exact ⟨j,s,t,es,AdjoinRoot.lift_root _,rs.trans (map_ofNat ..),rt.trans (map_ofNat ..)⟩


open CubicUnits CubicUnitData in
theorem not_square : ¬∃ w : L, inc (unit.val:K)=w^2 := by
  obtain ⟨j,_,t,_,jt,_,rt⟩ := embedding
  let f := j.comp inc
  obtain ⟨b,hb⟩ := lift_integral f beta integral_beta
  obtain ⟨g,hg⟩ := lift_integral f gamma integral_gamma
  have ht : f tK=(t:Q) := by change j (inc tK)=_; rw [inc_root,jt]
  have hk : f (k K)=k Q := by simp only [k,map_div₀,map_natCast]
  have be : b*t=1147*(2*t-ki) := by
    apply Subtype.ext
    have e := congrArg f beta_identity
    simp only [map_mul,map_sub,map_ofNat,map_natCast,ht,hk,←hb,m] at e
    exact e
  have ge : (b-1147)*g=(75270728:O) := by
    apply Subtype.ext
    have e := congrArg f gamma_identity
    simp only [map_mul,map_sub,map_ofNat,map_natCast,←hb,←hg,m] at e
    exact e
  have br := congrArg red be
  have gr := congrArg red ge
  simp only [map_sub,map_mul,map_ofNat,rt,ki_red] at br gr
  have rb := (by decide +kernel : ∀ b : ZMod 29, b*24=1147*(2*24-17) → b=11) _ br
  have rg := (by decide +kernel : ∀ g : ZMod 29, (11-1147)*g=75270728 → g=27) _ (rb ▸ gr)
  let v : O := intEval b g u
  have hv : (v:Q)=j (inc (unit.val:K)) := by
    change (u.x:Q)+(u.y:Q)*(b:Q)+(u.z:Q)*(g:Q)=f (value u)
    simp only [value,map_add,map_mul,map_intCast,hb,hg]
  have rr : red v=15 := by
    have h : ((u.x+11*u.y+27*u.z:ℤ):ZMod 29)=15 :=
      (ZMod.intCast_mod _ 29).symm.trans (congrArg (fun z : ℤ => (z:ZMod 29)) residue_29)
    push_cast at h
    simp only [v,intEval,map_add,map_mul,map_intCast,rb,rg]
    simpa only [mul_comm] using h
  rintro ⟨w,ew⟩
  have e : (v:Q)=(j w)^2 := by rw [hv,ew,map_pow]
  have n := congrArg (fun z : Q => ‖z‖) e
  rw [norm_pow] at n
  have bound : ‖(v:Q)‖≤1 := v.2
  let W : O := ⟨j w,by nlinarith [norm_nonneg (j w)]⟩
  have er := congrArg red (show v=W^2 from Subtype.ext e)
  rw [rr,map_pow] at er
  exact (by decide +kernel : ∀ a : ZMod 29, (15:ZMod 29)≠a^2) _ er

#print axioms not_square
#print axioms prime29
#print axioms Q
#print axioms O
#print axioms red
#print axioms tau
#print axioms lift_digit
#print axioms ki
#print axioms ki_red
#print axioms embedding

end
end OMA.SemiMagicCubes.Scale133Global.At29
