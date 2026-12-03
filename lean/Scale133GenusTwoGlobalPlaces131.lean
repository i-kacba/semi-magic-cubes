import Scale133GenusTwoGlobalDyadicPlace

/-! Two simple completions which detect the two already marked abscissae. -/

namespace OMA.SemiMagicCubes.Scale133Global.At131

open Polynomial Scale133Local

noncomputable section

instance prime131 : Fact (Nat.Prime 131) := ⟨by decide⟩
abbrev Q := ℚ_[131]
abbrev O := ℤ_[131]
abbrev red := PadicInt.toZMod (p:=131)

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
  exact Padic.norm_int_le_one (p:=131) 257908⟩

theorem ki_red : red ki=46 := by
  have e : ki*1147=(257908:O) := Subtype.ext (by change k Q*1147=257908; norm_num [k,N,D])
  have r := congrArg red e
  simp only [map_mul,map_ofNat] at r
  exact (by decide +kernel : ∀ a : ZMod 131, a*1147=257908 → a=46) _ r

abbrev tau := AdjoinRoot.root defining
def digit (i : Bool) : ℕ := if i then 92 else 51

theorem embeddings (i : Bool) : ∃ (j : L →+* Q) (T t : O),
    j (ι tau)=(T:Q) ∧ j θ=(t:Q) ∧ red T=127 ∧ red t=(digit i:ℕ) := by
  let f : O[X] := X^3-C 152551
  let a : O := 127
  have fe : aeval a f=a^3-152551 := by simp [f]
  have fd : aeval a f.derivative=3*a^2 := by simp [f]; norm_num
  obtain ⟨s,hs,rs⟩ := lift_digit f a (by rw [fe]; simp only [a,map_sub,map_pow,map_ofNat]; decide)
    (by rw [fd]; simp only [a,map_mul,map_pow,map_ofNat]; decide)
  have sc : s^3=(152551:O) := sub_eq_zero.mp (by simpa [f] using hs)
  let g : O[X] := X^3+C 9*X^2-C (6*ki)*X+C (ki^2)
  let b : O := digit i
  have ge : aeval b g=b^3+9*b^2-6*ki*b+ki^2 := by simp [g]
  have gd : aeval b g.derivative=3*b^2+18*b-6*ki := by
    simp only [g,derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_X,derivative_C]
    simp
    ring
  obtain ⟨t,ht,rt⟩ := lift_digit g b (by rw [ge]; simp only [b,map_add,map_sub,map_mul,map_pow,map_natCast,map_ofNat,ki_red]; cases i <;> decide)
    (by rw [gd]; simp only [b,map_add,map_sub,map_mul,map_pow,map_natCast,map_ofNat,ki_red]; cases i <;> decide)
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
  exact ⟨j,s,t,es,AdjoinRoot.lift_root _,rs.trans (map_ofNat ..),rt.trans (map_natCast ..)⟩

#print axioms prime131
#print axioms Q
#print axioms O
#print axioms red
#print axioms tau
#print axioms lift_digit
#print axioms ki
#print axioms ki_red
#print axioms digit
#print axioms embeddings

end
end OMA.SemiMagicCubes.Scale133Global.At131
