import Scale133GenusTwoGlobalOrdinaryCubicProducts
import Scale133GenusTwoGlobalMarkedSpan

/-! The ordinary cubic unit is outside the four marked Kummer classes. -/

namespace OMA.SemiMagicCubes.Scale133Global.At67

open Polynomial Scale133Local

noncomputable section

instance prime67 : Fact (Nat.Prime 67) := ⟨by decide⟩
abbrev Q := ℚ_[67]
abbrev O := ℤ_[67]
abbrev red := PadicInt.toZMod (p:=67)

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
  exact Padic.norm_int_le_one (p:=67) 257908⟩

theorem ki_red : red ki=45 := by
  have e : ki*1147=(257908:O) := Subtype.ext (by change k Q*1147=257908; norm_num [k,N,D])
  have r := congrArg red e
  simp only [map_mul,map_ofNat] at r
  exact (by decide +kernel : ∀ a : ZMod 67, a*1147=257908 → a=45) _ r

abbrev tau := AdjoinRoot.root defining

theorem embedding : ∃ (j : L →+* Q) (T t : O),
    j (ι tau)=(T:Q) ∧ j θ=(t:Q) ∧ red T=65 ∧ red t=12 := by
  let f : O[X] := X^3-C 152551
  let a : O := 65
  have fe : aeval a f=a^3-152551 := by simp [f]
  have fd : aeval a f.derivative=3*a^2 := by simp [f]; norm_num
  obtain ⟨s,hs,rs⟩ := lift_digit f a (by rw [fe]; simp only [a,map_sub,map_pow,map_ofNat]; decide)
    (by rw [fd]; simp only [a,map_mul,map_pow,map_ofNat]; decide)
  have sc : s^3=(152551:O) := sub_eq_zero.mp (by simpa [f] using hs)
  let g : O[X] := X^3+C 9*X^2-C (6*ki)*X+C (ki^2)
  let b : O := 12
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
theorem unit_digit (j : L →+* Q) (t : O) (jt : j θ=(t:Q)) (rt : red t=12) :
    ∃ v : O, (v:Q)=j (inc (unit.val:K)) ∧ red v=18 := by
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
  have rb := (by decide +kernel : ∀ b : ZMod 67, b*12=1147*(2*12-45) → b=53) _ br
  have rg := (by decide +kernel : ∀ g : ZMod 67, (53-1147)*g=75270728 → g=7) _ (rb ▸ gr)
  let v : O := intEval b g u
  have hv : (v:Q)=j (inc (unit.val:K)) := by
    change (u.x:Q)+(u.y:Q)*(b:Q)+(u.z:Q)*(g:Q)=f (value u)
    simp only [value,map_add,map_mul,map_intCast,hb,hg]
  have rr : red v=18 := by
    have h : ((u.x+53*u.y+7*u.z:ℤ):ZMod 67)=18 :=
      (ZMod.intCast_mod _ 67).symm.trans (congrArg (fun z : ℤ => (z:ZMod 67)) (by decide +kernel : (u.x+53*u.y+7*u.z)%67=18))
    push_cast at h
    simp only [v,intEval,map_add,map_mul,map_intCast,rb,rg]
    simpa only [mul_comm] using h
  exact ⟨v,hv,rr⟩

def loc (j : L →+* Q) : Classes L →* Classes Q := UnitBound.onSq (Units.map j.toMonoidHom)

theorem loc_iff (j : L →+* Q) (u : Lˣ) : loc j (u:Classes L)=1 ↔ ∃ z : Q, j (u:L)=z^2 := by
  change ((Units.map j.toMonoidHom u : Qˣ) : Classes Q)=1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨z,h⟩; exact ⟨z,congrArg Units.val h.symm⟩
  · rintro ⟨z,h⟩
    have nz : z≠0 := by intro e; apply (Units.map j.toMonoidHom u).ne_zero; change j (u:L)=0; rw [h,e]; norm_num
    exact ⟨Units.mk0 z nz,Units.ext h.symm⟩

open CubicUnits in
theorem separates_unit (j : L →+* Q) (t : O) (jt : j θ=(t:Q)) (rt : red t=12) :
    loc j (extend gen)≠1 := by
  obtain ⟨v,hv,rr⟩ := unit_digit j t jt rt
  intro h
  obtain ⟨w,ew⟩ := (loc_iff j (Units.map inc.toMonoidHom (UnitBound.fieldUnit K unit))).mp h
  change j (inc (unit.val:K))=w^2 at ew
  have e := hv.trans ew
  have n := congrArg (fun z : Q => ‖z‖) e
  rw [norm_pow] at n
  have bound : ‖(v:Q)‖≤1 := v.2
  let W : O := ⟨w,by nlinarith [norm_nonneg w]⟩
  have er := congrArg red (show v=W^2 from Subtype.ext e)
  rw [rr,map_pow] at er
  exact (by decide +kernel : ∀ a : ZMod 67, (18:ZMod 67)≠a^2) _ er

open Marked in
theorem marked_square (j : L →+* Q) (T t : O) (hs : j (ι Marked.tau)=(T:Q))
    (ht : j θ=(t:Q)) (rs : red T=65) (rt : red t=12) (i : Bool) : loc j (cls i)=1 := by
  let d : O := (num i:O)+(den i:O)*T
  let g := ki*T*(num i:O)*(den i:O)-t*d^2
  have eq : j (delta (point i))*(d:Q)^2=(g:Q) := by
    have e := congrArg j (cleared i)
    have hk : j (ι (k F))=k Q := by simp only [k,map_div₀,map_natCast]
    simp only [map_add,map_mul,map_sub,map_pow,map_natCast,hs,ht,hk] at e
    exact e
  have rd : red d=if i then 6 else 52 := by
    simp only [d,map_add,map_mul,map_natCast,rs]
    cases i <;> decide
  have dn : (d:Q)≠0 := by
    intro z
    have e : d=0 := Subtype.ext z
    rw [e,map_zero] at rd
    cases i <;> revert rd <;> decide
  have rg : red g=if i then 56 else 19 := by
    simp only [g,map_sub,map_mul,map_pow,map_natCast,rs,rt,rd,ki_red]
    cases i <;> decide
  let f : O[X] := Polynomial.X^2-C g
  let a : O := if i then 18 else 32
  have ra : red a=if i then 18 else 32 := by cases i <;> exact map_ofNat ..
  obtain ⟨w,hw,_⟩ := lift_digit f a (by
    rw [show aeval a f=a^2-g by simp [f],map_sub,map_pow,rg,ra]
    cases i <;> decide) (by
    simp only [f,derivative_sub,derivative_X_pow,derivative_C,sub_zero,Nat.cast_ofNat,Nat.reduceSub,
      pow_one,map_mul,aeval_X,map_ofNat,ra]
    cases i <;> decide)
  have w2 : w^2=g := sub_eq_zero.mp (by simpa [f] using hw)
  have h : (w:Q)^2=(g:Q) := congrArg (fun z : O => (z:Q)) w2
  apply (loc_iff j (unitDelta (point i))).mpr
  refine ⟨(w:Q)/d,?_⟩
  change j (delta (point i))=_
  rw [div_pow,eq_div_iff (pow_ne_zero _ dn),eq,h]

open Marked CubicUnits in
theorem outside_marks (i : Fin 4) : squareClass (fourPoints i)≠extend gen := by
  obtain ⟨j,T,t,hs,ht,rs,rt⟩ := embedding
  have pass := marked_square j T t hs ht rs rt
  have zero : squareClass (0:G)=1 := (class_one_iff _).mpr ⟨1,by simp [unitDelta,delta]⟩
  have ok : loc j (squareClass (fourPoints i))=1 := by
    fin_cases i
    · change loc j (squareClass 0)=1; rw [zero,map_one]
    · exact pass false
    · exact pass true
    · change loc j (squareClass (point false+point true))=1
      rw [squareClass_mul,map_mul,pass false,pass true,one_mul (1:Classes Q)]
  intro h
  exact separates_unit j t ht rt (h ▸ ok)

open Marked CubicUnits in
theorem upper_excludes_unit (upper : Nonempty ((G ⧸ twice G) ↪ Fin 4)) :
    extend gen∉solubleClasses := by
  intro sol
  obtain ⟨i,hi⟩ := upper_iff_marked_quadrics.mp upper _ sol
  exact outside_marks i hi

open CubicUnits in
theorem rank_three_if_soluble [Module.Finite ℤ G] (sol : extend gen∈solubleClasses) :
    3≤Module.finrank ℤ G := by
  by_contra! h
  exact upper_excludes_unit (actual_upper_of_rank (by omega)) sol

#print axioms loc_iff
#print axioms rank_three_if_soluble
#print axioms prime67
#print axioms Q
#print axioms O
#print axioms red
#print axioms tau
#print axioms lift_digit
#print axioms ki
#print axioms ki_red
#print axioms embedding
#print axioms unit_digit
#print axioms loc
#print axioms separates_unit
#print axioms marked_square
#print axioms outside_marks
#print axioms upper_excludes_unit

end
end OMA.SemiMagicCubes.Scale133Global.At67
