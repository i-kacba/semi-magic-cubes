import Scale133GenusTwoGlobalMarkedPoints
import Scale133GenusTwoGlobalPlaces131
import Scale133GenusTwoGlobalRamifiedSupport
import Scale133GenusTwoGlobalBridge

/-! Unconditional independence modulo two of the first two marked points. -/

namespace OMA.SemiMagicCubes.Scale133Global.Marked

open Scale133Local At131

noncomputable section

def numerator (T t : O) (i : Bool) : O :=
  ki*T*(num i:O)*(den i:O)-t*((num i:O)+(den i:O)*T)^2
def scale (T : O) (i : Bool) : Q := ((num i:Q)+(den i:Q)*(T:Q))

theorem reduction (T t : O) (e : red T=127) (j : Bool) (et : red t=(digit j:ℕ)) (i : Bool) :
    red (numerator T t i)=(if j then (if i then 15 else 130) else (if i then 127 else 44)) := by
  simp only [numerator,map_sub,map_mul,map_add,map_natCast,map_pow,ki_red,e,et]
  cases j <;> cases i <;> decide

theorem clear_at (j : L →+* Q) (T t : O) (hs : j (ι Marked.tau)=(T:Q))
    (ht : j θ=(t:Q)) (i : Bool) :
    j (delta (point i))*(scale T i)^2=(numerator T t i:Q) := by
  have hk : j (ι (k F))=k Q := by simp only [k,map_div₀,map_natCast]
  have e := congrArg j (cleared i)
  simp only [map_add,map_mul,map_sub,map_pow,map_natCast,hs,ht,hk] at e
  exact e

theorem residue_of_square (g : O) (h : ∃ w : Q, (g:Q)=w^2) :
    ∃ r : ZMod 131, red g=r^2 := by
  obtain ⟨w,hw⟩ := h
  have eq := congrArg norm hw
  rw [norm_pow] at eq
  have le : ‖(g:Q)‖≤1 := g.2
  let W : O := ⟨w,by nlinarith [norm_nonneg w]⟩
  have q : g=W^2 := Subtype.ext hw
  exact ⟨red W,by rw [q,map_pow]⟩

abbrev unit (i : Bool) := unitDelta (point i)
abbrev cls (i : Bool) := squareClass (point i)

theorem nontrivial (i : Bool) : cls i≠1 := by
  intro eq
  obtain ⟨w,hw⟩ := (class_one_iff (unit i)).mp eq
  obtain ⟨j,T,t,hs,ht,rs,rt⟩ := embeddings (!i)
  have e := clear_at j T t hs ht i
  change delta (point i)=w^2 at hw
  rw [hw,map_pow,←mul_pow] at e
  obtain ⟨r,rr⟩ := residue_of_square _ ⟨_,e.symm⟩
  rw [reduction _ _ rs _ rt] at rr
  have no : ∀ a : ZMod 131, (130:ZMod 131)≠a^2 ∧ (127:ZMod 131)≠a^2 := by decide +kernel
  cases i
  · exact (no r).1 rr
  · exact (no r).2 rr

theorem product_nontrivial : cls false*cls true≠1 := by
  intro eq
  let f := QuotientGroup.mk' (squares L)
  change f (unit false)*f (unit true)=1 at eq
  rw [←map_mul] at eq
  obtain ⟨w,hw⟩ := (class_one_iff _).mp eq
  change delta (point false)*delta (point true)=w^2 at hw
  obtain ⟨j,T,t,hs,ht,rs,rt⟩ := embeddings false
  let g := numerator T t false*numerator T t true
  have e : (g:Q)=(j w*(scale T false*scale T true))^2 := by
    change (numerator T t false:Q)*(numerator T t true:Q)=_
    rw [←clear_at j T t hs ht,←clear_at j T t hs ht]
    have h := congrArg j hw
    rw [map_mul,map_pow] at h
    linear_combination ((scale T false*scale T true)^2)*h
  obtain ⟨r,rr⟩ := residue_of_square g ⟨_,e⟩
  rw [show red g=86 by rw [show red g=_ from map_mul red _ _,reduction _ _ rs _ rt,reduction _ _ rs _ rt]; decide] at rr
  exact (by decide +kernel : ∀ a : ZMod 131, (86:ZMod 131)≠a^2) r rr

theorem distinct_four {H : Type*} [CommGroup H] {a b : H} (ha : a≠1) (hb : b≠1)
    (hab : a*b≠1) (bb : b*b=1) : Function.Injective ![(1:H),a,b,a*b] := by
  have ne : a≠b := fun e => hab (e ▸ bb)
  have aab : a≠a*b := by intro e; exact hb ((mul_left_cancel (a:=a) ((mul_one a).trans e)).symm)
  have bab : b≠a*b := by intro e; exact ha ((mul_right_cancel ((one_mul b).trans e)).symm)
  intro x y he
  fin_cases x <;> fin_cases y <;> first
    | rfl
    | exact False.elim (ha he) | exact False.elim (ha he.symm)
    | exact False.elim (hb he) | exact False.elim (hb he.symm)
    | exact False.elim (hab he) | exact False.elim (hab he.symm)
    | exact False.elim (ne he) | exact False.elim (ne he.symm)
    | exact False.elim (aab he) | exact False.elim (aab he.symm)
    | exact False.elim (bab he) | exact False.elim (bab he.symm)

def fourPoints : Fin 4 → G := ![0,point false,point true,point false+point true]

theorem quotient_injection : Function.Injective (fun i : Fin 4 => (fourPoints i : G ⧸ twice G)) := by
  have bb : cls true*cls true=1 := by
    let f := QuotientGroup.mk' (squares L)
    change f (unit true)*f (unit true)=1
    rw [←map_mul]
    exact (class_one_iff _).mpr ⟨_,(pow_two _).symm⟩
  have key := distinct_four (nontrivial false) (nontrivial true) product_nontrivial bb
  have image (i : Fin 4) : (kummer (fourPoints i : G ⧸ twice G)).toMul=
      ![(1:Classes L),cls false,cls true,cls false*cls true] i := by
    rw [kummer_representative]; fin_cases i
    · exact (class_one_iff _).mpr ⟨1,by simp [fourPoints,unitDelta,delta]⟩
    · rfl
    · rfl
    · exact squareClass_mul _ _
  intro i j e
  exact key ((image i).symm.trans ((congrArg (fun q => (kummer q).toMul) e).trans (image j)))

theorem quotient_lower : 4≤Nat.card (G ⧸ twice G) := by
  let := UnitBound.quotient_finite
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ quotient_injection

theorem rank_lower [Module.Finite ℤ G] : 2≤Module.finrank ℤ G := by
  have h := quotient_lower
  rw [actual_mod_two_card] at h
  by_contra! e
  interval_cases v : Module.finrank ℤ G <;> simp_all

#print axioms unit
#print axioms cls
#print axioms numerator
#print axioms scale
#print axioms reduction
#print axioms clear_at
#print axioms residue_of_square
#print axioms nontrivial
#print axioms product_nontrivial
#print axioms distinct_four
#print axioms fourPoints
#print axioms quotient_injection
#print axioms quotient_lower
#print axioms rank_lower

end
end OMA.SemiMagicCubes.Scale133Global.Marked
