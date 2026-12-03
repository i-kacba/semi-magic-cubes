import Scale133GenusTwoGlobal151Places
import Scale133GenusTwoGlobalDescent
import Scale133GenusTwoGlobalQuadrics

/-! The 151-adic square-class restriction and an excluded norm-square S-unit. -/

namespace OMA.SemiMagicCubes.Scale133Global.At151

open Scale133Local

noncomputable section

def restriction (j : L →+* Q) : Classes L →* Classes Q :=
  QuotientGroup.map (squares L) (squares Q) (Units.map j.toMonoidHom) (by
    rintro u ⟨z,rfl⟩
    exact ⟨Units.map j.toMonoidHom z,map_pow _ _ 2 |>.symm⟩)

theorem restriction_one_iff (j : L →+* Q) (u : Lˣ) :
    restriction j (u : Classes L)=1 ↔ ∃ z : Q, j (u:L)=z^2 := by
  change ((Units.map j.toMonoidHom u : Qˣ) : Classes Q)=1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨z,h⟩; exact ⟨z,congrArg Units.val h.symm⟩
  · rintro ⟨z,h⟩
    have nz : z≠0 := by intro e; apply (Units.map j.toMonoidHom u).ne_zero; change j (u:L)=0; rw [h,e]; norm_num
    exact ⟨Units.mk0 z nz,Units.ext h.symm⟩

theorem delta_square (j : L →+* Q) (P : G) : ∃ z : Q, j (delta P)=z^2 := by
  cases P with
  | zero => exact ⟨1,by change j 1=1^2; simp⟩
  | some x y h =>
    let f := j.comp ι
    have on : (f y)^2=rhs (k Q) (f x) := by
      simpa only [rhs,map_add,map_sub,map_mul,map_pow,map_ofNat,maps_k] using congrArg f (ordinate_eq h)
    change ∃ z : Q, j (ι x-θ)=z^2
    rw [map_sub]
    exact local_square (mapped_root j) (all_near j) on

def passes (q : Classes L) : Prop := ∀ j : L →+* Q, restriction j q=1

theorem soluble_passes {q : Classes L} (h : q∈solubleClasses) : passes q := by
  obtain ⟨P,rfl⟩ := (soluble_iff_image _).mp h
  exact fun j => (restriction_one_iff j (unitDelta P)).mpr (delta_square j P)

abbrev restricted {I : Type*} (tests : I → Diagram) := {q ∈ candidates tests | passes q}

theorem upper_of_restricted {I : Type*} (tests : I → Diagram)
    (bound : Nonempty (restricted tests ↪ Fin 4)) : Nonempty ((G ⧸ twice G) ↪ Fin 4) := by
  apply upper_iff_quadrics.mpr
  have old (q : solubleClasses) : q.val∈candidates tests := by
    obtain ⟨R,hR⟩ := (soluble_iff_kummer _).mp q.2
    rw [←hR]; exact kummer_mem tests R
  let f : solubleClasses ↪ restricted tests :=
    ⟨fun q => ⟨q.val,old q,soluble_passes q.2⟩,fun _ _ h => Subtype.ext (congrArg (fun z : restricted tests => z.val) h)⟩
  exact bound.map (fun e => f.trans e)

abbrev cF : F := k F/3
abbrev cL : L := ι cF

theorem c_ne : cF≠0 := by norm_num [cF,k,N,D]

theorem rhs_c : rhs (k F) cF=cF^3 := by unfold rhs cF; ring

/-- This particular class has square norm and unit valuations outside S. -/
def excluded : Lˣ := Units.mk0 (cL*(cL-θ)) (mul_ne_zero
  (fun h => c_ne (ι.injective (h.trans (map_zero ι).symm))) (x_sub_ne cF))

theorem excluded_norm : Algebra.norm F (excluded:L)=(cF^3)^2 := by
  change Algebra.norm F (ι cF*(ι cF-θ))=_
  rw [map_mul,Algebra.norm_algebraMap,norm_theta,cubic_relative_degree,rhs_c,pow_two]

theorem excluded_unit {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (away : v (bad:L)=1) : v (excluded:L)=1 := by
  obtain ⟨u3,uk,_⟩ := good_units v away
  have ec : cL=κ/3 := by rw [cL,cF,map_div₀,map_ofNat]
  have vc : v cL=1 := by rw [ec,map_div₀,uk,u3,div_one]
  let O := v.valuationSubring
  let c : O := ⟨cL,vc.le⟩
  let t : O := ⟨θ,good_theta v uk.le⟩
  let K : O := ⟨κ,uk.le⟩
  let b := c^2+c*t+t^2+9*(c+t)-6*K
  have prod : (cL-θ)*(b:L)=cL^3 := by
    have e := congrArg ι rhs_c
    simp only [rhs,map_add,map_sub,map_mul,map_pow,map_ofNat] at e
    change (cL-θ)*(cL^2+cL*θ+θ^2+9*(cL+θ)-6*κ)=cL^3
    linear_combination e-theta_equation
  have vals := congrArg v prod
  rw [map_mul,map_pow,vc,one_pow] at vals
  have vd : v (cL-θ)=1 := le_antisymm (c-t).2 <| calc
    1 = v (cL-θ)*v (b:L) := vals.symm
    _ ≤ v (cL-θ)*1 := mul_le_mul_of_nonneg_left b.2 zero_le
    _ = _ := mul_one _
  change v (cL*(cL-θ))=1
  rw [map_mul,vc,vd,one_mul]

theorem excluded_before : (excluded : Classes L)∈candidates (fun i : Empty => i.elim) :=
  ⟨excluded,rfl,⟨cF^3,excluded_norm⟩,fun v h => ⟨1,by rw [excluded_unit v h,one_pow]⟩,
    fun i => i.elim⟩

theorem excluded_at (j : L →+* Q) : (j (excluded:L)).valuation=1 := by
  let c := k Q/3
  have jc : j cL=c := by
    have h := maps_k (j.comp ι)
    change j (ι (k F))=k Q at h
    simp only [cL,cF,map_div₀,map_ofNat,h,c]
  have u3 : ‖(3:Q)‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
  have cn : ‖c‖=(151:ℝ)⁻¹ := by rw [show c=k Q/3 from rfl,norm_div,k_norm,u3,div_one]
  have un : ‖c-j θ‖=1 := by
    have n9 : ‖(9:Q)‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
    apply (Padic.norm_eq_of_norm_sub_lt_right (z2:=(9:Q)) _).trans n9
    rw [show c-j θ-9=c-(j θ+9) by ring,n9]
    exact small_sub (by rw [cn]; norm_num) (all_near j)
  have c0 : c≠0 := by intro e; norm_num [e] at cn
  have d0 : c-j θ≠0 := by intro e; simp [e] at un
  have cv : c.valuation=1 := by
    have h := Padic.norm_eq_zpow_neg_valuation c0
    rw [cn,show (151:ℝ)⁻¹=151^(-1:ℤ) by norm_num] at h
    have eq := (zpow_right_inj₀ (by norm_num : (0:ℝ)<151) (by norm_num : (151:ℝ)≠1)).mp h
    omega
  change (j (cL*(cL-θ))).valuation=1
  rw [map_mul,map_sub,jc,Padic.valuation_mul c0 d0,cv,unit_valuation un,add_zero]

theorem excluded_nonsquare (j : L →+* Q) : restriction j (excluded : Classes L)≠1 := by
  intro e
  obtain ⟨z,h⟩ := (restriction_one_iff j excluded).mp e
  have v := congrArg Padic.valuation h
  rw [excluded_at,Padic.valuation_pow] at v
  omega

theorem excluded_after : ¬passes (excluded : Classes L) := by
  obtain ⟨j,_,_⟩ := embeddings 7 (Or.inl rfl)
  exact fun h => excluded_nonsquare j (h j)

theorem excluded_insoluble : (excluded : Classes L)∉solubleClasses := fun h => excluded_after (soluble_passes h)

theorem excluded_quadrics :
    ¬∃ z : Fin 3 → F, quad excluded z 1= -1 ∧ quad excluded z 2=0 := by
  intro h; exact excluded_insoluble ⟨excluded,rfl,⟨_,excluded_norm⟩,Or.inr h⟩

abbrev noTests (i : Empty) : Diagram := i.elim

theorem translate_member {q : Classes L} (h : q∈candidates noTests) :
    q*(excluded : Classes L)∈candidates noTests := by
  obtain ⟨u,rfl,⟨s,hs⟩,v,_⟩ := h
  refine ⟨u*excluded,rfl,⟨s*cF^3,?_⟩,?_,fun i => i.elim⟩
  · rw [Units.val_mul,map_mul,hs,excluded_norm,mul_pow]
  · intro w hw
    obtain ⟨t,wt⟩ := v w hw
    exact ⟨t,by rw [Units.val_mul,map_mul,excluded_unit w hw,mul_one,wt]⟩

theorem translate_fails {q : Classes L} (h : passes q) : ¬passes (q*(excluded : Classes L)) := by
  intro both
  apply excluded_after
  intro j
  simpa only [map_mul,h j,one_mul (restriction j (excluded : Classes L))] using both j

/-- Two disjoint copies of the classes that survive 151 fit among the original
square-norm classes with even exponents off S. -/
def two_copies : (Bool × restricted noTests) ↪ candidates noTests where
  toFun
    | (false,q) => ⟨q.val,q.2.1⟩
    | (true,q) => ⟨q.val*(excluded : Classes L),translate_member q.2.1⟩
  inj' := by
    rintro ⟨p,q⟩ ⟨t,r⟩ h
    have e := congrArg (fun s : candidates noTests => s.val) h
    cases p <;> cases t
    · exact Prod.ext rfl (Subtype.ext e)
    · change q.val=r.val*(excluded : Classes L) at e
      exact False.elim (translate_fails r.2.2 (e ▸ q.2.2))
    · change q.val*(excluded : Classes L)=r.val at e
      exact False.elim (translate_fails q.2.2 (e.symm ▸ r.2.2))
    · let : CommGroup (Classes L) := QuotientGroup.Quotient.commGroup (squares L)
      change q.val*(excluded : Classes L)=r.val*(excluded : Classes L) at e
      exact Prod.ext rfl (Subtype.ext (mul_right_cancel e))

theorem half_bound [Finite (candidates noTests)] :
    2*Nat.card (restricted noTests)≤Nat.card (candidates noTests) := by
  have h := Nat.card_le_card_of_injective two_copies two_copies.injective
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] using h

#print axioms translate_member
#print axioms translate_fails
#print axioms two_copies
#print axioms half_bound
#print axioms restriction_one_iff
#print axioms delta_square
#print axioms soluble_passes
#print axioms upper_of_restricted
#print axioms c_ne
#print axioms rhs_c
#print axioms excluded_norm
#print axioms excluded_unit
#print axioms excluded_before
#print axioms excluded_at
#print axioms excluded_nonsquare
#print axioms excluded_after
#print axioms excluded_insoluble
#print axioms excluded_quadrics

end
end OMA.SemiMagicCubes.Scale133Global.At151
