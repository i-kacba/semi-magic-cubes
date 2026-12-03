import Scale133GenusTwoGlobalIndependentUnit
import Scale133GenusTwoGlobalRamifiedSupport

/-! The two independent exclusions and their effect on the original
candidate bound and the actual Kummer image. -/

namespace OMA.SemiMagicCubes.Scale133Global.UnitImage

open Scale133Local At151 UnitBound

noncomputable section

def dyadicUnits : Lˣ →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd ((Dyadic.place (u:L)).valuation : ZMod 2)
  map_one' := by change ((Dyadic.place (1:L)).valuation : ZMod 2)=0; simp
  map_mul' u v := by
    change ((Dyadic.place ((u:L)*(v:L))).valuation : ZMod 2)=
      ((Dyadic.place (u:L)).valuation : ZMod 2)+((Dyadic.place (v:L)).valuation : ZMod 2)
    rw [map_mul,Padic.valuation_mul ((map_ne_zero _).mpr u.ne_zero) ((map_ne_zero _).mpr v.ne_zero),Int.cast_add]

def dyadic : Classes L →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift (squares L) dyadicUnits (by
    rintro u ⟨v,rfl⟩
    change ((Dyadic.place ((v:L)^2)).valuation : ZMod 2)=0
    rw [map_pow,Padic.valuation_pow]
    apply ZMod.intCast_eq_zero_iff_even.mpr
    exact ⟨(Dyadic.place (v:L)).valuation,by ring⟩)

theorem dyadic_iff (u : Lˣ) : dyadic (u : Classes L)=1 ↔ Even (Dyadic.place (u:L)).valuation :=
  ZMod.intCast_eq_zero_iff_even

theorem dyadic_soluble {q : Classes L} (h : q∈solubleClasses) : dyadic q=1 := by
  obtain ⟨P,rfl⟩ := (soluble_iff_image _).mp h
  exact (dyadic_iff (unitDelta P)).mpr (Dyadic.even_delta P)

theorem extra_fails2 : dyadic (extra : Classes L)≠1 := by
  intro e
  have h := (dyadic_iff extra).mp e
  rw [extra_at2] at h
  exact (by decide : ¬Even (13:ℤ)) h

theorem excluded_at2 : (Dyadic.place (excluded:L)).valuation=2 := by
  have n := Padic.norm_eq_zpow_neg_valuation ((map_ne_zero Dyadic.place).mpr excluded.ne_zero)
  rw [excluded_dyadic_norm,show (2:ℝ)⁻¹^2=2^(-2:ℤ) by norm_num] at n
  have v := (zpow_right_inj₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp n
  omega

theorem excluded_passes2 : dyadic (excluded : Classes L)=1 := by
  apply (dyadic_iff _).mpr
  rw [excluded_at2]; decide

theorem independent_tests :
    (¬passes (excluded : Classes L) ∧ dyadic (excluded : Classes L)=1) ∧
    (passes (extra : Classes L) ∧ dyadic (extra : Classes L)≠1) :=
  ⟨⟨excluded_after,excluded_passes2⟩,extra_passes151,extra_fails2⟩

theorem extra_quadrics : ¬∃ z : Fin 3 → F, quad extra z 1= -1 ∧ quad extra z 2=0 := by
  intro h; exact extra_fails2 (dyadic_soluble ⟨extra,rfl,⟨_,extra_norm⟩,Or.inr h⟩)

theorem dyadic_ordinary (q : ordinary) : dyadic q.val=1 := by
  obtain ⟨u,eu,_⟩ := q.2
  rw [←eu]
  apply (dyadic_iff (fieldUnit L u)).mpr
  have e := ordinary_valuation ((Padic.mulValuation (p:=2)).comap Dyadic.place) u
  change Padic.mulValuation (Dyadic.place (fieldUnit L u:L))=1 at e
  have nz := (map_ne_zero Dyadic.place).mpr (fieldUnit L u).ne_zero
  have v := Padic.norm_eq_zpow_log_mulValuation nz
  rw [e,WithZero.log_one,zpow_zero] at v
  have h := Padic.norm_eq_zpow_neg_valuation nz
  rw [v,show (1:ℝ)=2^(0:ℤ) by norm_num] at h
  have eq := (zpow_right_inj₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp h
  exact ⟨0,by omega⟩

abbrev survivors := {q ∈ restricted noTests | dyadic q=1}

theorem extra_translate {q : Classes L} (h : q∈restricted noTests) :
    q*(extra : Classes L)∈restricted noTests := by
  obtain ⟨⟨u,rfl,⟨s,hs⟩,hv,_⟩,hp⟩ := h
  refine ⟨⟨u*extra,rfl,⟨s*(nDer^2*cF^3),?_⟩,?_,fun i => i.elim⟩,?_⟩
  · rw [Units.val_mul,map_mul,hs,extra_norm]; ring
  · intro w hw; obtain ⟨t,wt⟩ := hv w hw
    exact ⟨t,by rw [Units.val_mul,map_mul,extra_unit w hw,mul_one,wt]⟩
  · intro j; rw [map_mul,hp j,extra_passes151 j,one_mul (1:Classes Q)]

theorem extra_translate_fails {q : Classes L} (h : dyadic q=1) : dyadic (q*(extra : Classes L))≠1 := by
  rw [map_mul,h,one_mul]; exact extra_fails2

def dyadicCopies : (Bool × survivors) ↪ restricted noTests where
  toFun
    | (false,q) => ⟨q.val,q.2.1⟩
    | (true,q) => ⟨q.val*(extra : Classes L),extra_translate q.2.1⟩
  inj' := by
    rintro ⟨p,q⟩ ⟨s,t⟩ h
    have e := congrArg (fun z : restricted noTests => z.val) h
    cases p <;> cases s
    · exact Prod.ext rfl (Subtype.ext e)
    · change q.val=t.val*(extra : Classes L) at e
      exact False.elim (extra_translate_fails t.2.2 (e ▸ q.2.2))
    · change q.val*(extra : Classes L)=t.val at e
      exact False.elim (extra_translate_fails q.2.2 (e.symm ▸ t.2.2))
    · let : CommGroup (Classes L) := QuotientGroup.Quotient.commGroup (squares L)
      change q.val*(extra : Classes L)=t.val*(extra : Classes L) at e
      exact Prod.ext rfl (Subtype.ext (mul_right_cancel e))

theorem dyadicCopies_surjective : Function.Surjective dyadicCopies := by
  intro q
  by_cases h : dyadic q.val=1
  · exact ⟨(false,⟨q.val,q.2,h⟩),rfl⟩
  · have zz : ∀ a b : Multiplicative (ZMod 2), a≠1 → b≠1 → a*b=1 := by decide +kernel
    have hg : dyadic (q.val*(extra : Classes L))=1 := by rw [map_mul]; exact zz _ _ h extra_fails2
    let r : survivors := ⟨q.val*(extra : Classes L),extra_translate q.2,hg⟩
    refine ⟨(true,r),Subtype.ext ?_⟩
    change (q.val*(extra : Classes L))*(extra : Classes L)=q.val
    let mk := QuotientGroup.mk' (squares L)
    have sq : mk (extra^2)=1 := (QuotientGroup.eq_one_iff _).mpr ⟨extra,rfl⟩
    change (q.val*mk extra)*mk extra=q.val
    rw [mul_assoc,←pow_two,←map_pow,sq,mul_one q.val]

def kummerBoth : (G ⧸ twice G) ↪ survivors where
  toFun q := ⟨(kummerRestricted q).val,(kummerRestricted q).2,dyadic_soluble ((soluble_iff_kummer _).mpr ⟨q,rfl⟩)⟩
  inj' _ _ h := kummer_injective (congrArg Subtype.val h)

instance finiteAt151 : Finite (restricted noTests) := Finite.of_injective
  (fun q : restricted noTests => (⟨q.val,q.2.1⟩ : rawCandidates))
  (fun _ _ h => Subtype.ext (congrArg (fun z : rawCandidates => z.val) h))

instance finiteBoth : Finite survivors := Finite.of_injective
  (fun q : survivors => (⟨q.val,q.2.1⟩ : restricted noTests))
  (fun _ _ h => Subtype.ext (congrArg (fun z : restricted noTests => z.val) h))

theorem dyadic_half : 2*Nat.card survivors≤Nat.card (restricted noTests) := by
  have h := Nat.card_le_card_of_injective dyadicCopies dyadicCopies.injective
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] using h

theorem dyadic_half_exact : 2*Nat.card survivors=Nat.card (restricted noTests) := by
  have e := Equiv.ofBijective dyadicCopies ⟨dyadicCopies.injective,dyadicCopies_surjective⟩
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] using Nat.card_congr e

theorem quarter_bound : 4*Nat.card survivors≤Nat.card rawCandidates := by
  have h := At151.half_bound
  change 2*Nat.card (restricted noTests)≤Nat.card rawCandidates at h
  have b := dyadic_half
  omega

theorem quotient_two_tests : Nat.card (G ⧸ twice G)≤2^64*Nat.card idealTwo := by
  have h := Nat.card_le_card_of_injective kummerBoth kummerBoth.injective
  have a := quarter_bound
  have b := ramified_candidate_bound
  omega

theorem ordinary_after_both : Nat.card {q : ordinary // q.val∈survivors}=8 := by
  let e : {q : ordinary // q.val∈survivors} ≃ ordinary :=
    ⟨Subtype.val,fun q => ⟨q,⟨ordinary_candidates q,ordinary_all_pass q⟩,dyadic_ordinary q⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact (Nat.card_congr e).trans ordinary_card

theorem eight_survive : 8≤Nat.card survivors := by
  let f (q : ordinary) : survivors := ⟨q.val,⟨ordinary_candidates q,ordinary_all_pass q⟩,dyadic_ordinary q⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun z : survivors => z.val) e)
  rw [←ordinary_card]
  exact Nat.card_le_card_of_injective f inj

theorem ordinary_image151 : Set.range (fun (q : ordinary) (i : Fin 3) => restriction (At151.place i) q.val)
    ={fun _ : Fin 3 => (1 : Classes Q)} := by
  ext f
  constructor
  · rintro ⟨q,rfl⟩; exact funext (ordinary_three q)
  · rintro rfl
    have nonempty : Nonempty ordinary := (Nat.card_pos_iff.mp (by rw [ordinary_card]; decide : 0<Nat.card ordinary)).1
    obtain ⟨q⟩ := nonempty
    exact ⟨q,funext (ordinary_three q)⟩

theorem survivors_no_four : ¬Nonempty (survivors ↪ Fin 4) := by
  rintro ⟨e⟩
  have h := Nat.card_le_card_of_injective e e.injective
  rw [Nat.card_fin] at h
  have b := eight_survive
  omega

#print axioms survivors_no_four
#print axioms ordinary_image151
#print axioms dyadicCopies_surjective
#print axioms dyadic_half_exact
#print axioms eight_survive
#print axioms dyadicUnits
#print axioms dyadic
#print axioms dyadic_iff
#print axioms dyadic_soluble
#print axioms extra_fails2
#print axioms excluded_at2
#print axioms excluded_passes2
#print axioms independent_tests
#print axioms extra_quadrics
#print axioms dyadic_ordinary
#print axioms extra_translate
#print axioms extra_translate_fails
#print axioms dyadicCopies
#print axioms kummerBoth
#print axioms finiteAt151
#print axioms finiteBoth
#print axioms dyadic_half
#print axioms quarter_bound
#print axioms quotient_two_tests
#print axioms ordinary_after_both

end
end OMA.SemiMagicCubes.Scale133Global.UnitImage
