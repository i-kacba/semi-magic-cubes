import Scale133GenusTwoGlobalUnitClasses
import Scale133GenusTwoGlobalDescent
import Mathlib.NumberTheory.NumberField.Norm

/-! The exact ordinary-unit contribution to the norm-square candidates. -/

namespace OMA.SemiMagicCubes.Scale133Global.UnitBound

open NumberField

noncomputable section

def extUnit : U F →* U L := Units.map (algebraMap (𝓞 F) (𝓞 L)).toMonoidHom
def normUnit : U L →* U F := Units.map (RingOfIntegers.norm F)
def normSq : ModSq (U L) →* ModSq (U F) := onSq normUnit

theorem norm_ext (u : U F) : normUnit (extUnit u)=u^3 := by
  apply Units.ext
  change RingOfIntegers.norm F (algebraMap (𝓞 F) (𝓞 L) u.val)=u.val^3
  rw [RingOfIntegers.norm_algebraMap,cubic_relative_degree]

theorem norm_section (q : ModSq (U F)) : normSq (onSq extUnit q)=q := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective q
  change ((normUnit (extUnit u) : U F) : ModSq (U F))=(u : ModSq (U F))
  rw [norm_ext,QuotientGroup.eq_iff_div_mem]
  exact ⟨u,by change u^2=u^3/u; rw [pow_succ u 2,mul_div_cancel_right]⟩

theorem kernel_card : Nat.card normSq.ker=8 := by
  have sur : Function.Surjective normSq := fun q => ⟨onSq extUnit q,norm_section q⟩
  have c := normSq.ker.card_mul_index
  rw [Subgroup.index_eq_card,Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective normSq sur).toEquiv,
    tower_unit_cards.1,tower_unit_cards.2] at c
  omega

def fieldUnit (K : Type*) [Field K] [NumberField K] : U K →* Kˣ :=
  Units.map (algebraMap (𝓞 K) K).toMonoidHom

def unitClass (K : Type*) [Field K] [NumberField K] : ModSq (U K) →* Classes K := onSq (fieldUnit K)

theorem integer_square {K : Type*} [Field K] [NumberField K] (u : U K) {r : K}
    (h : (u.val:K)=r^2) : ∃ t : U K, u=t^2 := by
  have h2 : IsIntegral ℤ (r^2) := h ▸ u.val.2
  let a : 𝓞 K := ⟨r,h2.of_pow (by decide : 0<2)⟩
  have sq : a^2=u.val := Subtype.ext h.symm
  have unit : IsUnit a := (isUnit_pow_iff (by decide : 2≠0)).mp (sq ▸ u.isUnit)
  obtain ⟨t,ht⟩ := unit
  exact ⟨t,Units.ext (by change u.val=t.val^2; rw [ht,sq])⟩

theorem unitClass_injective (K : Type*) [Field K] [NumberField K] : Function.Injective (unitClass K) := by
  apply (injective_iff_map_eq_one _).mpr
  intro q h; obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective q
  change (fieldUnit K u : Classes K)=1 at h
  rw [QuotientGroup.eq_one_iff] at h ⊢
  obtain ⟨r,hr⟩ := h
  obtain ⟨t,ht⟩ := integer_square u (congrArg Units.val hr.symm)
  exact ⟨t,ht.symm⟩

theorem unit_norm_square (u : U L) :
    normSq (u : ModSq (U L))=1 ↔ ∃ s : F, Algebra.norm F (u.val:L)=s^2 := by
  change (normUnit u : ModSq (U F))=1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b.val,congrArg (fun z : U F => (z.val:F)) hb.symm⟩
  · rintro ⟨s,hs⟩
    obtain ⟨b,hb⟩ := integer_square (normUnit u) hs
    exact ⟨b,hb.symm⟩

/-- Field square classes represented by an ordinary unit of square norm. -/
def ordinary : Set (Classes L) := {q | ∃ u : U L, unitClass L (u : ModSq (U L))=q ∧
  ∃ s : F, Algebra.norm F (u.val:L)=s^2}

def ordinaryEquiv : normSq.ker ≃ ordinary :=
  let f (z : normSq.ker) : ordinary := ⟨unitClass L z.val,by
    obtain ⟨u,hu⟩ := QuotientGroup.mk_surjective z.val
    exact ⟨u,congrArg (unitClass L) hu,(unit_norm_square u).mp (hu ▸ z.2)⟩⟩
  Equiv.ofBijective f ⟨fun _ _ h => Subtype.ext (unitClass_injective L (congrArg (fun z : ordinary => z.val) h)),by
    rintro ⟨q,u,hu,hs⟩; exact ⟨⟨u,(unit_norm_square u).mpr hs⟩,Subtype.ext hu⟩⟩

theorem ordinary_card : Nat.card ordinary=8 := (Nat.card_congr ordinaryEquiv.symm).trans kernel_card

theorem ordinary_valuation {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (u : U L) : v (u.val:L)=1 := by
  have bound (z : 𝓞 L) : v (z:L)≤1 := by
    have hi : IsIntegral v.valuationSubring (z:L) := z.2.tower_top
    obtain ⟨w,hw⟩ := (isIntegrallyClosed_iff L).mp (inferInstance : IsIntegrallyClosed v.valuationSubring) hi
    rw [←hw]; exact w.2
  apply le_antisymm (bound _)
  have e : v (u.val:L)*v ((u⁻¹).val:L)=1 := by
    rw [←map_mul,←map_one v]; exact congrArg v (congrArg (algebraMap (𝓞 L) L) u.val_inv)
  calc 1 = _ := e.symm
       _ ≤ v (u.val:L)*1 := mul_le_mul_of_nonneg_left (bound _) zero_le
       _ = _ := mul_one _

theorem ordinary_candidates (q : ordinary) : q.val∈candidates (fun i : Empty => i.elim) := by
  obtain ⟨u,hu,hs⟩ := q.2
  exact ⟨fieldUnit L u,hu,hs,fun v _ => ⟨1,by change v (u.val:L)=1^2; rw [ordinary_valuation,one_pow]⟩,fun i => i.elim⟩

#print axioms norm_ext
#print axioms norm_section
#print axioms kernel_card
#print axioms integer_square
#print axioms unitClass_injective
#print axioms unit_norm_square
#print axioms ordinaryEquiv
#print axioms ordinary_card
#print axioms ordinary_valuation
#print axioms ordinary_candidates

end
end OMA.SemiMagicCubes.Scale133Global.UnitBound
