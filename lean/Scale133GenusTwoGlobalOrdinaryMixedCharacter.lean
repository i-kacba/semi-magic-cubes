import Scale133GenusTwoGlobalOrdinaryCubicImage

/-! The remaining ordinary dyadic character factors through four cosets. -/
namespace OMA.SemiMagicCubes.Scale133Global.CubicUnits
open UnitBound
noncomputable section

def anchor : normSq.ker := ⟨(intoL unit : ModSq (U L)),
  (unit_norm_square _).mpr ⟨1,by change Algebra.norm F (inc (unit.val:K))=(1:F)^2; rw [norm_unit,one_pow]⟩⟩

theorem anchor_ne : anchor≠1 := by
  intro e
  apply global_nontrivial
  have v := congrArg (fun z : normSq.ker => unitClass L z.val) e
  exact v.trans (unitClass L).map_one

theorem anchor_square : anchor^2=1 := by
  apply Subtype.ext
  let f := QuotientGroup.mk' (Sq (U L))
  change f (intoL unit)^2=1
  rw [←map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩

abbrev mixedQuotient := normSq.ker ⧸ Subgroup.zpowers anchor

theorem mixed_card : Nat.card mixedQuotient=4 := by
  have h := (Subgroup.zpowers anchor).card_mul_index
  rw [Nat.card_zpowers,orderOf_eq_prime anchor_square anchor_ne,Subgroup.index_eq_card,kernel_card] at h
  change 2*Nat.card mixedQuotient=8 at h
  omega

def mixedCharacter : mixedQuotient →* Classes Dyadic.Q :=
  QuotientGroup.lift (Subgroup.zpowers anchor) Dyadic.onOrdinary
    (Subgroup.zpowers_le.mpr (show Dyadic.onOrdinary anchor=1 from local_unit))

theorem four_iff_mixed_character :
    Nat.card {q : ordinary // Dyadic.restriction q.val=1}=4 ↔
      ∃ c : mixedQuotient, mixedCharacter c≠1 := by
  rw [Dyadic.ordinary_four_iff,←Dyadic.ordinary_failure_iff]
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨z,rfl⟩ := ordinaryEquiv.surjective q
    exact ⟨(z:mixedQuotient),h⟩
  · rintro ⟨q,h⟩
    obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨ordinaryEquiv z,h⟩

#print axioms anchor
#print axioms anchor_ne
#print axioms anchor_square
#print axioms mixedQuotient
#print axioms mixed_card
#print axioms mixedCharacter
#print axioms four_iff_mixed_character

end
end OMA.SemiMagicCubes.Scale133Global.CubicUnits
