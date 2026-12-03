import Scale133GenusTwoGlobalOrdinaryCubic29
import Scale133GenusTwoGlobalOrdinaryCubicNorm
import Scale133GenusTwoGlobalMarkedLower

/-! All rational-cubic ordinary classes pass the dyadic square test whenever
their relative norm is square. -/
namespace OMA.SemiMagicCubes.Scale133Global.CubicUnits
open UnitBound CubicUnitData
noncomputable section

def fieldMap : Classes K →* Classes L := onSq (Units.map inc.toMonoidHom)
def extend : ModSq (U K) →* Classes L := fieldMap.comp (unitClass K)
def localize : ModSq (U K) →* Classes Dyadic.Q := Dyadic.restriction.comp extend
abbrev sign : ModSq (U K) := ((-1 : U K) : ModSq (U K))
abbrev gen : ModSq (U K) := (unit : ModSq (U K))

theorem global_nontrivial : extend gen≠1 := by
  intro h
  exact At29.not_square ((class_one_iff ((Units.map inc.toMonoidHom) (fieldUnit K unit))).mp h)

theorem local_unit : localize gen=1 := by
  obtain ⟨v,hv,hr⟩ := dyadic_one
  apply (Dyadic.restriction_iff ((Units.map inc.toMonoidHom) (fieldUnit K unit))).mpr
  rw [show Dyadic.place (((Units.map inc.toMonoidHom) (fieldUnit K unit):L))=(v:Dyadic.Q) from hv.symm]
  exact Dyadic.residue_square v hr

theorem bad_residues (v : Dyadic.O) (hr : Dyadic.r8 v=5 ∨ Dyadic.r8 v=7) :
    ¬∃ w : Dyadic.Q, (v:Dyadic.Q)=w^2 := by
  rintro ⟨w,hw⟩
  let W : Dyadic.O := ⟨w,Dyadic.integral_of_square _ hw.symm⟩
  have e := congrArg Dyadic.r8 (show v=W^2 from Subtype.ext hw)
  rw [map_pow] at e
  have no : ∀ a : ZMod 8, (5:ZMod 8)≠a^2 ∧ (7:ZMod 8)≠a^2 := by decide +kernel
  rcases hr with h|h
  · exact (no _).1 (h ▸ e)
  · exact (no _).2 (h ▸ e)

theorem sign_test : localize sign≠1 ∧ localize sign≠(Dyadic.three:Classes Dyadic.Q) := by
  let f := QuotientGroup.mk' (squares Dyadic.Q)
  have neg : localize sign=f (-1) := by
    change f (Units.map Dyadic.place.toMonoidHom (Units.map inc.toMonoidHom (fieldUnit K (-1))))=_
    apply congrArg f
    apply Units.ext
    change Dyadic.place (inc (-1))= -1
    simp
  rw [neg]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff _).mp h
    exact bad_residues (-1) (Or.inr (by rw [map_neg,map_one]; decide))
      ⟨w,congrArg Units.val hw.symm⟩
  · intro h
    have e : f ((-1)*Dyadic.three)=1 := by
      rw [map_mul,h]
      change f Dyadic.three*f Dyadic.three=1
      rw [←map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨_,pow_two Dyadic.three⟩
    obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff _).mp e
    exact bad_residues (-1*3) (Or.inl (by rw [map_mul,map_neg,map_one,map_ofNat]; decide))
      ⟨w,congrArg Units.val hw.symm⟩

theorem cubic_cover (q : ModSq (U K)) : q=1 ∨ q=sign ∨ q=gen ∨ q=sign*gen := by
  let : CommGroup (ModSq (U K)) := QuotientGroup.Quotient.commGroup (Sq (U K))
  have a : sign≠1 := by intro e; exact sign_test.1 (e ▸ localize.map_one)
  have b : gen≠1 := by intro e; exact global_nontrivial (e ▸ extend.map_one)
  have ab : sign*gen≠1 := by
    intro e
    have h := congrArg localize e
    rw [map_mul,local_unit,mul_one (localize sign),map_one] at h
    exact sign_test.1 h
  have bb : gen*gen=1 := by
    let f := QuotientGroup.mk' (Sq (U K))
    change f unit*f unit=1
    rw [←map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨_,pow_two unit⟩
  have inj := Marked.distinct_four a b ab bb
  let : Finite (ModSq (U K)) := Nat.finite_of_card_ne_zero (by rw [card_square_classes]; decide)
  have sur := ((Nat.bijective_iff_injective_and_card ![1,sign,gen,sign*gen]).mpr
    ⟨inj,by rw [Nat.card_fin,card_square_classes]⟩).2
  obtain ⟨i,rfl⟩ := sur q
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem inherited_ordinary (q : ordinary) (hq : ∃ v, extend v=q.val) :
    q.val=1 ∨ q.val=extend gen := by
  obtain ⟨v,hv⟩ := hq
  have out := Dyadic.ordinary_alternatives q
  rw [←hv] at out ⊢
  change localize v=1 ∨ localize v=(Dyadic.three:Classes Dyadic.Q) at out
  rcases cubic_cover v with h|h|h|h <;> subst v
  · exact Or.inl extend.map_one
  · exact (out.elim sign_test.1 sign_test.2).elim
  · exact Or.inr rfl
  · rw [map_mul,local_unit,mul_one (localize sign)] at out
    exact (out.elim sign_test.1 sign_test.2).elim

theorem inherited_passes (q : ordinary) (h : ∃ v, extend v=q.val) : Dyadic.restriction q.val=1 := by
  rcases inherited_ordinary q h with e|e
  · rw [e,map_one]
  · rw [e]; exact local_unit

#print axioms fieldMap
#print axioms extend
#print axioms localize
#print axioms sign
#print axioms gen
#print axioms global_nontrivial
#print axioms local_unit
#print axioms bad_residues
#print axioms sign_test
#print axioms cubic_cover
#print axioms inherited_ordinary
#print axioms inherited_passes

end
end OMA.SemiMagicCubes.Scale133Global.CubicUnits
