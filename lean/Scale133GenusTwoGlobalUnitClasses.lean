import Scale133GenusTwoGlobalSignature

/-! Ordinary unit square classes from Dirichlet's theorem in this cubic tower. -/

namespace OMA.SemiMagicCubes.Scale133Global.UnitBound

open NumberField NumberField.Units
open scoped BigOperators

noncomputable section

abbrev Sq (A : Type*) [CommGroup A] := (powMonoidHom (α:=A) 2).range
abbrev ModSq (A : Type*) [CommGroup A] := A ⧸ Sq A

def onSq {A B : Type*} [CommGroup A] [CommGroup B] (f : A →* B) : ModSq A →* ModSq B :=
  QuotientGroup.map (Sq A) (Sq B) f (by rintro _ ⟨z,rfl⟩; exact ⟨f z,(map_pow f z 2).symm⟩)

def equivSq {A B : Type*} [CommGroup A] [CommGroup B] (e : A ≃* B) : ModSq A ≃* ModSq B :=
  QuotientGroup.congr (Sq A) (Sq B) e (by
    ext x; constructor
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩; exact ⟨e z,(map_pow e z 2).symm⟩
    · rintro ⟨z,rfl⟩; exact ⟨(e.symm z)^2,⟨e.symm z,rfl⟩,by simp⟩)

theorem sq_prod (A B : Type*) [CommGroup A] [CommGroup B] : Sq (A×B)=(Sq A).prod (Sq B) := by
  ext ⟨x,y⟩; constructor
  · rintro ⟨⟨a,b⟩,h⟩; exact ⟨⟨a,congrArg Prod.fst h⟩,⟨b,congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩; exact ⟨(a,b),Prod.ext ha hb⟩

theorem card_sq_prod (A B : Type*) [CommGroup A] [CommGroup B] :
    Nat.card (ModSq (A×B))=Nat.card (ModSq A)*Nat.card (ModSq B) := by
  change Nat.card ((A×B) ⧸ Sq (A×B))=_
  rw [sq_prod,Nat.card_congr (QuotientGroup.prodEquiv (Sq A) (Sq B)),Nat.card_prod]

abbrev U (K : Type*) [Field K] := (𝓞 K)ˣ
abbrev Exponents (K : Type*) [Field K] [NumberField K] := Multiplicative (Fin (rank K) → ℤ)

def coordinatesProduct (K : Type*) [Field K] [NumberField K] :
    torsion K × Exponents K →* U K where
  toFun p := p.1.val * ∏ i, fundSystem K i ^ (p.2.toAdd i)
  map_one' := by simp
  map_mul' x y := by
    change (x.1.val*y.1.val)*(∏ i, fundSystem K i^(x.2.toAdd i+y.2.toAdd i))=_
    simp only [zpow_add,Finset.prod_mul_distrib]
    ac_rfl

theorem coordinates_bijective (K : Type*) [Field K] [NumberField K] :
    Function.Bijective (coordinatesProduct K) := by
  constructor
  · intro a b eq
    obtain ⟨p,_,unique⟩ := exist_unique_eq_mul_prod K (coordinatesProduct K a)
    have ha := unique (a.1,a.2.toAdd) rfl
    have hb := unique (b.1,b.2.toAdd) eq
    exact ha.trans hb.symm
  · intro u; obtain ⟨⟨t,z⟩,h,_⟩ := exist_unique_eq_mul_prod K u
    exact ⟨(t,Multiplicative.ofAdd z),h.symm⟩

theorem torsion_square_card {K : Type*} [Field K] [NumberField K] (odd : Odd (Module.finrank ℚ K)) :
    Nat.card (ModSq (torsion K))=2 := by
  have sq : Sq (torsion K)=⊥ := by
    apply bot_unique
    rintro u ⟨v,rfl⟩
    change v^2=1
    apply Subtype.ext
    rcases torsion_eq_one_or_neg_one_of_odd_finrank odd v with h|h <;>
      change (v.val)^2=1 <;> rw [h] <;> simp
  change (Sq (torsion K)).index=2
  rw [sq,Subgroup.index_bot]
  exact torsionOrder_eq_two_of_odd_finrank odd

theorem exponent_square_card (K : Type*) [Field K] [NumberField K] :
    Nat.card (ModSq (Exponents K))=2^rank K := by
  change (nsmulAddMonoidHom (α:=Fin (rank K) → ℤ) 2).range.index=_
  rw [AddSubgroup.index_range_nsmul,Module.finrank_pi,Fintype.card_fin]

theorem ordinary_square_card {K : Type*} [Field K] [NumberField K] (odd : Odd (Module.finrank ℚ K)) :
    Nat.card (ModSq (U K))=2*2^rank K := by
  let e := MulEquiv.ofBijective (coordinatesProduct K) (coordinates_bijective K)
  rw [Nat.card_congr (equivSq e.symm).toEquiv,card_sq_prod,torsion_square_card odd,exponent_square_card]

theorem tower_unit_cards : Nat.card (ModSq (U F))=4 ∧ Nat.card (ModSq (U L))=32 := by
  rw [ordinary_square_card (K:=F) (by rw [degree_field]; decide),
    ordinary_square_card (K:=L) (by rw [cubic_absolute_degree]; decide),
    unit_ranks.1,unit_ranks.2]
  decide

#print axioms onSq
#print axioms equivSq
#print axioms sq_prod
#print axioms card_sq_prod
#print axioms coordinates_bijective
#print axioms torsion_square_card
#print axioms exponent_square_card
#print axioms ordinary_square_card
#print axioms tower_unit_cards

end
end OMA.SemiMagicCubes.Scale133Global.UnitBound
