import Scale133GenusTwoGlobalDyadicNorm
import Scale133GenusTwoGlobalTwoTests

/-! The ordinary-unit part has exactly four or eight survivors at this branch. -/

namespace OMA.SemiMagicCubes.Scale133Global.Dyadic

open Scale133Local UnitBound

noncomputable section

def restriction : Classes L →* Classes Q := onSq (Units.map place.toMonoidHom)

theorem restriction_iff (u : Lˣ) : restriction (u:Classes L)=1 ↔ ∃ z : Q, place (u:L)=z^2 := by
  change ((Units.map place.toMonoidHom u : Qˣ) : Classes Q)=1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨z,h⟩; exact ⟨z,congrArg Units.val h.symm⟩
  · rintro ⟨z,h⟩
    have nz : z≠0 := by intro e; apply (Units.map place.toMonoidHom u).ne_zero; change place (u:L)=0; rw [h,e]; norm_num
    exact ⟨Units.mk0 z nz,Units.ext h.symm⟩

theorem soluble_pass {q : Classes L} (h : q∈solubleClasses) : restriction q=1 := by
  obtain ⟨P,rfl⟩ := (soluble_iff_image _).mp h
  exact (restriction_iff (unitDelta P)).mpr (delta_square P)

def three : Qˣ := Units.mk0 3 (by norm_num)

theorem not_square_three (x : O) (hr : r8 x=3) : ¬∃ z : Q, (x:Q)=z^2 := by
  rintro ⟨z,eq⟩
  let Z : O := ⟨z,integral_of_square x eq.symm⟩
  have e := congrArg r8 (show x=Z^2 from Subtype.ext eq)
  rw [hr,map_pow] at e
  exact (by decide +kernel : ∀ a : ZMod 8, (3:ZMod 8)≠a^2) _ e

theorem ordinary_alternatives (q : ordinary) :
    restriction q.val=1 ∨ restriction q.val=(three:Classes Q) := by
  obtain ⟨u,eu,hs⟩ := q.2
  let U := fieldUnit L u
  have nz := (map_ne_zero place).mpr U.ne_zero
  have n := Padic.norm_eq_zpow_log_mulValuation nz
  have v := ordinary_valuation ((Padic.mulValuation (p:=2)).comap place) u
  change Padic.mulValuation (place (U:L))=1 at v
  rw [v,WithZero.log_one,zpow_zero] at n
  let x : O := ⟨place (U:L),n.le⟩
  rcases unit_residues place U hs x rfl n with e|e
  · left; rw [←eu]; exact (restriction_iff U).mpr (residue_square x e)
  · right
    rw [←eu]
    let V := Units.map place.toMonoidHom U
    change (V:Classes Q)=(three:Classes Q)
    let f := QuotientGroup.mk' (squares Q)
    have h : f (V*three)=1 := by
      obtain ⟨w,hw⟩ := residue_square (x*3) (by rw [map_mul,map_ofNat,e]; decide)
      have eq : ((V*three:Qˣ):Q)=w^2 := hw
      have nz : w≠0 := by intro ez; apply (V*three).ne_zero; rw [eq,ez]; norm_num
      exact (QuotientGroup.eq_one_iff _).mpr ⟨Units.mk0 w nz,Units.ext eq.symm⟩
    have hh : f three*f three=1 := by rw [←map_mul]; exact (QuotientGroup.eq_one_iff _).mpr ⟨three,(pow_two three)⟩
    rw [map_mul] at h
    let : CommGroup (Classes Q) := QuotientGroup.Quotient.commGroup (squares Q)
    exact mul_right_cancel (h.trans hh.symm)

def onOrdinary : normSq.ker →* Classes Q := (restriction.comp (unitClass L)).comp normSq.ker.subtype

theorem ordinary_range_bound : Nat.card onOrdinary.range≤2 := by
  classical
  let f (z : onOrdinary.range) : Bool := decide (z.val≠1)
  have cases' (z : onOrdinary.range) : z.val=1 ∨ z.val=(three:Classes Q) := by
    obtain ⟨w,hw⟩ := z.2
    rw [←hw]; exact ordinary_alternatives (ordinaryEquiv w)
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have iff : (x.val=1) ↔ (y.val=1) := by simpa [f] using he
    by_cases h : x.val=1
    · have h' : y.val=1 := iff.mp h
      exact h.trans h'.symm
    · have h' : y.val≠1 := fun e => h (iff.mpr e)
      exact ((cases' x).resolve_left h).trans ((cases' y).resolve_left h').symm
  simpa using Nat.card_le_card_of_injective f inj

theorem ordinary_survivor_count :
    Nat.card {q : ordinary // restriction q.val=1}=4 ∨
    Nat.card {q : ordinary // restriction q.val=1}=8 := by
  have eq := onOrdinary.ker.card_mul_index
  rw [Subgroup.index_eq_card,Nat.card_congr (QuotientGroup.quotientKerEquivRange onOrdinary).toEquiv,kernel_card] at eq
  have e : onOrdinary.ker ≃ {q : ordinary // restriction q.val=1} :=
    ordinaryEquiv.subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr e] at eq
  have le := ordinary_range_bound
  interval_cases v : Nat.card onOrdinary.range <;> omega

def ordinaryResidueThree : Prop :=
  ∃ (u : U L) (x : O), (∃ s : F, Algebra.norm F (u.val:L)=s^2) ∧
    (x:Q)=place (u.val:L) ∧ r8 x=3

theorem ordinary_failure_iff : (∃ q : ordinary, restriction q.val≠1) ↔ ordinaryResidueThree := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨u,eu,hs⟩ := q.2
    let U := fieldUnit L u
    have nz := (map_ne_zero place).mpr U.ne_zero
    have n := Padic.norm_eq_zpow_log_mulValuation nz
    have v := ordinary_valuation ((Padic.mulValuation (p:=2)).comap place) u
    change Padic.mulValuation (place (U:L))=1 at v
    rw [v,WithZero.log_one,zpow_zero] at n
    let x : O := ⟨place (U:L),n.le⟩
    refine ⟨u,x,hs,rfl,(unit_residues _ U hs x rfl n).resolve_left ?_⟩
    intro e
    apply h
    rw [←eu]
    exact (restriction_iff U).mpr (residue_square x e)
  · rintro ⟨u,x,hs,hx,r⟩
    refine ⟨⟨unitClass L (u:ModSq (U L)),u,rfl,hs⟩,?_⟩
    intro e
    have eq := (restriction_iff (fieldUnit L u)).mp e
    exact not_square_three x r (hx ▸ eq)

theorem ordinary_four_iff :
    Nat.card {q : ordinary // restriction q.val=1}=4 ↔ ordinaryResidueThree := by
  rw [←ordinary_failure_iff]
  let T := {q : ordinary // restriction q.val=1}
  constructor
  · intro four
    by_contra! h
    have e : T ≃ ordinary :=
      ⟨Subtype.val,fun q => ⟨q,h q⟩,fun _ => rfl,fun _ => rfl⟩
    have c := (Nat.card_congr e).trans ordinary_card
    change Nat.card T=4 at four
    omega
  · rintro ⟨q,h⟩
    refine ordinary_survivor_count.resolve_right ?_
    intro eight
    have eq : Nat.card T=Nat.card ordinary := eight.trans ordinary_card.symm
    have sur := ((Nat.bijective_iff_injective_and_card (Subtype.val : T → ordinary)).mpr
      ⟨Subtype.val_injective,eq⟩).2
    obtain ⟨w,hw⟩ := sur q
    exact h (hw ▸ w.2)

#print axioms ordinaryResidueThree
#print axioms ordinary_failure_iff
#print axioms ordinary_four_iff
#print axioms restriction
#print axioms restriction_iff
#print axioms soluble_pass
#print axioms three
#print axioms not_square_three
#print axioms ordinary_alternatives
#print axioms onOrdinary
#print axioms ordinary_range_bound
#print axioms ordinary_survivor_count

end
end OMA.SemiMagicCubes.Scale133Global.Dyadic
