import Scale133GenusTwoGlobalOrdinaryMixedCharacter

/-! A residue test using an arbitrary integral unit and its relative norm.
Normalization produces an integral unit of norm exactly one. -/
namespace OMA.SemiMagicCubes.Scale133Global.CubicUnits
open UnitBound
noncomputable section

theorem dyadic_norm (w : U L) : ‖Dyadic.place (w.val:L)‖=1 := by
  let W := fieldUnit L w
  have n := Padic.norm_eq_zpow_log_mulValuation ((map_ne_zero Dyadic.place).mpr W.ne_zero)
  have v := ordinary_valuation ((Padic.mulValuation (p:=2)).comap Dyadic.place) w
  change Padic.mulValuation (Dyadic.place (W:L))=1 at v
  rw [v,WithZero.log_one,zpow_zero] at n
  exact n

def atTwo : U L →* Dyadic.O where
  toFun w := ⟨Dyadic.place (w.val:L),(dyadic_norm w).le⟩
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_one' := Subtype.ext (map_one _)

def digit : U L →* ZMod 8 := Dyadic.r8.toMonoidHom.comp atTwo

theorem digit_square (w : U L) : digit w^2=1 := by
  have inv : digit w*digit w⁻¹=1 := by rw [←map_mul,mul_inv_cancel,map_one]
  exact (by decide +kernel : ∀ a b : ZMod 8, a*b=1 → a^2=1) _ _ inv

def balance (w : U L) : U L := w^3/extUnit (normUnit w)

theorem norm_balance (w : U L) : normUnit (balance w)=1 := by
  rw [balance,map_div,map_pow,norm_ext,div_self']

theorem balance_digits (w : U L) : digit (balance w)*digit (extUnit (normUnit w))=digit w := by
  rw [←map_mul,balance,div_mul_cancel,map_pow,pow_succ,digit_square,one_mul]

theorem mismatch_iff_norm_one :
    (∃ w : U L, digit w≠digit (extUnit (normUnit w))) ↔
      ∃ u : U L, normUnit u=1 ∧ digit u=3 := by
  constructor
  · rintro ⟨w,hw⟩
    let u := balance w
    have n : Algebra.norm F (u.val:L)=1 := congrArg (fun z : U F => (z.val:F)) (norm_balance w)
    have t := Dyadic.unit_residues Dyadic.place (fieldUnit L u) ⟨1,n.trans (one_pow _).symm⟩ (atTwo u) rfl
    refine ⟨u,norm_balance w,(t (dyadic_norm u)).resolve_left ?_⟩
    intro h
    change digit (balance w)=1 at h
    have a := balance_digits w
    rw [h,one_mul] at a
    exact hw a.symm
  · rintro ⟨u,hn,h⟩
    refine ⟨u,?_⟩
    rw [hn,map_one,map_one,h]
    decide

theorem ordinary_iff_mismatch : Dyadic.ordinaryResidueThree ↔
    ∃ w : U L, digit w≠digit (extUnit (normUnit w)) := by
  constructor
  · rintro ⟨u,x,hs,hx,h⟩
    obtain ⟨b,hb⟩ := integer_square (normUnit u) hs.choose_spec
    have dg : digit u=3 := by change Dyadic.r8 (atTwo u)=3; rw [show atTwo u=x from Subtype.ext hx.symm,h]
    refine ⟨u,?_⟩
    rw [hb,map_pow,map_pow,digit_square,dg]
    decide
  · intro hm
    obtain ⟨u,hn,h⟩ := mismatch_iff_norm_one.mp hm
    have eq : Algebra.norm F (u.val:L)=1 := congrArg (fun z : U F => (z.val:F)) hn
    exact ⟨u,atTwo u,⟨1,eq.trans (one_pow _).symm⟩,rfl,h⟩

theorem four_iff_mismatch :
    Nat.card {q : ordinary // Dyadic.restriction q.val=1}=4 ↔
      ∃ w : U L, digit w≠digit (extUnit (normUnit w)) :=
  Dyadic.ordinary_four_iff.trans ordinary_iff_mismatch

theorem eight_iff_match :
    Nat.card {q : ordinary // Dyadic.restriction q.val=1}=8 ↔
      ∀ w : U L, digit w=digit (extUnit (normUnit w)) := by
  constructor
  · intro eight w
    by_contra h
    have four := four_iff_mismatch.mpr ⟨w,h⟩
    omega
  · intro h
    exact Dyadic.ordinary_survivor_count.resolve_left (fun four =>
      let ⟨w,hw⟩ := four_iff_mismatch.mp four
      hw (h w))

#print axioms dyadic_norm
#print axioms atTwo
#print axioms digit
#print axioms digit_square
#print axioms balance
#print axioms norm_balance
#print axioms balance_digits
#print axioms mismatch_iff_norm_one
#print axioms ordinary_iff_mismatch
#print axioms four_iff_mismatch
#print axioms eight_iff_match

end
end OMA.SemiMagicCubes.Scale133Global.CubicUnits
