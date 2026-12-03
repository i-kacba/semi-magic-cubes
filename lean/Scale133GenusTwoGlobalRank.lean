import Scale133GenusTwoLocalParity
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-! Modulo two for finitely generated abelian groups with injective doubling. -/

namespace OMA.SemiMagicCubes.Scale133Global

open Scale133Local

variable {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]

/-- Every torsion element has a half in the torsion subgroup. -/
theorem torsion_halves (inj : Function.Injective (nsmulAddMonoidHom (α:=M) 2))
    (x : Submodule.torsion ℤ M) : ∃ t : Submodule.torsion ℤ M, (2:ℕ) • t=x := by
  let T := Submodule.torsion ℤ M
  have : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  have hi : Function.Injective (nsmulAddMonoidHom (α:=T) 2) := by
    intro a b eq
    exact Subtype.ext (inj (congrArg Subtype.val eq))
  exact Finite.surjective_of_injective hi x

theorem mod_two_card (inj : Function.Injective (nsmulAddMonoidHom (α:=M) 2)) :
    Nat.card (M ⧸ twice M) = 2^Module.finrank ℤ M := by
  let T := Submodule.torsion ℤ M
  let H := M ⧸ T
  let q := T.mkQ.toAddMonoidHom
  let f := (QuotientAddGroup.mk' (twice H)).comp q
  have surj : Function.Surjective f :=
    (QuotientAddGroup.mk'_surjective (twice H)).comp T.mkQ_surjective
  have ker : f.ker=twice M := by
    ext x
    change ((q x : H) : H ⧸ twice H)=0 ↔ ∃ z : M, (2:ℕ) • z=x
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,hz⟩ := T.mkQ_surjective y
      have zero : q (x-(2:ℕ) • z)=0 := by
        rw [map_sub,map_nsmul,show q z=y from hz,show (2:ℕ) • y=q x from hy,sub_self]
      have mem : x-(2:ℕ) • z∈T := (Submodule.Quotient.mk_eq_zero T).mp zero
      obtain ⟨t,ht⟩ := torsion_halves inj ⟨_,mem⟩
      have eq : (2:ℕ) • (t:M)=x-(2:ℕ) • z := congrArg Subtype.val ht
      exact ⟨(t:M)+z,by rw [nsmul_add,eq,sub_add_cancel]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨q z,(q.map_nsmul 2 z).symm⟩
  have equiv := (QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f surj)
  calc Nat.card (M ⧸ twice M) = Nat.card (H ⧸ twice H) := Nat.card_congr equiv.toEquiv
       _ = 2^Module.finrank ℤ H := AddSubgroup.index_range_nsmul H 2
       _ = _ := by rw [show Module.finrank ℤ H=Module.finrank ℤ M from finrank_quotient_eq_of_le_torsion le_rfl]

theorem mod_two_upper (inj : Function.Injective (nsmulAddMonoidHom (α:=M) 2))
    (rank : Module.finrank ℤ M≤2) : Nonempty ((M ⧸ twice M) ↪ Fin 4) := by
  have card := mod_two_card inj
  have : Finite (M ⧸ twice M) := Nat.finite_of_card_ne_zero (by rw [card]; positivity)
  let := Fintype.ofFinite (M ⧸ twice M)
  have bound : Fintype.card (M ⧸ twice M)≤4 := by
    rw [←Nat.card_eq_fintype_card,card]
    exact Nat.pow_le_pow_right (by decide : 0<2) rank
  exact ⟨(Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb bound)⟩

#print axioms torsion_halves
#print axioms mod_two_card
#print axioms mod_two_upper

end OMA.SemiMagicCubes.Scale133Global
