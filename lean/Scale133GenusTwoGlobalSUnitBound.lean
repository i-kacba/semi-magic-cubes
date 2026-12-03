import Scale133GenusTwoGlobalClassBound
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.LinearAlgebra.FreeModule.PID

/-! A class-number-independent bound for field square classes represented by
actual S-units of square norm. We use the image lattice of the S-valuations. -/

namespace OMA.SemiMagicCubes.Scale133Global.UnitBound

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

noncomputable section

abbrev S : Set V := {v | (bad:R)∈v.asIdeal}
abbrev sunits := S.unit L

/-- All field square classes represented by a true S-unit whose relative norm is a square. -/
def sUnitClasses : Set (Classes L) := {q | ∃ u : sunits, (u.val : Classes L)=q ∧ fieldNormSq q=1}

def sRep (q : sUnitClasses) : sunits := q.2.choose

theorem sRep_spec (q : sUnitClasses) : ((sRep q).val : Classes L)=q.val ∧ fieldNormSq q.val=1 :=
  q.2.choose_spec

theorem sUnit_off (u : sunits) (v : V) (out : v∉S) : exponent (principal u.val) v=0 := by
  have h := S.unit_valuation_eq_one L u out
  rw [principal_valuation] at h
  have h' := congrArg WithZero.log h
  rw [WithZero.log_exp,WithZero.log_one] at h'
  omega

/-- The valuation vector of an S-unit as an additive homomorphism. -/
def sExponents : Additive sunits →+ (support → ℤ) where
  toFun x v := exponent (principal x.toMul.val) v.val
  map_zero' := by
    funext v
    change exponent (principal 1) v.val=0
    rw [map_one]; exact FractionalIdeal.count_one L v.val
  map_add' x y := by
    funext v
    change exponent (principal (x.toMul.val*y.toMul.val)) v.val=_
    rw [map_mul]
    exact FractionalIdeal.count_mul L v.val (principal x.toMul.val).ne_zero (principal y.toMul.val).ne_zero

abbrev lattice := sExponents.range.toIntSubmodule
abbrev latticeMod := lattice ⧸ (nsmulAddMonoidHom (α:=lattice) 2).range

def sVector (u : sunits) : lattice := ⟨sExponents (Additive.ofMul u),⟨Additive.ofMul u,rfl⟩⟩

theorem lattice_card : Nat.card latticeMod=2^Module.finrank ℤ lattice := by
  classical
  let : Fintype support := Fintype.ofFinite _
  exact AddSubgroup.index_range_nsmul lattice 2

theorem lattice_rank_bound : Module.finrank ℤ lattice≤Nat.card support := by
  classical
  let : Fintype support := Fintype.ofFinite _
  simpa only [Module.finrank_pi,Nat.card_eq_fintype_card] using lattice.finrank_le

def sLabel (q : sUnitClasses) : latticeMod := (sVector (sRep q) : latticeMod)

theorem sLabel_ratio {q t : sUnitClasses} (e : sLabel q=sLabel t) :
    ∃ b : sunits, principal ((sRep q).val/(sRep t).val)=principal b.val^2 := by
  obtain ⟨v,hv⟩ := QuotientAddGroup.eq_iff_sub_mem.mp e
  obtain ⟨b,hb⟩ := v.2
  refine ⟨b.toMul,exponent_ext (fun p => ?_)⟩
  rw [map_div,exponent_div,exponent_sq]
  by_cases hp : p∈S
  · have eq := congrFun (congrArg (fun z : lattice => (z : support → ℤ)) hv) ⟨p,hp⟩
    change 2 • v.val ⟨p,hp⟩ = exponent (principal (sRep q).val) p-exponent (principal (sRep t).val) p at eq
    rw [←hb,two_nsmul] at eq
    change exponent (principal b.toMul.val) p+exponent (principal b.toMul.val) p=_ at eq
    omega
  · rw [sUnit_off _ _ hp,sUnit_off _ _ hp,sUnit_off _ _ hp]; decide

theorem sLabel_fiber {q t : sUnitClasses} (h : sLabel q=sLabel t) : q.val/t.val∈ordinary := by
  obtain ⟨b,hb⟩ := sLabel_ratio h
  let z := ((sRep q).val/(sRep t).val)/b.val^2
  have hz : principal z=1 := by unfold z; rw [map_div,map_pow,hb,div_self']
  obtain ⟨u,hu⟩ := principal_kernel z hz
  let mk := QuotientGroup.mk' (squares L)
  have wipe : mk (b.val^2)=1 := (QuotientGroup.eq_one_iff _).mpr ⟨b.val,rfl⟩
  have eq : unitClass L (u : ModSq (U L))=q.val/t.val := by
    change mk (fieldUnit L u)=_
    rw [hu,show z=((sRep q).val/(sRep t).val)/b.val^2 from rfl,map_div,wipe,div_one,map_div]
    exact congrArg₂ (· / ·) (sRep_spec q).1 (sRep_spec t).1
  refine ⟨u,eq,(norm_class (fieldUnit L u)).mp ?_⟩
  change fieldNormSq (unitClass L (u : ModSq (U L)))=1
  rw [eq,map_div,(sRep_spec q).2,(sRep_spec t).2,div_self']

def sUnitEmbedding : sUnitClasses ↪ latticeMod × ordinary where
  toFun q := (sLabel q,⟨q.val/(anchor sLabel q).val,sLabel_fiber (anchor_spec sLabel q).symm⟩)
  inj' a b e := by
    have h : sLabel a=sLabel b := congrArg Prod.fst e
    have k := congrArg (fun w : latticeMod × ordinary => w.2.val) e
    change a.val/(anchor sLabel a).val=b.val/(anchor sLabel b).val at k
    rw [anchor_eq sLabel h] at k
    exact Subtype.ext (div_left_inj.mp k)

instance latticeModFinite : Finite latticeMod := Nat.finite_of_card_ne_zero (lattice_card ▸ pow_ne_zero _ (by decide))
instance sUnitsFinite : Finite sUnitClasses := Finite.of_injective _ sUnitEmbedding.injective

theorem sUnit_bound : Nat.card sUnitClasses ≤ 8*2^Nat.card support := by
  have h := Nat.card_le_card_of_injective sUnitEmbedding sUnitEmbedding.injective
  rw [Nat.card_prod,lattice_card,ordinary_card,Nat.mul_comm] at h
  exact h.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) lattice_rank_bound))

theorem sUnit_numeric_bound : Nat.card sUnitClasses ≤ 2^84 :=
  sUnit_bound.trans ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) support_bound)).trans (by decide))

theorem candidate_of_sUnit_rep (q : rawCandidates) (u : sunits) (hu : (u.val : Classes L)=q.val) :
    q.val∈sUnitClasses := ⟨u,hu,norm_candidate q⟩

#print axioms sRep_spec
#print axioms sUnit_off
#print axioms sExponents
#print axioms lattice_card
#print axioms lattice_rank_bound
#print axioms sLabel_ratio
#print axioms sLabel_fiber
#print axioms sUnitEmbedding
#print axioms latticeModFinite
#print axioms sUnitsFinite
#print axioms sUnit_bound
#print axioms sUnit_numeric_bound
#print axioms candidate_of_sUnit_rep

end
end OMA.SemiMagicCubes.Scale133Global.UnitBound
