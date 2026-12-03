import Scale133GenusTwoGlobalIdealHalves
import Scale133GenusTwoGlobal151Descent

/-! Encoding all square-norm virtual S-unit classes by parity, ideal 2-torsion
and the ordinary relative unit kernel. -/

namespace OMA.SemiMagicCubes.Scale133Global.UnitBound

open NumberField FractionalIdeal Scale133Local
open scoped nonZeroDivisors

noncomputable section

abbrev ClTwo := {a : Cl // a^2=1}
abbrev idealTwo := {a : ClassGroup R // a^2=1}

def twoEquiv : ClTwo ≃ idealTwo :=
  (ClassGroup.equiv L).symm.toEquiv.subtypeEquiv (by
    intro a
    change a^2=1 ↔ ((ClassGroup.equiv L).symm a)^2=1
    rw [←map_pow,←(ClassGroup.equiv L).symm.map_one,EmbeddingLike.apply_eq_iff_eq])

instance clTwoFinite : Finite ClTwo := Finite.of_injective _ twoEquiv.injective

theorem principal_kernel (z : Lˣ) (hz : principal z=1) : ∃ u : U L, fieldUnit L u=z := by
  have eq : spanSingleton R⁰ (1:L)=spanSingleton R⁰ (z:L) := by
    rw [spanSingleton_one,←coe_toPrincipalIdeal z]
    exact (congrArg (fun I : J => (I:FI)) hz).symm
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.mp eq
  refine ⟨u,Units.ext ?_⟩
  change (algebraMap R L) u.val = (z:L)
  simpa only [Units.smul_def,Algebra.smul_def,mul_one] using hu

def fieldNormSq : Classes L →* Classes F := onSq (Units.map (Algebra.norm F))

theorem norm_class (u : Lˣ) : fieldNormSq (u : Classes L)=1 ↔ ∃ z : F, Algebra.norm F (u:L)=z^2 := by
  change ((Units.map (Algebra.norm F) u : Fˣ) : Classes F)=1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨b,hb⟩; exact ⟨b,congrArg Units.val hb.symm⟩
  · rintro ⟨z,h⟩
    have nz : z≠0 := by intro e; apply (Units.map (Algebra.norm F) u).ne_zero; rw [show (Units.map (Algebra.norm F) u).val=Algebra.norm F (u:L) from rfl,h,e]; norm_num
    exact ⟨Units.mk0 z nz,Units.ext h.symm⟩

theorem norm_candidate (q : rawCandidates) : fieldNormSq q.val=1 := by
  rw [←(rep_spec q).1]; exact (norm_class _).mpr (rep_spec q).2.1

def anchor {A B : Type*} (f : A → B) (a : A) : A := (show ∃ r : A, f r=f a from ⟨a,rfl⟩).choose

theorem anchor_spec {A B : Type*} (f : A → B) (a : A) : f (anchor f a)=f a :=
  (show ∃ r : A, f r=f a from ⟨a,rfl⟩).choose_spec

theorem anchor_eq {A B : Type*} (f : A → B) {a b : A} (h : f a=f b) : anchor f a=anchor f b := by
  unfold anchor
  congr 1
  funext r
  rw [h]

abbrev halfRep (q : rawCandidates) := half (principal (rep q))
abbrev offset (q : rawCandidates) := halfRep q/halfRep (anchor parity q)

theorem principal_trivial (u : Lˣ) : cl (principal u)=1 := (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩

def idealTag (q : rawCandidates) : ClTwo := ⟨cl (offset q),by
  rw [←map_pow,←half_ratio (anchor_spec parity q).symm,principal_trivial]⟩

def label (q : rawCandidates) := (parity q,idealTag q)

theorem equal_labels {q t : rawCandidates} (h : label q=label t) :
    ∃ b : Lˣ, principal (rep q/rep t)=principal b^2 := by
  have p := congrArg Prod.fst h
  change parity q=parity t at p
  have s := congrArg (fun w : (support → Fin 2) × ClTwo => w.2.val) h
  change cl (halfRep q/halfRep (anchor parity q))=cl (halfRep t/halfRep (anchor parity t)) at s
  rw [anchor_eq parity p,map_div,map_div] at s
  have eq : cl (halfRep q)=cl (halfRep t) := div_left_inj.mp s
  have quot : cl (halfRep q / halfRep t)=1 := by rw [map_div,eq,div_self' (cl (halfRep t))]
  obtain ⟨b,hb⟩ := ((QuotientGroup.eq_one_iff _).mp quot : halfRep q/halfRep t ∈ principal.range)
  exact ⟨b,(half_ratio p).trans (congrArg (fun z : J => z^2) hb.symm)⟩

theorem fiber_unit {q t : rawCandidates} (h : label q=label t) : q.val/t.val∈ordinary := by
  obtain ⟨b,hb⟩ := equal_labels h
  let z := (rep q/rep t)/b^2
  have hz : principal z=1 := by unfold z; rw [map_div,map_pow,hb,div_self' (principal b^2)]
  obtain ⟨u,hu⟩ := principal_kernel z hz
  let mk := QuotientGroup.mk' (squares L)
  have wipe : mk (b^2)=1 := (QuotientGroup.eq_one_iff _).mpr ⟨b,rfl⟩
  have eq : unitClass L (u : ModSq (U L))=q.val/t.val := by
    change mk (fieldUnit L u)=_
    rw [hu,show z=(rep q/rep t)/b^2 from rfl,map_div,wipe,_root_.div_one _,map_div]
    exact congrArg₂ (· / ·) (rep_spec q).1 (rep_spec t).1
  refine ⟨u,eq,(norm_class (fieldUnit L u)).mp ?_⟩
  change fieldNormSq (unitClass L (u : ModSq (U L)))=1
  rw [eq,map_div,norm_candidate,norm_candidate,div_self' (1:Classes F)]

def allEmbedding : rawCandidates ↪ ((support → Fin 2) × ClTwo) × ordinary where
  toFun q := (label q,⟨q.val/(anchor label q).val,fiber_unit (anchor_spec label q).symm⟩)
  inj' a b e := by
    have h : label a=label b := congrArg Prod.fst e
    have k := congrArg (fun w : ((support → Fin 2) × ClTwo) × ordinary => w.2.val) e
    change a.val/(anchor label a).val=b.val/(anchor label b).val at k
    rw [anchor_eq label h] at k
    exact Subtype.ext (div_left_inj.mp k)

instance ordinaryFinite : Finite ordinary := Nat.finite_of_card_ne_zero (by rw [ordinary_card]; decide)

instance candidatesFinite : Finite rawCandidates := Finite.of_injective _ allEmbedding.injective

theorem candidate_bound : Nat.card rawCandidates ≤ 8*2^Nat.card support*Nat.card idealTwo := by
  have h := Nat.card_le_card_of_injective allEmbedding allEmbedding.injective
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_congr twoEquiv,ordinary_card] at h
  convert h using 1
  ring

theorem degree_nine_bound : Nat.card rawCandidates ≤ 2^84*Nat.card idealTwo := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) support_bound
  exact candidate_bound.trans <| Nat.mul_le_mul_right _ (show 8*2^Nat.card support≤2^84 from
    (Nat.mul_le_mul_left 8 h).trans (by decide))

theorem after151_bound : Nat.card (At151.restricted At151.noTests) ≤ 2^83*Nat.card idealTwo := by
  have h := At151.half_bound
  have b := degree_nine_bound
  change Nat.card rawCandidates≤_ at b
  change 2*Nat.card (At151.restricted At151.noTests)≤Nat.card rawCandidates at h
  omega

def kummerRestricted : (G ⧸ twice G) ↪ At151.restricted At151.noTests where
  toFun q := ⟨(kummer q).toMul,kummer_mem At151.noTests q,
    At151.soluble_passes ((soluble_iff_kummer _).mpr ⟨q,rfl⟩)⟩
  inj' _ _ h := kummer_injective (congrArg Subtype.val h)

theorem quotient_bound : Nat.card (G ⧸ twice G) ≤ 2^83*Nat.card idealTwo := by
  let : Finite (At151.restricted At151.noTests) := Finite.of_injective
    (fun q : At151.restricted At151.noTests => (⟨q.val,q.2.1⟩ : rawCandidates))
    (fun _ _ h => Subtype.ext (congrArg (fun z : rawCandidates => z.val) h))
  exact (Nat.card_le_card_of_injective kummerRestricted kummerRestricted.injective).trans after151_bound

#print axioms kummerRestricted
#print axioms quotient_bound
#print axioms clTwoFinite
#print axioms ordinaryFinite
#print axioms twoEquiv
#print axioms principal_kernel
#print axioms norm_class
#print axioms norm_candidate
#print axioms anchor_spec
#print axioms anchor_eq
#print axioms principal_trivial
#print axioms idealTag
#print axioms equal_labels
#print axioms fiber_unit
#print axioms allEmbedding
#print axioms candidatesFinite
#print axioms candidate_bound
#print axioms degree_nine_bound
#print axioms after151_bound

end
end OMA.SemiMagicCubes.Scale133Global.UnitBound
