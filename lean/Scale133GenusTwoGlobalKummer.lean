import Scale133GenusTwoGlobalHalves
import Scale133GenusTwoGlobalRank

/-! The norm-square embedding of E(F)/2E(F) in the cubic square classes. -/

namespace OMA.SemiMagicCubes.Scale133Global

open Scale133Local

noncomputable section

abbrev squares (K : Type*) [Field K] := (powMonoidHom (α:=Kˣ) 2).range
abbrev Classes (K : Type*) [Field K] := Kˣ ⧸ squares K

def unitDelta (P : G) : Lˣ := Units.mk0 _ (delta_ne P)
def squareClass (P : G) : Classes L := (unitDelta P : Classes L)

theorem class_one_iff (u : Lˣ) : (u : Classes L)=1 ↔ ∃ z : L, (u:L)=z^2 := by
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨b,hb⟩; exact ⟨b,congrArg Units.val hb.symm⟩
  · rintro ⟨t,ht⟩
    have nz : t≠0 := by intro h; exact u.ne_zero (by simp [ht,h])
    exact ⟨Units.mk0 t nz,Units.ext ht.symm⟩

theorem squareClass_mul (P Q : G) : squareClass (P+Q)=squareClass P*squareClass Q := by
  let f := QuotientGroup.mk' (squares L)
  have wipe : squareClass P*squareClass Q*squareClass (P+Q)=1 := by
    change f (unitDelta P)*f (unitDelta Q)*f (unitDelta (P+Q))=1
    rw [←map_mul,←map_mul]
    exact (class_one_iff _).mpr (delta_chord P Q)
  have sq : squareClass (P+Q)*squareClass (P+Q)=1 := by
    change f (unitDelta (P+Q))*f (unitDelta (P+Q))=1
    rw [←map_mul]
    exact (class_one_iff _).mpr ⟨_,(pow_two _).symm⟩
  calc squareClass (P+Q) = (squareClass P*squareClass Q*squareClass (P+Q))*squareClass (P+Q) := by rw [wipe,one_mul (squareClass (P+Q))]
       _ = _ := by rw [mul_assoc,sq,mul_one (squareClass P*squareClass Q)]

def descent : G →+ Additive (Classes L) where
  toFun P := Additive.ofMul (squareClass P)
  map_zero' := by
    apply congrArg Additive.ofMul
    exact (class_one_iff _).mpr ⟨1,by simp [unitDelta,delta]⟩
  map_add' P Q := congrArg Additive.ofMul (squareClass_mul P Q)

theorem descent_kernel : descent.ker=twice G := by
  ext P
  change squareClass P=1 ↔ ∃ Q : G, (2:ℕ) • Q=P
  exact (class_one_iff (unitDelta P)).trans (square_iff_double P)

private def factor {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (h : f.ker=twice A) : A ⧸ twice A →+ B :=
  QuotientAddGroup.lift (twice A) f h.symm.le

private theorem factor_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (h : f.ker=twice A) : Function.Injective (factor f h) :=
  (QuotientAddGroup.injective_lift_iff (twice A) f h.symm.le).mpr h.symm

def kummer : G ⧸ twice G →+ Additive (Classes L) := factor (A:=G) (B:=Additive (Classes L)) descent descent_kernel

theorem kummer_injective : Function.Injective kummer := by
  unfold kummer
  exact factor_injective (A:=G) (B:=Additive (Classes L)) descent descent_kernel

theorem kummer_representative (P : G) : (kummer (P : G ⧸ twice G)).toMul=squareClass P := rfl

#print axioms class_one_iff
#print axioms squareClass_mul
#print axioms factor_injective
#print axioms descent_kernel
#print axioms kummer_injective
#print axioms kummer_representative

end
end OMA.SemiMagicCubes.Scale133Global
