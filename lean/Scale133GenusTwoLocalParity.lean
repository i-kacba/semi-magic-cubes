import Scale133GenusTwoLocalGlobal
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The two specializations above 1321 already distinguish the four marked parity classes. -/

namespace OMA.SemiMagicCubes.Scale133Local

abbrev twice (G : Type*) [AddCommGroup G] := (nsmulAddMonoidHom (α:=G) 2).range
abbrev Bits := Fin 2 × Fin 2
abbrev Parity := ZMod 2 × ZMod 2

private def parityHom : (curve sieve1321.k).Point →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2∣64) (ZMod 2)).toAddMonoidHom.comp
    ((AddMonoidHom.fst (ZMod 64) (ZMod 4)).comp (Table.character valid1321.group))

/-- The two columns of the reduction matrix modulo 2 come from the group certificate. -/
theorem parity1321 {G : Type*} [AddCommGroup G] {R A B : G} {a b c w : ℕ}
    (maps : Specializes R A B sieve1321 a b c w) :
    ∃ χ : G →+ Parity, χ A=(1,1) ∧ χ B=(0,1) := by
  obtain ⟨f,_,fA,fB⟩ := maps sieve1321.tau₁ (by simp)
  obtain ⟨g,_,gA,gB⟩ := maps sieve1321.tau₂ (by simp)
  refine ⟨(parityHom.comp f).prod (parityHom.comp g),?_,?_⟩
  · change ((ZMod.castHom (by decide : 2∣64) (ZMod 2)) (sieve1321.tag (raw (f A))).1,
        (ZMod.castHom (by decide : 2∣64) (ZMod 2)) (sieve1321.tag (raw (g A))).1)=_
    rw [fA,gA]; decide +kernel
  · change ((ZMod.castHom (by decide : 2∣64) (ZMod 2)) (sieve1321.tag (raw (f B))).1,
        (ZMod.castHom (by decide : 2∣64) (ZMod 2)) (sieve1321.tag (raw (g B))).1)=_
    rw [fB,gB]; decide +kernel

private def markedSum {G : Type*} [AddCommGroup G] (A B : G) (v : Bits) : G :=
  v.1.val • A+v.2.val • B

private theorem parity_injective : Function.Injective (markedSum ((1,1):Parity) (0,1)) := by
  unfold Function.Injective; decide +kernel

/-- A certified lower bound of four marked classes in G/2G, given only specialization. -/
theorem marked_injective {G : Type*} [AddCommGroup G] {A B : G} (χ : G →+ Parity)
    (hA : χ A=(1,1)) (hB : χ B=(0,1)) :
    Function.Injective (fun v : Bits => (markedSum A B v : G ⧸ twice G)) := by
  intro x y he
  obtain ⟨Q,hQ⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
  change 2 • Q=markedSum A B x-markedSum A B y at hQ
  have e := congrArg χ hQ
  have kill (v : Parity) : (2:ℕ) • v=0 := by ext <;> simp [nsmul_eq_mul,show (2:ZMod 2)=0 by decide]
  rw [map_nsmul,kill,map_sub] at e
  apply parity_injective
  simpa only [markedSum,map_add,map_nsmul,hA,hB] using sub_eq_zero.mp e.symm

/-- A global upper bound of four, with the two specializations above 1321, suffices
for spanning modulo two. No separate independence proof is required. -/
theorem span_of_upper_bound {G : Type*} [AddCommGroup G] {R A B : G} {a b c w : ℕ}
    (upper : Nonempty ((G ⧸ twice G) ↪ Fin 4))
    (maps : Specializes R A B sieve1321 a b c w) (X : G) :
    ∃ i j : Fin 2, ∃ Q : G, X=i.val • A+j.val • B+2 • Q := by
  obtain ⟨ι⟩ := upper
  let : Finite (G ⧸ twice G) := Finite.of_injective ι ι.injective
  obtain ⟨χ,hA,hB⟩ := parity1321 maps
  let f (z : Bits) : G ⧸ twice G := markedSum A B z
  have inj : Function.Injective f := marked_injective χ hA hB
  have up := Nat.card_le_card_of_injective ι ι.injective
  have lo := Nat.card_le_card_of_injective f inj
  have cb : Nat.card Bits=4 := by simp [Bits]
  have cf : Nat.card (Fin 4)=4 := by simp
  have both := (Nat.bijective_iff_injective_and_card f).mpr ⟨inj,by omega⟩
  obtain ⟨⟨i,j⟩,eq⟩ := both.surjective (X : G ⧸ twice G)
  obtain ⟨Q,hQ⟩ := QuotientAddGroup.eq_iff_sub_mem.mp eq.symm
  change 2 • Q=X-(i.val • A+j.val • B) at hQ
  exact ⟨i,j,Q,by rw [hQ]; abel⟩

def coefficients1321 (v : PairTag) : ZMod 64 × ZMod 64 :=
  (43*(59*v.1.1-56*v.2.1),43*(17*v.2.1-19*v.1.1))

/-- The two reduction characters at 1321 determine both coefficients modulo 64. -/
theorem coefficients_of_rep1321 {M : Mark (ZMod 1321)} {i j : ℕ} (rep : sieve1321.LocalRep M i j) :
    coefficients1321 (sieve1321.pair M)=((i:ZMod 64),(j:ZMod 64)) := by
  rw [Sieve.tags_of_rep valid1321 rep]
  change (43*(59*((i:ZMod 64)*17+(j:ZMod 64)*56)-56*((i:ZMod 64)*19+(j:ZMod 64)*59)),
    43*(17*((i:ZMod 64)*19+(j:ZMod 64)*59)-19*((i:ZMod 64)*17+(j:ZMod 64)*56)))=((i:ZMod 64),(j:ZMod 64))
  have e : (43*(59*17-56*19):ZMod 64)=1 := by decide +kernel
  apply Prod.ext
  · calc _ = (43*(59*17-56*19):ZMod 64)*i := by ring
         _ = _ := by rw [e,one_mul]
  · calc _ = (43*(59*17-56*19):ZMod 64)*j := by ring
         _ = _ := by rw [e,one_mul]

#print axioms coefficients_of_rep1321
#print axioms parity1321
#print axioms marked_injective
#print axioms span_of_upper_bound

end OMA.SemiMagicCubes.Scale133Local
