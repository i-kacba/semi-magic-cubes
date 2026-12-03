import Scale133GenusTwoGlobal151Descent

/-! Exactly three degree-one embeddings of L at 151 suffice for this test. -/

namespace OMA.SemiMagicCubes.Scale133Global.At151

noncomputable section

abbrev tau (j : L →+* Q) := j (ι (AdjoinRoot.root defining))

theorem tau_cube (j : L →+* Q) : tau j^3=152551 := by
  simpa only [tau,map_pow,map_ofNat,RingHom.comp_apply] using congrArg (j.comp ι) radicand

theorem tau_integral (j : L →+* Q) : ‖tau j‖≤1 := by
  have n : ‖tau j‖^3=1 := by
    rw [←norm_pow,tau_cube]; exact Padic.norm_natCast_eq_one_iff.mpr (by decide)
  by_contra! h
  have := one_lt_pow₀ h (by decide : (3:ℕ)≠0)
  linarith

def tauInt (j : L →+* Q) : O := ⟨tau j,tau_integral j⟩
def residue (j : L →+* Q) : ZMod 151 := PadicInt.toZMod (tauInt j)

theorem tauInt_cube (j : L →+* Q) : tauInt j^3=152551 := Subtype.ext (tau_cube j)

theorem residue_cube (j : L →+* Q) : residue j^3=152551 := by
  simpa only [residue,map_pow,map_ofNat] using congrArg PadicInt.toZMod (tauInt_cube j)

theorem residue_injective : Function.Injective residue := by
  intro j l same
  have nonzero : (3:ZMod 151)*(residue j)^2 ≠ 0 := by
    rcases (residue_roots.1 _).mp (residue_cube j) with h|h|h <;> rw [h] <;> decide
  have prod : (tauInt j-tauInt l)*(tauInt j^2+tauInt j*tauInt l+tauInt l^2)=0 := by
    linear_combination tauInt_cube j-tauInt_cube l
  have sec : tauInt j^2+tauInt j*tauInt l+tauInt l^2≠0 := by
    intro e
    have r := congrArg PadicInt.toZMod e
    simp only [map_add,map_pow,map_mul,map_zero] at r
    change residue j^2+residue j*residue l+residue l^2=0 at r
    rw [←same] at r
    apply nonzero
    linear_combination r
  have t := congrArg (fun z : O => (z:Q)) (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right sec))
  exact AdjoinRoot.ringHom_ext (AdjoinRoot.ringHom_ext (Subsingleton.elim _ _) t)
    (division_root_unique (mapped_root l) (mapped_root j))

abbrev digits : Fin 3 → ℕ := ![7,71,73]

theorem digits_spec (i : Fin 3) : digits i=7 ∨ digits i=71 ∨ digits i=73 := by fin_cases i <;> decide

def place (i : Fin 3) : L →+* Q := (embeddings (digits i) (digits_spec i)).choose

theorem residue_place (i : Fin 3) : residue (place i)=(digits i:ZMod 151) := by
  have near : ‖tau (place i)-digits i‖<1 := (embeddings (digits i) (digits_spec i)).choose_spec.1
  have m : tauInt (place i)-(digits i:O)∈IsLocalRing.maximalIdeal O :=
    (IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.mem_nonunits.mpr near)
  rw [←PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,map_natCast,sub_eq_zero] at m
  exact m

theorem place_bijective : Function.Bijective place := by
  constructor
  · intro i j h
    have h' := congrArg residue h
    rw [residue_place,residue_place] at h'
    exact (by decide +kernel : Function.Injective (fun i : Fin 3 => (digits i : ZMod 151))) h'
  · intro j
    rcases (residue_roots.1 _).mp (residue_cube j) with h|h|h
    · exact ⟨0,residue_injective ((residue_place 0).trans h.symm)⟩
    · exact ⟨1,residue_injective ((residue_place 1).trans h.symm)⟩
    · exact ⟨2,residue_injective ((residue_place 2).trans h.symm)⟩

theorem passes_iff_three (q : Classes L) :
    passes q ↔ ∀ i : Fin 3, restriction (place i) q=1 := by
  refine ⟨fun h i => h (place i),?_⟩
  intro h j; obtain ⟨i,rfl⟩ := place_bijective.surjective j; exact h i

#print axioms tau_cube
#print axioms tau_integral
#print axioms tauInt_cube
#print axioms residue_cube
#print axioms residue_injective
#print axioms digits_spec
#print axioms residue_place
#print axioms place_bijective
#print axioms passes_iff_three

end
end OMA.SemiMagicCubes.Scale133Global.At151
