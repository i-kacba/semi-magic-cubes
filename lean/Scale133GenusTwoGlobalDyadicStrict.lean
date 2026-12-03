import Scale133GenusTwoGlobalDyadicOrdinary

/-! A global norm-square class with even dyadic valuation and nonsquare unit residue. -/

namespace OMA.SemiMagicCubes.Scale133Global.Dyadic

open Scale133Local

noncomputable section

def scalar (K : Type*) [Field K] [CharZero K] : K := 192171343/1315609
def exampleUnit : Lˣ := Units.mk0 (ι (scalar F)*(ι (12:F)-θ))
  (mul_ne_zero ((map_ne_zero ι).mpr (by norm_num [scalar])) (x_sub_ne 12))

theorem example_norm : Algebra.norm F (exampleUnit:L)=(16*(scalar F)^2)^2 := by
  change Algebra.norm F (ι (scalar F)*(ι (12:F)-θ))=_
  rw [map_mul,Algebra.norm_algebraMap,norm_theta,cubic_relative_degree]
  norm_num [rhs,scalar,k,N,D]

theorem scalar_unit (p : ℕ) [Fact (Nat.Prime p)] (hn : Nat.Coprime p 192171343)
    (hd : Nat.Coprime p 1315609) : ‖scalar ℚ_[p]‖=1 := by
  rw [scalar,norm_div,show ‖(192171343:ℚ_[p])‖=1 from Padic.norm_natCast_eq_one_iff.mpr hn,
    show ‖(1315609:ℚ_[p])‖=1 from Padic.norm_natCast_eq_one_iff.mpr hd,div_one]

def si : O := ⟨scalar Q,(scalar_unit 2 (by decide) (by decide)).le⟩

theorem si8 : r8 si=7 := by
  have e : si*1315609=192171343 := Subtype.ext (by change scalar Q*1315609=192171343; norm_num [scalar])
  have v := congrArg r8 e
  rw [map_mul,map_ofNat,map_ofNat] at v
  exact (by decide +kernel : ∀ a : ZMod 8, a*1315609=192171343 → a=7) _ v

def exampleInt : O := si*(12-tint)

theorem example_local : place (exampleUnit:L)=(exampleInt:Q) := by
  change place (ι (scalar F)*(ι (12:F)-θ))=_
  simp only [map_mul,map_sub,map_ofNat,scalar,map_div₀,place_spec.1]
  rfl

theorem example_residue : r8 exampleInt=3 := by
  simp only [exampleInt,map_mul,map_sub,map_ofNat,si8,tint8]; decide

theorem example_fails : restriction (exampleUnit:Classes L)≠1 := by
  intro e
  have h := (restriction_iff _).mp e
  rw [example_local] at h
  exact not_square_three _ example_residue h

theorem example_even : Even (place (exampleUnit:L)).valuation := by
  have red : PadicInt.toZMod exampleInt≠0 := by rw [←down2_spec,example_residue]; decide
  have n : ‖place (exampleUnit:L)‖=1 := by rw [example_local]; exact unit_of_residue _ red
  have h := Padic.norm_eq_zpow_neg_valuation ((map_ne_zero place).mpr exampleUnit.ne_zero)
  rw [n,show (1:ℝ)=2^(0:ℤ) by norm_num] at h
  have v := (zpow_right_inj₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp h
  exact ⟨0,by omega⟩

theorem example_passes151 : At151.passes (exampleUnit:Classes L) := by
  intro j
  apply (UnitImage.test_iff_even j exampleUnit ⟨_,example_norm⟩).mpr
  have n21 : ‖(21:At151.Q)‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
  have near : ‖(12-j θ)-21‖<‖(21:At151.Q)‖ := by
    rw [show (12-j θ)-21= -(j θ+9) by ring,norm_neg,n21]
    exact At151.all_near j
  have nr : ‖12-j θ‖=1 := (Padic.norm_eq_of_norm_sub_lt_right near).trans n21
  have n : ‖j (exampleUnit:L)‖=1 := by
    change ‖j (ι (scalar F)*(ι (12:F)-θ))‖=1
    have cs : j (ι (scalar F))=scalar At151.Q := by simp only [scalar,map_div₀,map_ofNat]
    rw [map_mul,map_sub,map_ofNat,map_ofNat,cs,norm_mul,scalar_unit 151 (by decide) (by decide),nr,one_mul]
  exact ⟨0,At151.unit_valuation n⟩

theorem example_quadrics : ¬∃ z : Fin 3 → F, quad exampleUnit z 1= -1 ∧ quad exampleUnit z 2=0 := by
  intro h; exact example_fails (soluble_pass ⟨exampleUnit,rfl,⟨_,example_norm⟩,Or.inr h⟩)

/-- Both residues occur among actual global square-norm elements which are units at this place. -/
theorem norm_square_unit_residue_image :
    {r : ZMod 8 | ∃ (u : Lˣ) (x : O), (∃ s : F, Algebra.norm F (u:L)=s^2) ∧
      (x:Q)=place (u:L) ∧ ‖(x:Q)‖=1 ∧ r8 x=r}={1,3} := by
  ext r
  constructor
  · rintro ⟨u,x,hu,hx,un,rfl⟩
    exact unit_residues _ _ hu _ hx un
  · rintro (rfl|h)
    · exact ⟨1,1,⟨1,by simp⟩,by simp,by simp,by simp⟩
    · change r=3 at h
      subst r
      exact ⟨exampleUnit,exampleInt,⟨_,example_norm⟩,example_local.symm,
        unit_of_residue _ (by rw [←down2_spec,example_residue]; decide),example_residue⟩

#print axioms norm_square_unit_residue_image
#print axioms scalar
#print axioms exampleUnit
#print axioms example_norm
#print axioms scalar_unit
#print axioms si
#print axioms si8
#print axioms exampleInt
#print axioms example_local
#print axioms example_residue
#print axioms example_fails
#print axioms example_even
#print axioms example_passes151
#print axioms example_quadrics

end
end OMA.SemiMagicCubes.Scale133Global.Dyadic
