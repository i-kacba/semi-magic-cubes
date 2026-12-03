import Scale133GenusTwoGlobalKummer

/-! Testing a fixed norm-square class by two ternary quadrics over F. -/

namespace OMA.SemiMagicCubes.Scale133Global

open Scale133Local

noncomputable section

def cubicBasis : Module.Basis (Fin 3) F L :=
  (AdjoinRoot.powerBasis division_monic.ne_zero).basis.reindex (finCongr division_degree)

theorem cubic_relative_degree : Module.finrank F L=3 := by
  rw [Module.finrank_eq_card_basis cubicBasis,Fintype.card_fin]

theorem cubic_absolute_degree : Module.finrank ℚ L=9 := by
  rw [←Module.finrank_mul_finrank ℚ F L,degree_field,cubic_relative_degree]

set_option backward.isDefEq.respectTransparency.types false in
theorem cubicBasis_apply (i : Fin 3) : cubicBasis i=θ^(i:ℕ) := by
  rw [cubicBasis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,finCongr_symm_apply,Fin.val_cast]
  rfl

/-- The j-th coefficient of u times (z₀ + z₁ θ + z₂ θ²)² in the power basis. -/
def quad (u : Lˣ) (z : Fin 3 → F) (j : Fin 3) : F :=
  cubicBasis.equivFun ((u:L)*(cubicBasis.equivFun.symm z)^2) j

theorem power_coordinates (z : Fin 3 → F) :
    cubicBasis.equivFun.symm z=ι (z 0)+ι (z 1)*θ+ι (z 2)*θ^2 := by
  rw [Module.Basis.equivFun_symm_apply,Fin.sum_univ_three]
  simp [cubicBasis_apply,Algebra.smul_def]

theorem shift_coordinate (x : F) (j : Fin 3) :
    cubicBasis.equivFun (ι x-θ) j=(if (0:Fin 3)=j then x else 0)-(if (1:Fin 3)=j then 1 else 0) := by
  have eq : ι x-θ=x • cubicBasis 0-cubicBasis 1 := by simp [cubicBasis_apply,Algebra.smul_def]
  rw [eq,map_sub,map_smul]
  simp only [Pi.sub_apply,Pi.smul_apply,Module.Basis.equivFun_self,smul_eq_mul]
  split <;> simp_all

theorem affine_quadrics (u : Lˣ) :
    (∃ x : F, ∃ r : L, (u:L)*r^2=ι x-θ) ↔
      ∃ z : Fin 3 → F, quad u z 1= -1 ∧ quad u z 2=0 := by
  constructor
  · rintro ⟨x,r,h⟩
    exact ⟨cubicBasis.equivFun r,by rw [quad,LinearEquiv.symm_apply_apply,h,shift_coordinate]; norm_num,
      by rw [quad,LinearEquiv.symm_apply_apply,h,shift_coordinate]; simp [show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide]⟩
  · rintro ⟨z,h₁,h₂⟩
    refine ⟨quad u z 0,cubicBasis.equivFun.symm z,cubicBasis.equivFun.injective ?_⟩
    funext j
    change quad u z j=_
    rw [shift_coordinate]
    fin_cases j <;> simp_all

theorem class_eq_iff_mul_square (a b : Lˣ) : (a : Classes L)=b ↔ ∃ z : Lˣ, a=b*z^2 := by
  rw [QuotientGroup.eq_iff_div_mem]
  change (∃ t : Lˣ, t^2=a/b) ↔ _
  constructor
  · rintro ⟨t,h⟩; exact ⟨t,by rw [h,mul_comm,div_mul_cancel]⟩
  · rintro ⟨t,h⟩; exact ⟨t,by rw [h,mul_comm,mul_div_cancel_right]⟩

/-- For a fixed representative of square norm this is an exact image test:
the point at infinity, or two affine quadratic equations in three F-variables. -/
theorem image_iff_quadrics (u : Lˣ) (normSquare : ∃ s : F, Algebra.norm F (u:L)=s^2) :
    (∃ P : G, squareClass P=(u : Classes L)) ↔
      (∃ r : L, (u:L)=r^2) ∨ ∃ z : Fin 3 → F, quad u z 1= -1 ∧ quad u z 2=0 := by
  have infinity : squareClass 0=1 := (class_one_iff _).mpr ⟨1,by simp [unitDelta,delta]⟩
  constructor
  · rintro ⟨P,h⟩
    cases P with
    | zero => exact Or.inl ((class_one_iff u).mp (h.symm.trans infinity))
    | some x y on =>
      obtain ⟨r,hr⟩ := (class_eq_iff_mul_square _ _).mp h
      exact Or.inr ((affine_quadrics u).mp ⟨x,(r:L),(congrArg Units.val hr).symm⟩)
  · rintro (sq|aff)
    · exact ⟨0,infinity.trans ((class_one_iff u).mpr sq).symm⟩
    · obtain ⟨x,r,hr⟩ := (affine_quadrics u).mpr aff
      obtain ⟨s,hs⟩ := normSquare
      let y := s*Algebra.norm F r
      have hy : y^2=rhs (k F) x := by
        rw [←norm_theta,←hr,map_mul,map_pow,hs]
        exact mul_pow _ _ _
      have on : E.Nonsingular x y := (E.equation_iff_nonsingular_of_Δ_ne_zero good_model).mp <|
        (E.equation_iff x y).mpr (by simpa [E,curve,rhs,sub_eq_add_neg,add_assoc] using hy)
      have rn : r≠0 := by intro h; exact x_sub_ne x (by simpa [h] using hr.symm)
      refine ⟨.some x y on,(class_eq_iff_mul_square _ _).mpr ⟨Units.mk0 r rn,?_⟩⟩
      exact Units.ext hr.symm

/-- The arithmetic set uses only cubic-field square classes, their norms and
the two power-basis equations. -/
def solubleClasses : Set (Classes L) := {q | ∃ u : Lˣ, (u : Classes L)=q ∧
  (∃ s : F, Algebra.norm F (u:L)=s^2) ∧
  ((∃ r : L, (u:L)=r^2) ∨ ∃ z : Fin 3 → F, quad u z 1= -1 ∧ quad u z 2=0)}

theorem soluble_iff_image (q : Classes L) :
    q∈solubleClasses ↔ ∃ P : G, squareClass P=q := by
  constructor
  · rintro ⟨u,h,s,sol⟩
    obtain ⟨P,eq⟩ := (image_iff_quadrics u s).mpr sol
    exact ⟨P,eq.trans h⟩
  · rintro ⟨P,rfl⟩
    have h := delta_norm_square P
    exact ⟨unitDelta P,rfl,h,(image_iff_quadrics _ h).mp ⟨P,rfl⟩⟩

theorem soluble_iff_kummer (q : Classes L) :
    q∈solubleClasses ↔ ∃ R : G ⧸ twice G, (kummer R).toMul=q := by
  rw [soluble_iff_image]
  constructor
  · rintro ⟨P,h⟩; exact ⟨P,(kummer_representative P).trans h⟩
  · rintro ⟨R,h⟩
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective R
    exact ⟨P,h⟩

def globalEquiv : (G ⧸ twice G) ≃ solubleClasses :=
  let f (R : G ⧸ twice G) : solubleClasses :=
    ⟨(kummer R).toMul,(soluble_iff_kummer _).mpr ⟨R,rfl⟩⟩
  Equiv.ofBijective f ⟨fun _ _ h => kummer_injective (congrArg Subtype.val h),by
    intro q
    obtain ⟨R,h⟩ := (soluble_iff_kummer q).mp q.2
    exact ⟨R,Subtype.ext h⟩⟩

theorem upper_iff_quadrics :
    Nonempty ((G ⧸ twice G) ↪ Fin 4) ↔ Nonempty (solubleClasses ↪ Fin 4) :=
  ⟨Nonempty.map (fun e => globalEquiv.symm.toEmbedding.trans e),
   Nonempty.map (fun e => globalEquiv.toEmbedding.trans e)⟩

#print axioms soluble_iff_image
#print axioms soluble_iff_kummer
#print axioms globalEquiv
#print axioms upper_iff_quadrics
#print axioms cubic_relative_degree
#print axioms cubic_absolute_degree
#print axioms cubicBasis_apply
#print axioms power_coordinates
#print axioms shift_coordinate
#print axioms affine_quadrics
#print axioms class_eq_iff_mul_square
#print axioms image_iff_quadrics

end
end OMA.SemiMagicCubes.Scale133Global
