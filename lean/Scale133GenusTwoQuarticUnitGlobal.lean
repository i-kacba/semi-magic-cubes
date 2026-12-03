import Scale133GenusTwoQuarticUnitField
import Scale133GenusTwoQuarticUnitMap

/-! Equivalence over the marked field with a single rational binary quartic. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitQuartic
open UnitImage CubicUnitData UnitCover Scale133Local
noncomputable section

local instance finiteF : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by rw [degree_field]; decide)

def combination (a b c : F) : L := ι a*val (col 0)+ι b*val (col 1)+ι c*val (col 2)

theorem combination_spans (w : L) : ∃ a b c : F, combination a b c=w := by
  let M := columns.map (Int.castRingHom F)
  have dn : M.det≠0 := by
    change ((Int.castRingHom F).mapMatrix columns).det≠0
    rw [←RingHom.map_det]
    change (columns.det:F)≠0
    exact_mod_cast constants_ne.1
  obtain ⟨x,y,z,h⟩ := raw_spans w
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr dn)) ![x,y,z]
  refine ⟨v 0,v 1,v 2,?_⟩
  have E : combination (v 0) (v 1) (v 2)=raw ((M.mulVec v) 0) ((M.mulVec v) 1) ((M.mulVec v) 2) := by
    simp [combination,val_spec,raw,M,columns,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    ring
  rw [E,hv]; exact h

theorem coordinates_squared (a b c : F) : val small*combination a b c^2=
    raw (form (six Triple.x) a b c) (form (six Triple.y) a b c) (form (six Triple.z) a b c) := by
  have expanded : val small*combination a b c^2=
      ι (a^2)*val (part 0 0)+ι (2*a*b)*val (part 0 1)+ι (2*a*c)*val (part 0 2)+
      ι (b^2)*val (part 1 1)+ι (2*b*c)*val (part 1 2)+ι (c^2)*val (part 2 2) := by
    simp only [combination,part,val_mul,map_mul,map_pow,map_ofNat]
    ring
  rw [expanded]
  simp [raw,val_spec,form,six]
  ring

theorem shift (x : F) : ι x-θ=raw (x+3) (1/1147) (4/1147) := by
  simp only [raw,gammaL,map_add,map_div₀,map_one,map_ofNat]
  ring

theorem frame_iff_normal :
    (∃ (x : F) (z : L), val small*z^2=ι x-θ) ↔ Normal F := by
  constructor
  · rintro ⟨x,z,h⟩
    obtain ⟨a,b,c,hz⟩ := combination_spans z
    rw [←hz,coordinates_squared,shift] at h
    obtain ⟨_,hy,ht⟩ := raw_unique h
    exact ⟨a,b,c,by rw [hy]; norm_num,by rw [hy,ht]; norm_num⟩
  · rintro ⟨a,b,c,h,eq⟩
    refine ⟨form (six Triple.x) a b c-3,combination a b c,?_⟩
    rw [coordinates_squared,shift,sub_add_cancel]
    have hy : form (six Triple.y) a b c=1/1147 := by linear_combination h/1147
    have hz : form (six Triple.z) a b c=4/1147 := by rw [eq,hy]; ring
    rw [hy,hz]

theorem soluble_iff_rational_quartic :
    unitClass∈solubleClasses ↔ ∃ t y : ℚ, y^2=quart t := by
  rw [soluble_iff_frame,frame_iff_normal]
  exact rational_iff degree_field

theorem rational_abscissa (sol : unitClass∈solubleClasses) :
    ∃ x y : ℚ, y^2=rhs (k ℚ) x ∧ ∃ w : L, val u*w^2=ι (x:F)-θ := by
  have q := soluble_iff_rational_quartic.mp sol
  obtain ⟨t,z,hz⟩ := q
  have zn : z≠0 := fun h => rational_nonzero t (hz.symm.trans (by simp [h]))
  have ns : ∀ a : ℚ, a^2≠1517481 := fun a e => leading_nonsquare ⟨a,e.symm.trans (pow_two _)⟩
  obtain ⟨a,b,c,one,cone⟩ := (normal_iff ns).mpr ⟨t,z,zn,hz⟩
  let x := form (six Triple.x) a b c-3
  have move (d : Fin 6 → ℤ) :
      algebraMap ℚ F (form d a b c)=form d (a:F) (b:F) (c:F) := by
    simp only [form,map_add,map_mul,map_pow,map_intCast]; rfl
  have hy : form (six Triple.y) (a:F) (b:F) (c:F)=1/1147 := by
    have e := congrArg (algebraMap ℚ F) one
    rw [map_mul,map_one,map_ofNat,move] at e
    linear_combination e/1147
  have hc : form (six Triple.z) (a:F) (b:F) (c:F)=4/1147 := by
    have e := congrArg (algebraMap ℚ F) cone
    rw [map_mul,map_ofNat,move,move,hy] at e
    linear_combination e
  have X : (x:F)=form (six Triple.x) (a:F) (b:F) (c:F)-3 := by
    change algebraMap ℚ F (form _ _ _ _-3)=_
    rw [map_sub,map_ofNat,move]
  let w := combination (a:F) (b:F) (c:F)/adjust
  have hw : val u*w^2=ι (x:F)-θ := by
    rw [adjusted_unit,shift,X,sub_add_cancel,←hy,←hc,←coordinates_squared]
    dsimp only [w]
    field_simp [adjust_ne]
  have f := congrArg (Algebra.norm F) hw
  rw [map_mul,map_pow,norm_u,one_mul,norm_theta] at f
  have rat : algebraMap ℚ F (rhs (k ℚ) x)=rhs (k F) (x:F) := by
    simp only [rhs,k,map_add,map_sub,map_mul,map_pow,map_div₀,map_natCast,map_ofNat]; rfl
  obtain ⟨y,ey⟩ := QuarticDescent.square_descends degree_field (Algebra.norm F w) (f.trans rat.symm)
  exact ⟨x,y,ey,w,hw⟩

theorem excluded_if_only_zero_abscissa
    (bound : ∀ x y : ℚ, y^2=rhs (k ℚ) x → x=0) : unitClass∉solubleClasses :=
  fun h => excludes_quartic bound (soluble_iff_rational_quartic.mp h)

#print axioms finiteF
#print axioms combination
#print axioms combination_spans
#print axioms coordinates_squared
#print axioms shift
#print axioms frame_iff_normal
#print axioms soluble_iff_rational_quartic
#print axioms rational_abscissa
#print axioms excluded_if_only_zero_abscissa

end
end OMA.SemiMagicCubes.Scale133Global.UnitQuartic
