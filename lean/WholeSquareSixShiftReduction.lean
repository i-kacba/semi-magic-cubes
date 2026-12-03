import WholeSquareSixShiftDenominators
import WholeSquareSixShiftCanonical

/-! The two exceptional good-reduction residues of the shifted ordinate. -/
namespace OMA.SemiMagicCubes.WholeSquareSixShiftReduction
open WholeSquareSixShiftArithmetic WholeSquareSixShiftDenominators WholeSquareSixShiftSaturation
open WholeSquareSixShiftCanonical (heightLaw)
open ExclusiveDiagonalReduction

theorem good {p : ℕ} [hp : Fact p.Prime] (away : ¬p∣6) : Good p (9:ℚ) (9:ZMod p) := by
  have two : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0
    exact fun h => away (((ZMod.natCast_eq_zero_iff ..).mp h).trans (by decide))
  have three : (3:ZMod p)≠0 := by
    change ((3:ℕ):ZMod p)≠0
    exact fun h => away (((ZMod.natCast_eq_zero_iff ..).mp h).trans (by decide))
  exact ⟨intg_ofNat _,by norm_num,two,three,by rw [show (9:ZMod p)=3^2 by ring]; exact pow_ne_zero 2 three⟩

theorem reduction_zero {p : ℕ} [hp : Fact p.Prime] (g : Good p (9:ℚ) (9:ZMod p))
    (P : E.Point) : redHom g P=0 ↔ P=0 ∨ p∣delta P := by
  by_cases z : P=0
  · simp [z]
  obtain ⟨x,y,e,h⟩ := affine_of_nonzero z
  rw [or_iff_right z,h]
  have sq := delta_sq (point x y e)
  change x.den=_ at sq
  have dd : p∣x.den ↔ p∣delta (point x y e) := by rw [sq]; exact ⟨hp.out.dvd_of_dvd_pow,fun d => d.trans (dvd_pow_self _ (by decide))⟩
  change redP g (.some x y (nonsingular e))=0 ↔ _
  by_cases hx : Intg p x
  · rw [redP_some_int g _ hx]; simp [show ¬p∣delta (point x y e) from fun d => intg_iff.mp hx (dd.mpr d)]
  · rw [redP_some_inf g _ hx]; simp [dd.mp (not_not.mp (intg_iff.not.mp hx))]

theorem read_residue {p : ℕ} [hp : Fact p.Prime] (g : Good p (9:ℚ) (9:ZMod p))
    {x y : ℚ} (e : y^2=x^3+9) (notFlex : y≠3) :
    padicValRat p ((y-3)/3)≠0 ↔ redHom g (point x y e)=0 ∨ redHom g (point x y e)=redHom g T := by
  have vi : padicValRat p (3:ℚ)=0 := val_zero (intg_ofNat 3) (by simpa using g.three)
  rw [padicValRat.div (sub_ne_zero.mpr notFlex) (by norm_num),vi,sub_zero]
  change _ ↔ redP g (.some x y (nonsingular e))=0 ∨ redP g (.some x y (nonsingular e))=redP g (.some 0 3 (nonsingular (by norm_num)))
  rw [redP_some_int g _ intg_zero]
  by_cases hx : Intg p x
  · have hy := intg_y g hx e
    have iz := intg_sub hy (intg_ofNat 3)
    have val : padicValRat p (y-3)≠0 ↔ (y:ZMod p)=3 := by
      have cast : ((y-3:ℚ):ZMod p)=(y:ZMod p)-3 := by simp [cast_sub hy (intg_ofNat 3)]
      constructor
      · intro n
        by_contra ne
        exact n (val_zero iz (by rwa [cast,sub_ne_zero]))
      · intro eq
        exact (val_pos (sub_ne_zero.mpr notFlex) iz (by rw [cast,eq,sub_self])).ne'
    rw [val,redP_some_int g _ hx]
    simp only [WeierstrassCurve.Affine.Point.some_ne_zero,false_or,
      WeierstrassCurve.Affine.Point.some.injEq,Rat.cast_zero,Rat.cast_ofNat]
    refine ⟨fun yy => ⟨?_,yy⟩,And.right⟩
    have c := cast_eqn g hx hy e
    rw [yy] at c
    apply (pow_eq_zero_iff (by decide : 3≠0)).mp
    linear_combination -c
  · rw [redP_some_inf g _ hx]
    simp only [true_or,iff_true]
    intro zero
    have ys : Intg p (y-3) := intg_of_val zero.ge
    have hy : Intg p y := by simpa using intg_add ys (intg_ofNat 3)
    obtain ⟨D,yd,xd⟩ := den_powers e
    rw [intg_iff,yd] at hy
    apply hx
    rw [intg_iff,xd]
    exact fun d => hy ((hp.out.dvd_of_dvd_pow d).trans (dvd_pow_self _ (by decide)))

theorem orbit_regular {n : ℤ} (nz : n≠0) : n • B≠0 ∧ Y (n • B)≠3 := by
  have pos : 0<heightLaw.value (n • B) := by
    rw [heightLaw.scale]
    exact mul_pos (sq_pos_of_ne_zero (by exact_mod_cast nz)) (by linarith [heightLaw.base.1])
  have no : n • B≠0 := fun h => by rw [h,value_zero] at pos; linarith
  refine ⟨no,?_⟩
  obtain ⟨x,y,e,pt⟩ := affine_of_nonzero no
  rw [pt]; change y≠3; rintro rfl
  have xz : x=0 := (pow_eq_zero_iff (by decide : 3≠0)).mp (by linarith : x^3=0)
  subst x
  change n • B=T at pt
  have vt : heightLaw.value T=0 := by simpa [value_zero heightLaw] using value_translate heightLaw 0 1
  rw [pt,vt] at pos; linarith

theorem orbit_read {p : ℕ} [Fact p.Prime] (g : Good p (9:ℚ) (9:ZMod p)) {n : ℤ}
    (nz : n≠0) : padicValRat p (pointRead n)≠0 ↔
      redHom g (n • B)=0 ∨ redHom g (n • B)=redHom g T := by
  obtain ⟨no,yn⟩ := orbit_regular nz
  obtain ⟨x,y,e,r⟩ := affine_of_nonzero no
  unfold pointRead
  rw [r] at yn ⊢
  exact read_residue g e yn

#print axioms good
#print axioms reduction_zero
#print axioms read_residue
#print axioms orbit_regular
#print axioms orbit_read
end OMA.SemiMagicCubes.WholeSquareSixShiftReduction

