import RowDifferenceLabelHeight

/-! A discriminant test on the primitive root differences. The square test
lifts to a row exactly when its reconstructed positive branch has a cube scale. -/

namespace OMA.SemiMagicCubes.RowSlopeSquare

open RowLabelDenominators

def disc {R : Type*} [CommRing R] (H K q v : R) : R :=
  12*H*K*v*q*(v-q)^2 - 3*(H*v^2-K*q^2)^2

private theorem identity (H K q v z : ℚ) :
    (6*(K*q-H*v)*z+3*(K*q^2-H*v^2))^2 - disc H K q v =
      12*(K*q-H*v)*(K*((z+q)^3-z^3)-H*((z+v)^3-z^3)) := by unfold disc; ring

def branch (H K q v y : ℚ) : ℚ :=
  (y-3*(K*q^2-H*v^2))/(6*(K*q-H*v))

private theorem branch_law (H K q v y : ℚ) (ne : K*q-H*v ≠ 0) :
    6*(K*q-H*v)*branch H K q v y+3*(K*q^2-H*v^2)=y := by
  unfold branch
  field_simp
  ring

/-- Fixed cube gaps H,K and primitive root-step ratio q:v. -/
def HasRow (H K q v : ℚ) : Prop :=
  ∃ x d : ℚ, 0<x ∧ 0<d ∧ (x+q*d)^3=x^3+H ∧ (x+v*d)^3=x^3+K

theorem row_iff {H K q v : ℚ} (hH : H≠0) (ne : K*q-H*v ≠ 0) :
    HasRow H K q v ↔ ∃ y : ℚ, y^2 = disc H K q v ∧
      0 < branch H K q v y ∧ ∃ d : ℚ, 0<d ∧
        d^3*((branch H K q v y+q)^3-(branch H K q v y)^3)=H := by
  constructor
  · rintro ⟨x,d,hx,hd,b,c⟩
    let z := x/d
    have zd : z*d=x := div_mul_cancel₀ x hd.ne'
    have hq : d^3*((z+q)^3-z^3)=H := by rw [←zd] at b; linear_combination b
    have hv : d^3*((z+v)^3-z^3)=K := by rw [←zd] at c; linear_combination c
    let y := 6*(K*q-H*v)*z+3*(K*q^2-H*v^2)
    have recover : branch H K q v y = z := by
      unfold branch y
      field_simp [ne]
      ring
    refine ⟨y, ?_, by rw [recover]; exact div_pos hx hd, d, hd, by rw [recover]; exact hq⟩
    have cubic : K*((z+q)^3-z^3)-H*((z+v)^3-z^3)=0 := by
      rw [←hv,←hq]; ring
    exact sub_eq_zero.mp ((identity H K q v z).trans (by rw [cubic,mul_zero]))
  · rintro ⟨y,hy,hz,d,hd,hq⟩
    let z := branch H K q v y
    have form : 6*(K*q-H*v)*z+3*(K*q^2-H*v^2)=y := branch_law _ _ _ _ _ ne
    have id := identity H K q v z
    rw [form,hy,sub_self] at id
    have eq := (mul_eq_zero.mp id.symm).resolve_left (mul_ne_zero (by norm_num) ne)
    change d^3*((z+q)^3-z^3)=H at hq
    have hv : d^3*((z+v)^3-z^3)=K := by
      apply mul_left_cancel₀ hH
      linear_combination -d^3*eq+K*hq
    exact ⟨z*d,d,mul_pos hz hd,hd,by linear_combination hq,by linear_combination hv⟩

/-- Integral square, for the primitive q,v attached to every actual row. -/
theorem integer_square (r : Row) (s : r.Differences) :
    IsSquare (disc (r.H:ℤ) r.K s.q s.v) := by
  let z := (r.a:ℚ)/s.h
  have hp : (s.h:ℚ)≠0 := by exact_mod_cast s.hp.ne'
  have az : (r.a:ℚ)=z*s.h := (div_mul_cancel₀ _ hp).symm
  have b : (r.b:ℚ)=r.a+(s.q:ℚ)*s.h := by exact_mod_cast s.b_eq
  have c : (r.c:ℚ)=r.a+(s.v:ℚ)*s.h := by exact_mod_cast s.c_eq_a
  have hb : (r.b:ℚ)^3=r.a^3+r.H*(r.w:ℚ)^3 := by exact_mod_cast r.hb
  have hc : (r.c:ℚ)^3=r.a^3+r.K*(r.w:ℚ)^3 := by exact_mod_cast r.hc
  rw [b,az] at hb
  rw [c,az] at hc
  have cubic : (r.K:ℚ)*((z+s.q)^3-z^3)-r.H*((z+s.v)^3-z^3)=0 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hp)
    linear_combination (r.K:ℚ)*hb-(r.H:ℚ)*hc
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨6*((r.K:ℚ)*s.q-r.H*s.v)*z+3*(r.K*(s.q:ℚ)^2-r.H*(s.v:ℚ)^2),?_⟩
  have square := identity (r.H:ℚ) r.K s.q s.v z
  rw [cubic,mul_zero,sub_eq_zero] at square
  simpa only [disc,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,
    sq] using square.symm

#print axioms row_iff
#print axioms integer_square

end OMA.SemiMagicCubes.RowSlopeSquare
