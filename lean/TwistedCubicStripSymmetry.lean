import TwistedCubicProp3Rows
import Mathlib.NumberTheory.Real.Irrational

/-! Exact row-relabeling reduction for the ordinary squarefree strip. -/
namespace OMA.SemiMagicCubes.TwistedCubicStripSymmetry

open TwistedCubicProp3 Polynomial

abbrev Pattern := Fin 4 → Fin 4

def valid (p : Pattern) : Prop := p 3=3 ∧ ∀ i, i≠3 → p i≠i

def representative : Fin 7 → Pattern :=
  ![![1,0,0,3], ![1,2,0,3], ![1,0,3,3], ![3,0,0,3],
    ![1,2,3,3], ![1,3,3,3], ![3,3,3,3]]

def relabel (s : Equiv.Perm (Fin 4)) (p : Pattern) : Pattern :=
  fun i => s (p (s.symm i))

set_option maxHeartbeats 1500000 in
theorem seven_orbits :
    ∀ p : Pattern, valid p →
      ∃ s : Equiv.Perm (Fin 4), s 3=3 ∧
        ∃ q : Fin 7, ∀ i, relabel s p i=representative q i := by
  unfold valid
  decide +kernel

private theorem others_under :
    ∀ (s : Equiv.Perm (Fin 4)) (m c : Fin 4), m≠c →
      let old := oth m c
      let new := oth (s m) (s c)
      (s old.1=new.1 ∧ s old.2=new.2) ∨ (s old.1=new.2 ∧ s old.2=new.1) := by
  decide +kernel

theorem row_relabel (w : Fin 4 → ℂ) (s : Equiv.Perm (Fin 4)) {m c : Fin 4} (mc : m≠c)
    (h : Row w m c) :
    Row (fun i => w (s.symm i)) (s m) (s c) := by
  obtain ⟨h₁,h₂⟩|⟨h₁,h₂⟩ := others_under s m c mc
  · simpa only [Row,←h₁,←h₂,Equiv.symm_apply_apply] using h
  · unfold Row at h ⊢
    rw [←h₁,←h₂]
    simp only [Equiv.symm_apply_apply]
    rwa [rowE_swap]

/-- Every admissible strip system relabels to one of seven systems. The
points are arbitrary, so no affine chart normalization is required. -/
theorem reduce_strip {w : Fin 4 → ℂ} {p : Pattern}
    (ad : Adm w) (vp : valid p) (h : ∀ i, i≠3 → Row w i (p i)) :
    ∃ q : Fin 7, ∃ v : Fin 4 → ℂ, Adm v ∧ ∀ i, i≠3 → Row v i (representative q i) := by
  obtain ⟨s,s3,q,eq⟩ := seven_orbits p vp
  let v : Fin 4 → ℂ := fun i => w (s.symm i)
  refine ⟨q,v,⟨fun i => ad.1 (s.symm i),ad.2.comp s.symm.injective⟩,?_⟩
  intro i i3
  have inv : s.symm i≠3 := by
    intro e
    apply i3
    rw [←s3,←e,Equiv.apply_symm_apply]
  have step := row_relabel w s (Ne.symm (vp.2 _ inv)) (h _ inv)
  simpa only [Equiv.apply_symm_apply, show s (p (s.symm i))=representative q i from eq i] using step

/-- The strict nearest-neighbor obstruction also removes the cycle from
the seven-orbit reduction, with no affine normalization assumption. -/
theorem reduce_strip_six {w : Fin 4 → ℂ} {p : Pattern}
    (ad : Adm w) (vp : valid p) (h : ∀ i, i≠3 → Row w i (p i)) :
    ∃ q : Fin 7, q≠1 ∧ ∃ v : Fin 4 → ℂ,
      Adm v ∧ ∀ i, i≠3 → Row v i (representative q i) := by
  obtain ⟨q,v,va,vh⟩ := reduce_strip ad vp h
  refine ⟨q,?_,v,va,vh⟩
  rintro rfl
  exact no_cycle_120 va ⟨vh 0 (by decide),vh 1 (by decide),vh 2 (by decide)⟩

/-- Two proportional differences in a common cube-gap strip leave a
difference-of-squares pencil. -/
theorem difference_pencil_product {x y u v p : ℝ[X]} {a b k : ℝ}
    (pn : p≠0) (gap : x^3-y^3=u^3-v^3)
    (dx : x-y=C a*p) (du : u-v=C b*p) (scale : k^2*b=a) :
    (3*C b) * ((u+v+C k*(x+y))*(u+v-C k*(x+y))) =
      ((C a)^3-(C b)^3)*p^2 := by
  have four (s t : ℝ[X]) : 4*(s^3-t^3)=(s-t)*(3*(s+t)^2+(s-t)^2) := by ring
  have hx : 4*(x^3-y^3) = (C a*(3*(x+y)^2+(C a)^2*p^2))*p := by
    rw [four,dx]
    ring
  have hu : 4*(u^3-v^3) = (C b*(3*(u+v)^2+(C b)^2*p^2))*p := by
    rw [four,du]
    ring
  have eq := (mul_right_cancel₀ pn) (hx.symm.trans ((congrArg (fun z => 4*z) gap).trans hu))
  have aeq : C a=(C k)^2*C b := by
    simpa only [map_mul,map_pow] using congrArg (C : ℝ →+* ℝ[X]) scale.symm
  rw [aeq] at eq ⊢
  linear_combination -eq

/-- The factor left by two coprime proportional-difference pairs has
even degree. This isolates the algebraic step of the real pencil argument. -/
theorem coprime_square_even_degree {a b p : ℝ[X]} (an : a≠0)
    (cop : IsCoprime a b) (square : Associated (p^2) (a*b)) :
    Even a.natDegree := by
  obtain ⟨d,h⟩ := exists_associated_pow_of_associated_pow_mul cop square
  have hn : d^2≠0 := by
    intro hz
    exact an (zero_dvd_iff.mp (hz ▸ h.dvd))
  have da := natDegree_le_of_dvd h.dvd an
  have ad := natDegree_le_of_dvd h.dvd' hn
  have eq := le_antisymm ad da
  rw [natDegree_pow] at eq
  exact ⟨d.natDegree, by omega⟩

private theorem not_square_13 (q : ℚ) : q^2≠13 := by
  intro h
  have hi : Irrational (Real.sqrt 13) := by
    simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 13 by norm_num)
  have he : (q:ℝ)^2=13 := by exact_mod_cast h
  exact hi ⟨|q|,by rw [Rat.cast_abs,←Real.sqrt_sq_eq_abs,he]⟩

/-- The ordinates in the zero-dimensional components of the existing
classification have discriminant 13 up to a rational square. -/
theorem rational_ordinate_obstruction (y : ℚ) :
    3*y^2-y-1≠0 ∧ 3*y^2+y-1≠0 ∧ 3*y^2+4*y-3≠0 := by
  refine ⟨fun h => not_square_13 (6*y-1) ?_,
    fun h => not_square_13 (6*y+1) ?_,fun h => not_square_13 (3*y+2) ?_⟩
  · linear_combination 12*h
  · linear_combination 12*h
  · linear_combination 3*h

#print axioms seven_orbits
#print axioms row_relabel
#print axioms reduce_strip
#print axioms reduce_strip_six
#print axioms difference_pencil_product
#print axioms coprime_square_even_degree
#print axioms rational_ordinate_obstruction

end OMA.SemiMagicCubes.TwistedCubicStripSymmetry
