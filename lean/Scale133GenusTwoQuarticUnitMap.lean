import Scale133GenusTwoQuarticUnitRational
import Scale133GenusTwoGlobalPadic
import Scale133GenusTwoLocalGroup

/-! Explicit rational map from the binary quartic to the first elliptic
quotient. Every rational quartic point maps to a nonzero abscissa. -/
namespace OMA.SemiMagicCubes.Scale133Global.UnitQuartic
open Scale133Local CubicUnitData
noncomputable section

def numCoeffs : Fin 5 → ℤ := ![99610630,217752766,305372529,-760163656,-452270473]

def num {R : Type} [CommRing R] (t : R) : R :=
  99610630*t^4+217752766*t^3+305372529*t^2-760163656*t-452270473

theorem num_eq_binary {R : Type} [CommRing R] (t : R) : num t=binary numCoeffs t 1 := by
  simp [num,binary,numCoeffs,sub_eq_add_neg,add_assoc]

theorem num_residue : ∀ a b : ZMod 19, binary numCoeffs a b=0 → a=0 ∧ b=0 := by decide +kernel

theorem num_ne (x : ℚ) : num x≠0 := by
  rw [num_eq_binary]
  exact rational_no_root numCoeffs (p:=19) (by decide) num_residue x

def sextic {R : Type} [CommRing R] (t : R) : R := 
  9201938493460748*t^6+30657900344813364*t^5+13249139937855360*t^4+
  190039621805274920*t^3+312760181309917740*t^2+197458354416829188*t-60481714928520664

theorem map_identity {R : Type} [CommRing R] (t : R) :
    1147^2*(4*num t)^3+(3*1147*(4*num t)-257908*quart t)^2*quart t=sextic t^2 := by
  unfold num quart sextic
  ring

theorem nonzero_image {t y : ℚ} (h : y^2=quart t) :
    let x := 4*num t/quart t
    let Y := sextic t/(1147*y^3)
    x≠0 ∧ Y^2=rhs (k ℚ) x := by
  have hn := rational_nonzero t
  have yn : y≠0 := by intro e; exact hn (h.symm.trans (by simp [e]))
  refine ⟨div_ne_zero (mul_ne_zero (by norm_num) (num_ne t)) hn,?_⟩
  dsimp only [rhs]
  rw [div_pow,←map_identity,←h,show k ℚ=257908/1147 by norm_num [k,N,D]]
  field_simp [yn] <;> ring

theorem excludes_quartic (bound : ∀ x y : ℚ, y^2=rhs (k ℚ) x → x=0) :
    ¬ ∃ t y : ℚ, y^2=quart t := by
  rintro ⟨t,y,h⟩
  exact (nonzero_image h).1 (bound _ _ (nonzero_image h).2)

#print axioms numCoeffs
#print axioms num
#print axioms num_eq_binary
#print axioms num_residue
#print axioms num_ne
#print axioms sextic
#print axioms map_identity
#print axioms nonzero_image
#print axioms excludes_quartic
end
end OMA.SemiMagicCubes.Scale133Global.UnitQuartic
