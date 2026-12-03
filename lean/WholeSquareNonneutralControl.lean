import Mathlib

namespace OMA.SemiMagicCubes.WholeSquareNonneutral

/-- Rational Velu map quotienting by the two points (0,±4d), on x ≠ 0. -/
theorem velu_coordinates {F : Type*} [Field F] {d x y : F} (x0 : x≠0)
    (curve : y^2=x^3+16*d^2) :
    (y*(x^3-128*d^2)/x^3)^2 = ((x^3+64*d^2)/x^2)^3-432*d^2 := by
  field_simp [x0]
  linear_combination (x^3-128*d^2)^2*curve

/-- The nonconstant pair maps to the target of the isogeny. -/
theorem pair_on_curve {F : Type*} [Field F] (a b : F) :
    (36*(a+b)*(b^2+b*a+a^2))^2 = (12*(b^2+b*a+a^2))^3-432*(b^3-a^3)^2 := by ring

/-- The two horizontal seed classes multiply to the primitive unit class [-ω²]. -/
theorem seed_unit {F : Type*} [Field F] (w : F) (h : w^2+w+1=0) :
    (10-w)*(4-3*w) = -w^2*((1-10*w)*(3-4*w)) := by
  linear_combination (40*w^2-74*w+40)*h

/-- Split angular roots and the valuations of the rational gap factors at the seed. -/
theorem seed_residues :
    ((2:ZMod 7)^2+2+1=0 ∧ (9:ZMod 7)=2*1 ∧ (6:ZMod 7)=2^2*5) ∧
    ((9:ZMod 13)^2+9+1=0 ∧ (9:ZMod 13)=9*1 ∧ (6:ZMod 13)=9*5) ∧
    ((10:ZMod 37)^2+10+1=0 ∧ (10:ZMod 37)=10*1 ∧ (4:ZMod 37)=10^2*3) ∧
    ((9:ℤ)^3-1=8*7*13 ∧ (6:ℤ)^3-5^3=7*13 ∧
     (10:ℤ)^3-1=27*37 ∧ (4:ℤ)^3-3^3=37) := by decide

theorem seed_independence_digits {a b c d : ZMod 3}
    (p7 : c-d=0) (p13 : c+d=0) (p37 : a-b=0)
    (unit : a=b → c=0 → d=0 → b=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have z : (3:ZMod 3)=0 := by decide
  have cc : c=0 := by linear_combination (2:ZMod 3)*p7 + 2*p13 - c*z
  have dd : d=0 := by simpa [cc] using p13
  have ab := sub_eq_zero.mp p37
  have bb := unit ab cc dd
  exact ⟨ab.trans bb,bb,cc,dd⟩

/-- A transverse zero is simple on the strip y³-x³=D at x=ωa,y=c:
y is an implicit function of x there, and the denominator of the marked ratio is a unit. -/
theorem private_zero_chart {F : Type*} [Field F] {w a c : F}
    (w3 : w^3=1) (w2 : w^2≠1) (a0 : a≠0) :
    c^3-(w*a)^3 = c^3-a^3 ∧ w*a-w*a=0 ∧ a-w*(w*a)≠0 := by
  refine ⟨by simp [mul_pow,w3],sub_self _,?_⟩
  rw [show a-w*(w*a)=(1-w^2)*a by ring]
  exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm w2)) a0

/-- Points over a noncolliding missing-value zero have both affine coordinates nonzero. -/
theorem missing_simple_chart {F : Type*} [Field F] {a b l h k : F}
    (a0 : l^3≠a^3) (b0 : l^3≠b^3) (strip : k^3-h^3=b^3-a^3)
    (zero : h^3+l^3-a^3=0) : h≠0 ∧ k≠0 := by
  constructor
  · intro e; rw [e] at zero; apply a0; linear_combination zero
  · intro e; rw [e] at strip; apply b0; linear_combination zero + strip

/-- Exactly six of the nine phase points ramify for each nonzero pair of weights. -/
theorem six_branch_points (a b : ZMod 3) (nz : a≠0 ∨ b≠0) :
    (Finset.univ.filter (fun ij : ZMod 3 × ZMod 3 => a*ij.1+b*ij.2≠0)).card=6 := by
  decide +revert

#print axioms six_branch_points
#print axioms velu_coordinates
#print axioms pair_on_curve
#print axioms seed_unit
#print axioms seed_residues
#print axioms seed_independence_digits
#print axioms private_zero_chart
#print axioms missing_simple_chart
end OMA.SemiMagicCubes.WholeSquareNonneutral

