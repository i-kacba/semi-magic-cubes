import Scale133GenusTwoGlobalField
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Norm.Basic

/-! The cubic two-descent algebra and its norm at a square root of x−θ. -/

namespace OMA.SemiMagicCubes.Scale133Global

open Polynomial Scale133Local

noncomputable section

def divisionPoly : F[X] := X^3+C 9*X^2-C (6*k F)*X+C ((k F)^2)

theorem division_monic : divisionPoly.Monic := by unfold divisionPoly; monicity!

theorem division_degree : divisionPoly.natDegree=3 := by unfold divisionPoly; compute_degree!

theorem division_eval (x : F) : divisionPoly.eval x=rhs (k F) x := by
  simp only [divisionPoly,rhs,eval_add,eval_sub,eval_pow,eval_mul,eval_C,eval_X]

theorem division_irreducible : Irreducible divisionPoly := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [division_degree]; decide)
  intro x; change divisionPoly.eval x≠0; rw [division_eval]; exact noRoot x

instance : Fact (Irreducible divisionPoly) := ⟨division_irreducible⟩

abbrev L := AdjoinRoot divisionPoly
abbrev ι := algebraMap F L
abbrev θ := AdjoinRoot.root divisionPoly

theorem theta_equation : θ^3+9*θ^2-6*ι (k F)*θ+(ι (k F))^2=0 := by
  have e := AdjoinRoot.mk_self (f:=divisionPoly)
  change AdjoinRoot.mk divisionPoly (X^3+C 9*X^2-C (6*k F)*X+C ((k F)^2))=0 at e
  simpa only [map_add,map_sub,map_mul,map_pow,AdjoinRoot.mk_C,map_ofNat,AdjoinRoot.root,ι,AdjoinRoot.algebraMap_eq] using e

theorem x_sub_ne (x : F) : ι x-θ≠0 := by
  intro h; have t := sub_eq_zero.mp h
  apply noRoot x
  apply ι.injective
  simp only [rhs,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,t]
  exact theta_equation

private abbrev pb := AdjoinRoot.powerBasis division_monic.ne_zero

def charCubic (r : L) : F[X] := (Algebra.leftMulMatrix pb.basis r).charpoly

theorem norm_shift (x : F) (r : L) : Algebra.norm F (ι x-r)=(charCubic r).eval x := by
  rw [charCubic,Matrix.eval_charpoly,Algebra.norm_eq_matrix_det pb.basis,map_sub,
    (Algebra.leftMulMatrix pb.basis).commutes]; rfl

theorem norm_theta (x : F) : Algebra.norm F (ι x-θ)=rhs (k F) x := by
  rw [norm_shift,←division_eval]
  change ((Algebra.leftMulMatrix pb.basis pb.gen).charpoly).eval x=_
  rw [charpoly_leftMulMatrix,AdjoinRoot.minpoly_powerBasis_gen_of_monic division_monic]

theorem char_expansion (r : L) : ∃ a b c : F, ∀ t : F,
    (charCubic r).eval t=t^3+a*t^2+b*t+c := by
  let g := charCubic r
  have deg : g.natDegree=3 := by
    rw [show g=(Algebra.leftMulMatrix pb.basis r).charpoly from rfl,Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]; exact division_degree
  have top : g.coeff 3=1 := by rw [←deg,←Polynomial.leadingCoeff]; exact Matrix.charpoly_monic _
  refine ⟨g.coeff 2,g.coeff 1,g.coeff 0,?_⟩
  intro t
  change g.eval t=_
  rw [eval_eq_sum_range' (n:=4) (by omega),Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_succ,top]
  simp; ring

/-- A square root in the cubic field supplies the symmetric functions
needed for a tangent half on the elliptic curve. -/
theorem square_tangent {x y : F} (on : y^2=rhs (k F) x)
    {r : L} (sq : r^2=ι x-θ) :
    ∃ m v : F, m^2=3*x+9+2*v ∧ v^2=3*x^2+18*x-6*k F+2*m*y := by
  obtain ⟨a,b,c,coeff⟩ := char_expansion r
  have identity (t : F) :
      (t^3+a*t^2+b*t+c)*((-t)^3+a*(-t)^2+b*(-t)+c)=rhs (k F) (x-t^2) := by
    rw [←coeff,←coeff,←norm_shift,←norm_shift,←map_mul,←norm_theta]
    congr 1
    rw [map_neg,map_sub,map_pow]
    linear_combination sq
  have c2 : c^2=y^2 := by simpa [pow_two,on.symm] using identity 0
  have b1 : a^2=3*x+9+2*b := by
    have e1 := identity 1
    have e2 := identity 2
    dsimp [rhs] at *
    linear_combination (e2-4*e1+3*(identity 0))/12
  have b2 : b^2=3*x^2+18*x-6*k F+2*a*c := by
    have e := identity 1
    dsimp [rhs] at *
    linear_combination b1-e+c2+on
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp c2 with eq|eq
  · exact ⟨a,b,b1,eq ▸ b2⟩
  · refine ⟨-a,b,by simpa using b1,?_⟩
    rw [eq] at b2
    linear_combination b2

#print axioms division_monic
#print axioms division_degree
#print axioms division_eval
#print axioms division_irreducible
#print axioms theta_equation
#print axioms x_sub_ne
#print axioms norm_shift
#print axioms norm_theta
#print axioms char_expansion
#print axioms square_tangent

end
end OMA.SemiMagicCubes.Scale133Global
