import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.AdjoinRoot

/-! Once the retained shape and anchor have been fixed, the two missing
cubics are monic equations in separate variables. Their ideal introduces
no equality on the retained coefficient ring. -/
namespace OMA.SemiMagicCubes.WholeSquareSecantElimination

open Polynomial

private noncomputable def missingCube {R : Type*} [CommRing R] (r : R) : Polynomial R :=
  X^3-C r

private theorem missingCube_of_injective {R : Type*} [CommRing R] (r : R) :
    Function.Injective (AdjoinRoot.of (missingCube r)) := by
  cases subsingleton_or_nontrivial R with
  | inl h => exact fun _ _ _ => Subsingleton.elim _ _
  | inr h =>
    let f := missingCube r
    have monic : f.Monic := monic_X_pow_sub_C r (by decide)
    have degree : f.degree=3 := degree_X_pow_sub_C (by decide : 0 < (3:ℕ)) r
    have low (a : R) : C a %ₘ f = C a :=
      (modByMonic_eq_self_iff monic).mpr (degree_C_le.trans_lt (by rw [degree]; decide))
    intro a b eq
    have e := congrArg (AdjoinRoot.modByMonicHom monic) eq
    change AdjoinRoot.modByMonicHom monic (AdjoinRoot.mk f (C a)) =
      AdjoinRoot.modByMonicHom monic (AdjoinRoot.mk f (C b)) at e
    simpa only [AdjoinRoot.modByMonicHom_mk,low,C_inj] using e

private theorem missingCube_root {R : Type*} [CommRing R] (r : R) :
    (AdjoinRoot.root (missingCube r))^3 = AdjoinRoot.of (missingCube r) r := by
  let f := missingCube r
  have e : AdjoinRoot.mk f (X^3-C r)=0 := AdjoinRoot.mk_self (f:=f)
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at e
  exact sub_eq_zero.mp e

/-- Even after any relations or localization on the seven retained cells,
eliminating both missing roots algebraically produces the zero ideal in
the coefficient ring. The cube-root conditions in the original ring
require an arithmetic argument. -/
theorem missing_cubics_elimination {R : Type*} [CommRing R] (p q c : R)
    (h : MvPolynomial.C c ∈ Ideal.span
      {MvPolynomial.X (0:Fin 2)^3-MvPolynomial.C p,
        MvPolynomial.X (1:Fin 2)^3-MvPolynomial.C q}) : c=0 := by
  let f := missingCube p
  let g := missingCube (AdjoinRoot.of f q)
  let base : R →+* AdjoinRoot g := (AdjoinRoot.of g).comp (AdjoinRoot.of f)
  let r : Fin 2 → AdjoinRoot g := ![AdjoinRoot.of g (AdjoinRoot.root f),AdjoinRoot.root g]
  let e := MvPolynomial.eval₂Hom base r
  have inj : Function.Injective base :=
    (missingCube_of_injective (AdjoinRoot.of f q)).comp (missingCube_of_injective p)
  have hp : r 0^3=base p := by
    change (AdjoinRoot.of g (AdjoinRoot.root f))^3=AdjoinRoot.of g (AdjoinRoot.of f p)
    rw [← map_pow,missingCube_root]
  have hq : r 1^3=base q := missingCube_root (AdjoinRoot.of f q)
  have ker : Ideal.span
      {MvPolynomial.X (0:Fin 2)^3-MvPolynomial.C p,
        MvPolynomial.X (1:Fin 2)^3-MvPolynomial.C q} ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    intro x hx
    change x ∈ RingHom.ker e
    rw [RingHom.mem_ker]
    rcases Set.mem_insert_iff.mp hx with z | z
    · rw [z]
      simp only [e,map_sub,map_pow,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C,hp,sub_self]
    · rw [Set.mem_singleton_iff.mp z]
      simp only [e,map_sub,map_pow,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C,hq,sub_self]
  have z := RingHom.mem_ker.mp (ker h)
  change MvPolynomial.eval₂Hom base r (MvPolynomial.C c)=0 at z
  rw [MvPolynomial.eval₂Hom_C,← map_zero base] at z
  exact inj z

#print axioms missing_cubics_elimination

end OMA.SemiMagicCubes.WholeSquareSecantElimination
