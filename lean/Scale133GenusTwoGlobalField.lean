import Scale133GenusTwoGlobalPadic
import Scale133GenusTwoLocalGroup
import Scale133GenusTwoPoints
import Mathlib.FieldTheory.KummerPolynomial

/-! The first scale-133 elliptic quotient over its specified cubic number field. -/

namespace OMA.SemiMagicCubes.Scale133Global

open Polynomial Scale133Local

noncomputable section

def defining : ℚ[X] := X^3-C 152551

theorem defining_irreducible : Irreducible defining :=
  X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3) Scale133GenusTwo.cube_gap_ne

instance : Fact (Irreducible defining) := ⟨defining_irreducible⟩

abbrev F := AdjoinRoot defining

theorem degree_field : Module.finrank ℚ F=3 := by
  change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {defining})=3
  rw [finrank_quotient_span_eq_natDegree,defining,natDegree_X_pow_sub_C]

theorem radicand : AdjoinRoot.root defining ^ 3 = (152551:F) := by
  have e := AdjoinRoot.mk_self (f:=defining)
  change AdjoinRoot.mk defining (X^3-C 152551) = 0 at e
  simpa only [map_sub,map_pow,AdjoinRoot.mk_C,sub_eq_zero,map_ofNat,AdjoinRoot.root] using e

theorem embedding5 : Nonempty (F →+* ℚ_[5]) := by
  obtain ⟨t,ht⟩ := cubeRoot5
  exact ⟨AdjoinRoot.lift (algebraMap ℚ ℚ_[5]) t (by
    change aeval t (X^3-C (152551:ℚ))=0
    rw [map_sub,map_pow,aeval_X,aeval_C,ht,map_ofNat,sub_self])⟩

theorem noRoot (x : F) : rhs (k F) x≠0 := by
  obtain ⟨f⟩ := embedding5
  intro e
  apply noRootPadic (f x)
  simpa only [rhs,k,map_add,map_sub,map_mul,map_pow,map_div₀,map_natCast,map_ofNat,map_zero]
    using congrArg f e

abbrev E := curve (k F)
abbrev G := E.Point

theorem good_model : E.Δ≠0 := by
  norm_num [E,curve,k,N,D,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]

theorem two_torsion {P : G} (h : (2:ℕ) • P=0) : P=0 := by
  cases P with
  | zero => rfl
  | some x y hy =>
    let T : G := .some x y hy
    have hh : T+T=0 := (two_nsmul T).symm.trans h
    have e : T= -T := @eq_neg_of_add_eq_zero_left G _ T T hh
    have rawEq := congrArg raw e
    change raw (.some x y hy : G) = raw (-(.some x y hy : G)) at rawEq
    rw [WeierstrassCurve.Affine.Point.neg_some] at rawEq
    have sign : y= -y := by simpa [raw,E,curve,WeierstrassCurve.Affine.negY] using rawEq
    have y0 : y=0 := by linear_combination sign / 2
    have f := (E.equation_iff x y).mp hy.1
    exfalso; apply noRoot x
    simp [E,curve,y0,rhs] at f ⊢
    linear_combination -f

theorem double_injective : Function.Injective (nsmulAddMonoidHom (α:=G) 2) := by
  intro P Q e
  apply sub_eq_zero.mp
  apply two_torsion
  change (nsmulAddMonoidHom (α:=G) 2) (P-Q)=0
  rw [map_sub,e,sub_self]

#print axioms defining_irreducible
#print axioms degree_field
#print axioms radicand
#print axioms embedding5
#print axioms noRoot
#print axioms good_model
#print axioms two_torsion
#print axioms double_injective

end
end OMA.SemiMagicCubes.Scale133Global
