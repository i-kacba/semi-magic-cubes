import WholeSquareJointReciprocityMatching
import ExclusiveDiagonalReduction

namespace OMA.SemiMagicCubes.WholeSquareJointReciprocity
open WeierstrassCurve ExclusiveDiagonalMW ExclusiveDiagonalReduction

variable {p : ℕ} [hp : Fact p.Prime]

/-- At every inert rational prime the inverse to cubing is an explicit power. -/
theorem inert_cubing (hi : p%3=2) : Function.Bijective (fun a : ZMod p => a^3) := by
  let k := 2*(p/3)+1
  have hk : 3*k = 2*(p-1)+1 := by dsimp [k]; omega
  have h (a : ZMod p) : a^(3*k)=a := by
    by_cases e : a=0
    · simp [e,hk]
    · rw [hk,pow_succ, Nat.mul_comm 2, pow_mul, ZMod.pow_card_sub_one_eq_one e]
      simp
  constructor
  · intro a b eq
    simpa only [← pow_mul,h] using congrArg (fun z : ZMod p => z^k) eq
  · intro a
    exact ⟨a^k,by change (a^k)^3=a; rw [← pow_mul,Nat.mul_comm,h]⟩

private def ordinate {D : ZMod p} : (curve D).toAffine.Point → Option (ZMod p)
  | .zero => none
  | .some _ y _ => some y

/-- Count actual nonsingular group points, also at primes dividing the multiplication level. -/
theorem inert_curve_order {D : ZMod p} (hi : p%3=2) (hd : (curve D).Δ≠0) :
    Nat.card (curve D).toAffine.Point=p+1 := by
  have cube := inert_cubing hi
  have bij : Function.Bijective (ordinate (D:=D)) := by
    constructor
    · rintro (_|⟨x,y,h⟩) (_|⟨x',y',h'⟩) e
      · rfl
      · cases e
      · cases e
      · change some y=some y' at e
        have ey := Option.some.inj e
        subst y'
        have ex := cube.1 (show x^3=x'^3 by
          linear_combination eqn_c h'.1 - eqn_c h.1)
        subst x'
        rfl
    · rintro (_|y)
      · exact ⟨.zero,rfl⟩
      · obtain ⟨x,hx⟩ := cube.2 (y^2-D)
        have eq := equation_c (show y^2=x^3+D by linear_combination -hx)
        exact ⟨.some x y ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp eq),rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_eq_fintype_card,
    Fintype.card_option,ZMod.card]

theorem inert_multiple_y_zero {D x y : ZMod p} (hi : p%3=2) (h2 : (2:ZMod p)≠0)
    (hd : (curve D).Δ≠0) (hn : (curve D).toAffine.Nonsingular x y)
    {N : ℕ} (level : p+1 ∣ 2*N) (Q : (curve D).toAffine.Point)
    (mulQ : N • Q = .some x y hn) : y=0 := by
  obtain ⟨k,hk⟩ := level
  rw [← inert_curve_order hi hd] at hk
  have tors : (2*N) • Q = 0 := by
    rw [hk,mul_nsmul,card_nsmul_eq_zero',nsmul_zero]
  rw [Nat.mul_comm 2 N,mul_nsmul,mulQ,two_nsmul] at tors
  have neg := eq_neg_of_add_eq_zero_left tors
  rw [Affine.Point.neg_some,Affine.Point.some.injEq,negY_c] at neg
  exact (mul_eq_zero.mp (show (2:ZMod p)*y=0 by linear_combination neg.2)).resolve_left h2

/-- Transfer a divisibility assumption on a rational point through the pinned good-reduction hom. -/
theorem rational_multiple_y_zero {D : ℚ} {Dp : ZMod p} (g : Good p D Dp)
    (hi : p%3=2) {x y : ℚ} (hn : (curve D).toAffine.Nonsingular x y) (hx : Intg p x)
    {N : ℕ} (level : p+1 ∣ 2*N) (Q : (curve D).toAffine.Point)
    (mulQ : N • Q = .some x y hn) : (y : ZMod p)=0 := by
  apply inert_multiple_y_zero hi g.two g.Δ (red_nonsingular g hx hn) level (redHom g Q)
  rw [← map_nsmul, mulQ]
  exact redP_some_int g hn hx

def gapQ {K : Type*} [CommRing K] (a b : K) := b^2+b*a+a^2

/-- Short Weierstrass image of the ordered difference of two cubes. -/
theorem gap_coordinates {K : Type*} [CommRing K] (a b : K) :
    (36*(b+a)*gapQ a b)^2 = (12*gapQ a b)^3 + (-432)*(b^3-a^3)^2 ∧
    (b-a)*gapQ a b=b^3-a^3 := by
  constructor <;> unfold gapQ <;> ring

/-- This predicate asserts divisibility of the actual finite-field marked point. -/
def markDiv (N : ℕ) (a b : ZMod p) : Prop :=
  let D := (-432)*(b^3-a^3)^2
  ∃ h : (curve D).toAffine.Nonsingular (12*gapQ a b) (36*(b+a)*gapQ a b),
    ∃ Q : (curve D).toAffine.Point, N • Q = .some _ _ h

private theorem mark_opposite {N : ℕ} (hi : p%3=2) (h2 : (2:ZMod p)≠0) (h3 : (3:ZMod p)≠0)
    (level : p+1 ∣ 2*N) {a b : ZMod p} (ne : b^3≠a^3) (hm : markDiv N a b) :
    a^3+b^3=0 := by
  obtain ⟨h,Q,hQ⟩ := hm
  let D := (-432)*(b^3-a^3)^2
  have h36 : (36:ZMod p)≠0 := by
    rw [show (36:ZMod p)=2^2*3^2 by ring]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have dn : D≠0 := by
    change (-432:ZMod p)*(b^3-a^3)^2≠0
    rw [show (-432:ZMod p)=-(2^4*3^3) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)))
      (pow_ne_zero _ (sub_ne_zero.mpr ne))
  have delta : (curve D).Δ≠0 := by
    have e : (curve D).Δ = -(2^4*3^3)*D^2 := by
      simp only [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
        WeierstrassCurve.b₆,WeierstrassCurve.b₈,curve_a₁,curve_a₂,curve_a₃,curve_a₄,curve_a₆]
      ring
    rw [e]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))) (pow_ne_zero _ dn)
  have ny := inert_multiple_y_zero hi h2 delta h level Q hQ
  have hn : gapQ a b≠0 := by
    intro e
    apply ne
    have m := (gap_coordinates a b).2
    rw [e,mul_zero] at m
    linear_combination -m
  have ab := (mul_eq_zero.mp ((mul_eq_zero.mp ny).resolve_right hn)).resolve_left h36
  linear_combination (b^2-b*a+a^2)*ab

private theorem siblings (i : Fin 3) : i+1≠i ∧ i+2≠i ∧ i+1≠i+2 :=
  (show ∀ i : Fin 3, i+1≠i ∧ i+2≠i ∧ i+1≠i+2 by decide) i

/-- In a residue-distinct grid at most three of the 18 marks are multiples of N. -/
theorem divisible_marks_le_three {N : ℕ} (hi : p%3=2)
    (h2 : (2:ZMod p)≠0) (h3 : (3:ZMod p)≠0) (h5 : (5:ZMod p)≠0) (level : p+1 ∣ 2*N)
    (A B : Fin 3 → ZMod p) (z : Cell → ZMod p) (inj : Function.Injective z)
    (grid : ∀ i, (z i)^3=A i.1+B i.2) (H V : Finset Cell)
    (hm : ∀ v ∈ H, markDiv N (z (v.1,v.2+1)) (z (v.1,v.2+2)))
    (vm : ∀ v ∈ V, markDiv N (z (v.1+1,v.2)) (z (v.1+2,v.2))) : H.card+V.card≤3 := by
  have ci : Function.Injective (fun i : Cell => (z i)^3) := (inert_cubing hi).1.comp inj
  apply opposite_pairs_le_three A B h2 h5 (by simpa only [← grid] using ci) H V
  · intro v hv
    obtain ⟨e,f,g⟩ := siblings v.2
    apply (horizontal_iff A B v e f g).mpr
    have ne : (z (v.1,v.2+2))^3≠(z (v.1,v.2+1))^3 :=
      fun h => g (congrArg Prod.snd (ci h).symm)
    simpa only [grid] using mark_opposite hi h2 h3 level ne (hm v hv)
  · intro v hv
    obtain ⟨e,f,g⟩ := siblings v.1
    apply (vertical_iff A B v e f g).mpr
    have ne : (z (v.1+2,v.2))^3≠(z (v.1+1,v.2))^3 :=
      fun h => g (congrArg Prod.fst (ci h).symm)
    simpa only [grid] using mark_opposite hi h2 h3 level ne (vm v hv)

#print axioms inert_cubing
#print axioms inert_curve_order
#print axioms inert_multiple_y_zero
#print axioms rational_multiple_y_zero
#print axioms gap_coordinates
#print axioms divisible_marks_le_three
end OMA.SemiMagicCubes.WholeSquareJointReciprocity
