import WholeSquareRowProduct
import AxialGapSearch
import CompatibleGapDeterminant
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Complex.Basic

/-! A single row polynomial formally invariant under every placement of
(1,ω,ω) specializes to an integer polynomial of the row offset. Its
secant determinant is therefore divisible by the entire vertical gap product. -/
namespace OMA.SemiMagicCubes.WholeSquareRepeatedInvariant

open ResearchClaims WholeSquareRowProduct
open scoped BigOperators

abbrev RowPoly := MvPolynomial (Fin 3) ℤ

/-- Substitution Xⱼ ↦ wⱼ Xⱼ, expanded in the monomial basis. -/
noncomputable def twist (P : RowPoly) (w : Fin 3 → ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (((P.coeff d : ℤ) : ℂ)*∏ j, w j^d j)

private theorem coeff_twist (P : RowPoly) (w : Fin 3 → ℂ) {d : Fin 3 →₀ ℕ}
    (hd : d ∈ P.support) :
    (twist P w).coeff d = ((P.coeff d : ℤ) : ℂ)*(∏ j, w j^d j) := by
  classical
  simp [twist,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,hd]

def weights (ω : ℂ) (s j : Fin 3) := if j=s then 1 else ω

def Fixed (P : RowPoly) (ω : ℂ) := ∀ s, twist P (weights ω s) = twist P (fun _ => 1)

/-- The three placements of the repeated phase force all three exponents
of each nonzero monomial to be multiples of three. -/
theorem exponent_dvd {P : RowPoly} {ω : ℂ} (root : IsPrimitiveRoot ω 3)
    (inv : Fixed P ω) {d : Fin 3 →₀ ℕ} (hd : d ∈ P.support) (j : Fin 3) : 3 ∣ d j := by
  have n : ((P.coeff d : ℤ) : ℂ) ≠ 0 := by exact_mod_cast MvPolynomial.mem_support_iff.mp hd
  have phase (s : Fin 3) : (∏ j, weights ω s j ^ d j) = 1 := by
    have h := congrArg (MvPolynomial.coeff d) (inv s)
    rw [coeff_twist P _ hd,coeff_twist P _ hd] at h
    simpa using mul_left_cancel₀ n h
  have a : 3 ∣ d 1+d 2 := (root.pow_eq_one_iff_dvd _).mp (by simpa [weights,Fin.prod_univ_three,pow_add] using phase 0)
  have b : 3 ∣ d 0+d 2 := (root.pow_eq_one_iff_dvd _).mp (by simpa [weights,Fin.prod_univ_three,pow_add] using phase 1)
  have c : 3 ∣ d 0+d 1 := (root.pow_eq_one_iff_dvd _).mp (by simpa [weights,Fin.prod_univ_three,pow_add] using phase 2)
  have sums (x y : ℕ) (h : 3 ∣ x+y) : (x : ZMod 3) + y = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (x+y) 3).mpr h
  have finite : ∀ x y z : ZMod 3, y+z=0 → x+z=0 → x+y=0 → x=0 ∧ y=0 ∧ z=0 := by decide
  obtain ⟨u,v,w⟩ := finite _ _ _ (sums _ _ a) (sums _ _ b) (sums _ _ c)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  fin_cases j <;> first | exact u | exact v | exact w

/-- The same integer polynomial in t works on every row of the grid. -/
noncomputable def along (P : RowPoly) (w : Fin 3 → ℤ) : Polynomial ℤ :=
  ∑ d ∈ P.support, Polynomial.C (P.coeff d) * ∏ j, (Polynomial.X + Polynomial.C (w j))^(d j / 3)

theorem eval_along {P : RowPoly} {ω : ℂ} (root : IsPrimitiveRoot ω 3) (inv : Fixed P ω)
    {x w : Fin 3 → ℤ} {u : ℤ} (cube : ∀ j, x j^3=u+w j) :
    MvPolynomial.eval x P = (along P w).eval u := by
  classical
  rw [MvPolynomial.eval_eq']
  simp only [along,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_prod,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X]
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← cube j,← pow_mul,Nat.mul_div_cancel' (exponent_dvd root inv hd j)]

/-- Applying the external secant construction to any such polynomial
receives the full gap product even before any branch selection. -/
theorem vertical_product_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {P : RowPoly} {ω : ℂ}
    (root : IsPrimitiveRoot ω 3) (inv : Fixed P ω) :
    let b := t g
    let y := fun i => MvPolynomial.eval (g i) P
    CompatibleGap.vdm b ∣ (b 2-b 0)*(y 1-y 0) - (b 1-b 0)*(y 2-y 0) := by
  let w (j : Fin 3) := g 0 j^3-g 0 0^3
  let T := t g
  let Q := along P w
  have eq (i : Fin 3) : MvPolynomial.eval (g i) P = Q.eval (T i) := by
    apply eval_along root inv
    intro j
    dsimp [w,T,t]
    linarith only [AxialSearch.rectangle hg 0 i 0 j]
  have dvd := CompatibleGap.vdm_dvd_det_eval (![Polynomial.C 1,Polynomial.X,Q] : Fin 3 → Polynomial ℤ) T
  simp only [Matrix.det_fin_three,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Polynomial.eval_C,Polynomial.eval_X,one_mul] at dvd
  obtain ⟨k,hk⟩ := dvd
  refine ⟨-k,?_⟩
  change (T 2-T 0)*(MvPolynomial.eval (g 1) P-MvPolynomial.eval (g 0) P)-
    (T 1-T 0)*(MvPolynomial.eval (g 2) P-MvPolynomial.eval (g 0) P)=_
  rw [eq,eq,eq]
  linear_combination -hk

/-- Evaluation of the monomial expansion is exactly diagonal substitution. -/
theorem eval_twist (P : RowPoly) (w x : Fin 3 → ℂ) :
    MvPolynomial.eval x (twist P w) =
      P.eval₂ (Int.castRingHom ℂ) (fun j => w j*x j) := by
  classical
  rw [MvPolynomial.eval₂_eq']
  simp only [twist,map_sum,MvPolynomial.eval_monomial,Int.coe_castRingHom]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Finsupp.prod_pow,mul_pow,Finset.prod_mul_distrib,mul_assoc]

/-- At total degree at most five the surviving monomials are a constant
and pure cubes. Every such secant vanishes identically. -/
theorem low_degree_secant_zero {g : Grid ℤ} (hg : SortedRootGrid g) {P : RowPoly} {ω : ℂ}
    (root : IsPrimitiveRoot ω 3) (inv : Fixed P ω) (degree : P.totalDegree ≤ 5) :
    let b := t g
    let y := fun i => MvPolynomial.eval (g i) P
    (b 2-b 0)*(y 1-y 0) - (b 1-b 0)*(y 2-y 0) = 0 := by
  classical
  let T := t g
  let m (d : Fin 3 →₀ ℕ) (i : Fin 3) := ∏ j, g i j^d j
  have line (d : Fin 3 →₀ ℕ) (hd : d ∈ P.support) :
      (T 2-T 0)*(m d 1-m d 0) - (T 1-T 0)*(m d 2-m d 0) = 0 := by
    have small := (MvPolynomial.le_totalDegree hd).trans degree
    have sum : d 0+d 1+d 2 ≤ 5 := by
      have eq : d.sum (fun _ n => n) = ∑ j : Fin 3, d j :=
        Finsupp.sum_fintype _ _ (fun _ => rfl)
      simpa only [eq,Fin.sum_univ_three] using small
    have a := exponent_dvd root inv hd 0
    have b := exponent_dvd root inv hd 1
    have c := exponent_dvd root inv hd 2
    have cases : (d 0=0 ∧ d 1=0 ∧ d 2=0) ∨ (d 0=3 ∧ d 1=0 ∧ d 2=0) ∨
        (d 0=0 ∧ d 1=3 ∧ d 2=0) ∨ (d 0=0 ∧ d 1=0 ∧ d 2=3) := by omega
    let w (j : Fin 3) := g 0 j^3-T 0
    have offset (i j : Fin 3) : g i j^3=T i+w j := by
      dsimp [w,T,t]
      linarith only [AxialSearch.rectangle hg 0 i 0 j]
    rcases cases with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;>
      simp only [m,Fin.prod_univ_three,a,b,c,pow_zero,one_mul,mul_one] <;>
      (try simp only [offset]) <;> ring
  change (T 2-T 0)*(MvPolynomial.eval (g 1) P-MvPolynomial.eval (g 0) P)-
    (T 1-T 0)*(MvPolynomial.eval (g 2) P-MvPolynomial.eval (g 0) P)=0
  simp only [MvPolynomial.eval_eq',← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro d hd
  change (T 2-T 0)*(P.coeff d*m d 1-P.coeff d*m d 0)-
    (T 1-T 0)*(P.coeff d*m d 2-P.coeff d*m d 0)=0
  linear_combination P.coeff d * line d hd

#print axioms eval_twist
#print axioms low_degree_secant_zero
#print axioms exponent_dvd
#print axioms eval_along
#print axioms vertical_product_dvd

end OMA.SemiMagicCubes.WholeSquareRepeatedInvariant
