import WholeSquareReverseRowConjugateControl
import SlopeQuarticReversePair

/-! The sign and projective obstructions to a descent by the polar map. -/
namespace OMA.SemiMagicCubes.WholeSquareReverseRowConjugate

open ResearchClaims PrimitiveRoots WholeSquareProjectiveUniform WholeSquarePrimitiveFiniteness
open SlopeQuarticReverse

def rowJ {R : Type} [Ring R] (g : Grid R) (i : Fin 3) : R :=
  conjugateNorm (g i 0) (g i 1) (g i 2)

def rowPolar (g : Grid ℚ) (i j : Fin 3) : ℚ :=
  ![polar (g i 0) (g i 1) (g i 2),
    polar (g i 1) (g i 2) (g i 0),polar (g i 2) (g i 0) (g i 1)] j

theorem no_positive_polar_row {x y z c : ℚ} (xp : 0 < x) (xy : x < y) (yz : y < z) :
    ¬ (0 < c*polar x y z ∧ 0 < c*polar z x y) := by
  have yp := xp.trans xy
  have zp := yp.trans yz
  have xz := xy.trans yz
  have neg : polar x y z < 0 := by
    unfold polar
    nlinarith only [mul_lt_mul_of_pos_left xy xp,mul_lt_mul_of_pos_left xz yp]
  have pos : 0 < polar z x y := by
    unfold polar
    nlinarith only [mul_lt_mul_of_pos_right xz yp,mul_lt_mul_of_pos_left yz zp]
  intro ⟨a,b⟩
  rcases le_or_gt 0 c with cp|cn
  · exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos cp neg.le)) a
  · exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg cn.le pos.le)) b

theorem row_polar_involution (g : Grid ℚ) (i j : Fin 3) :
    rowPolar (rowPolar g) i j=rowJ g i*g i j := by
  fin_cases j <;> simp [rowPolar,rowJ,polar,conjugateNorm] <;> ring

theorem row_polar_scale (g : Grid ℚ) (c : Fin 3 → ℚ) (i j : Fin 3) :
    rowPolar (fun a b => c a*g a b) i j=(c i)^2*rowPolar g i j := by
  fin_cases j <;> simp [rowPolar,polar] <;> ring

/-- Two additive arrays with projectively proportional corresponding
rows already differ by one common scale. -/
theorem row_scale_global {g h : Grid ℚ} (hg : SortedRootGrid g) (hh : SortedRootGrid h)
    {c : Fin 3 → ℚ} (eq : ∀ i j, h i j=c i*g i j) :
    ∀ i j, h i j=c 0*g i j := by
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have ne : g 0 2^3-g 0 0^3≠0 := sub_ne_zero.mpr (mono (hg.2.2.1 0 (by decide))).ne'
  have all (i : Fin 3) : c i=c 0 := by
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
    apply mul_right_cancel₀ ne
    have ag := hg.2.2.2.2 i 2
    have ah := hh.2.2.2.2 i 2
    rw [eq i 2,eq 0 0,eq i 0,eq 0 2] at ah
    simp only [mul_pow] at ah
    linear_combination ah-(c i)^3*ag
  intro i j
  rw [eq,all i]

/-- An entrywise sign repair of a glued row-polar array cannot preserve
distinctness. The signed and absolute outer gaps would have to be
constant simultaneously. -/
theorem abs_repair_repeats_rows {g : Grid ℚ}
    (add : ∀ i j, g i j^3+g 0 0^3=g i 0^3+g 0 j^3)
    (neg : ∀ i, g i 0 < 0) (pos : ∀ i, 0 < g i 2)
    (repair : ∀ i j, |g i j|^3+|g 0 0|^3=|g i 0|^3+|g 0 j|^3) :
    ∀ i j, g i j=g 0 j := by
  intro i j
  have b := repair i 2
  rw [abs_of_pos (pos i),abs_of_neg (neg 0),abs_of_neg (neg i),abs_of_pos (pos 0)] at b
  have base : g i 0^3=g 0 0^3 := by linear_combination (1/2:ℚ)*(b-add i 2)
  apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
  linear_combination add i j+base

private theorem normalized_row_scale {g h : Grid ℤ} (hg : g ∈ candidates) (hh : h ∈ candidates)
    {c : Fin 3 → ℚ} (eq : ∀ i j, normalize h i j=c i*normalize g i j) : h=g := by
  have G := normalize_mem hg
  have H := normalize_mem hh
  have all := row_scale_global G.1 H.1 eq
  have c₀ : c 0=1 := by have q := all 0 0; rw [H.2,G.2,mul_one] at q; exact q.symm
  apply normalize_inj hh hg
  funext i j
  simpa only [c₀,one_mul] using all i j

/-- If a positive primitive array is obtained by two passes on the
same axis, with arbitrary rational row rescalings, it is the original. -/
theorem polar_twice_rigid {g h : Grid ℤ} (hg : SortedRootGrid g) (pg : Primitive g)
    (hh : SortedRootGrid h) (ph : Primitive h) (r s : Fin 3 → ℚ)
    (eq : ∀ i j, normalize h i j=
      s i*rowPolar (fun a b => r a*rowPolar (normalize g) a b) i j) :
    h=g := by
  apply normalized_row_scale ⟨hg,pg⟩ ⟨hh,ph⟩ (c:=fun i => s i*(r i)^2*rowJ (normalize g) i)
  intro i j
  rw [eq,row_polar_scale,row_polar_involution]
  ring

/-- Any positive primitive completion preserving the three ordinary
slopes and the common cube-gap ratio is projectively trivial. -/
theorem positive_same_invariants {g h : Grid ℤ} (hg : SortedRootGrid g) (pg : Primitive g)
    (hh : SortedRootGrid h) (ph : Primitive h)
    (kr : ratio (normalize g)=ratio (normalize h))
    (sr : ∀ i, slope (normalize g) i=slope (normalize h) i) : h=g := by
  let G := normalize g
  let H := normalize h
  have pG := (normalize_mem (show g∈candidates from ⟨hg,pg⟩)).1
  have pH := (normalize_mem (show h∈candidates from ⟨hh,ph⟩)).1
  apply normalized_row_scale ⟨hg,pg⟩ ⟨hh,ph⟩ (c:=fun i => H i 0/G i 0)
  intro i j
  have e := congrFun (key_of_same_slope pG pH (sr i) kr) j
  change G i j/G i 0=H i j/H i 0 at e
  have a : G i 0≠0 := (pG.2.1 i 0).ne'
  have b : H i 0≠0 := (pH.2.1 i 0).ne'
  change H i j=(H i 0/G i 0)*G i j
  field_simp [a]
  linear_combination -(div_eq_div_iff a b).mp e

#print axioms no_positive_polar_row
#print axioms row_polar_involution
#print axioms row_polar_scale
#print axioms row_scale_global
#print axioms abs_repair_repeats_rows
#print axioms polar_twice_rigid
#print axioms positive_same_invariants

end OMA.SemiMagicCubes.WholeSquareReverseRowConjugate
