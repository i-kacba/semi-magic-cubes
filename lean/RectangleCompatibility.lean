import RectangleQuotient

/-! Compatibility among the distinguished points on the nine rectangle quotients. -/
namespace OMA.SemiMagicCubes.RectangleCompatibility

open ResearchClaims RectangleQuotient

abbrev G := Grid ℚ

def vgap (g : G) (i k : Fin 3) := g k 0^3 - g i 0^3
def hgap (g : G) (j l : Fin 3) := g 0 l^3 - g 0 j^3

def ratio (g : G) (i k j l : Fin 3) := (g i j * g i l) / (g k j * g k l)
def X (g : G) (i k j l : Fin 3) := abscissa (vgap g i k) (ratio g i k j l)

private theorem vpos {g : G} (hg : SortedRootGrid g) {i k : Fin 3} (hik : i < k) :
    0 < vgap g i k :=
  sub_pos.mpr (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3) (hg.2.2.2.1 0 hik))

private theorem hpos {g : G} (hg : SortedRootGrid g) {j l : Fin 3} (hjl : j < l) :
    0 < hgap g j l :=
  sub_pos.mpr (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3) (hg.2.2.1 0 hjl))

theorem mark {g : G} (hg : SortedRootGrid g) {i k j l : Fin 3} (hik : i<k) (hjl : j<l) :
    IsMark (vgap g i k) (hgap g j l) (ratio g i k j l) := by
  apply rectangle_mark (a := g i j) (b := g i l) (c := g k j) (d := g k l)
    (L := 1) (hg.2.1 _ _) (vpos hg hik) (hpos hg hjl) zero_lt_one <;>
    dsimp [hgap,vgap] <;> linarith only [hg.2.2.2.2 i j, hg.2.2.2.2 i l,
      hg.2.2.2.2 k j, hg.2.2.2.2 k l]

private def factor (g : G) (i k j l : Fin 3) :=
  2*vgap g i k/(g k j*g k l-g i j*g i l)

/-- The square class of the abscissa is the product of the four corner roots. -/
theorem corner_factor {g : G} (hg : SortedRootGrid g) {i k : Fin 3} (hik : i<k)
    (j l : Fin 3) :
    X g i k j l = (g i j*g i l*g k j*g k l)*(factor g i k j l)^2 := by
  have pos := hg.2.1
  have lt : g i j*g i l < g k j*g k l :=
    (mul_lt_mul_of_pos_right (hg.2.2.2.1 j hik) (pos i l)).trans
      (mul_lt_mul_of_pos_left (hg.2.2.2.1 l hik) (pos k j))
  have h₁ := sub_ne_zero.mpr lt.ne
  have h₂ := sub_ne_zero.mpr lt.ne'
  unfold X ratio abscissa factor
  rw [div_sub_one (mul_ne_zero (pos k j).ne' (pos k l).ne')]
  field_simp [h₁,h₂]
  ring

/-- Each column pair gives three abscissas whose product is a rational square. -/
theorem strip_rows {g : G} (hg : SortedRootGrid g) (j l : Fin 3) :
    IsSquare (X g 0 1 j l * X g 1 2 j l * X g 0 2 j l) := by
  rw [corner_factor hg (by decide : (0 : Fin 3)<1),corner_factor hg (by decide : (1 : Fin 3)<2),
      corner_factor hg (by decide : (0 : Fin 3)<2)]
  refine ⟨(g 0 j*g 0 l*g 1 j*g 1 l*g 2 j*g 2 l) *
    (factor g 0 1 j l*factor g 1 2 j l*factor g 0 2 j l), ?_⟩
  ring

theorem x_positive {g : G} (hg : SortedRootGrid g) {i k j l : Fin 3} (hik : i<k) (hjl : j<l) :
    0 < X g i k j l := by
  obtain ⟨hr,h1,_⟩ := mark hg hik hjl
  exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (vpos hg hik))) hr)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr h1.ne))

/-- The same abscissas, grouped instead by row pair, satisfy the other three square tests. -/
theorem strip_cols {g : G} (hg : SortedRootGrid g) {i k : Fin 3} (hik : i<k) :
    IsSquare (X g i k 0 1 * X g i k 1 2 * X g i k 0 2) := by
  simp only [corner_factor hg hik]
  refine ⟨(g i 0*g i 1*g i 2*g k 0*g k 1*g k 2) *
    (factor g i k 0 1*factor g i k 1 2*factor g i k 0 2), ?_⟩
  ring

/-- For positive rationals, equality modulo rational squares. -/
def SameClass (x y : ℚ) : Prop := ∃ q : ℚ, x=y*q^2

private theorem class_of_strip {x y z : ℚ} (hx : 0<x) (hy : 0<y) (h : IsSquare (x*y*z)) :
    SameClass z (x*y) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w/(x*y), ?_⟩
  field_simp
  linarith only [hw]

/-- Four adjacent faces generate the square classes of all nine distinguished abscissas.
The five conclusions specify the class of each nonadjacent face. -/
theorem four_classes {g : G} (hg : SortedRootGrid g) :
    let F := X g
    let a := F 0 1 0 1
    let b := F 0 1 1 2
    let c := F 1 2 0 1
    let d := F 1 2 1 2
    SameClass (F 0 1 0 2) (a*b) ∧ SameClass (F 1 2 0 2) (c*d) ∧
    SameClass (F 0 2 0 1) (a*c) ∧ SameClass (F 0 2 1 2) (b*d) ∧
    SameClass (F 0 2 0 2) ((a*b)*(c*d)) := by
  have along (i k : Fin 3) (hik : i<k) :=
    class_of_strip (x_positive hg hik (by decide : (0 : Fin 3)<1))
      (x_positive hg hik (by decide : (1 : Fin 3)<2)) (strip_cols hg hik)
  have across (j l : Fin 3) (hjl : j<l) :=
    class_of_strip (x_positive hg (by decide : (0 : Fin 3)<1) hjl)
      (x_positive hg (by decide : (1 : Fin 3)<2) hjl) (strip_rows hg j l)
  refine ⟨along 0 1 (by decide), along 1 2 (by decide), across 0 1 (by decide),
    across 1 2 (by decide), ?_⟩
  obtain ⟨u,hu⟩ := along 0 1 (by decide)
  obtain ⟨v,hv⟩ := along 1 2 (by decide)
  obtain ⟨w,hw⟩ := across 0 2 (by decide)
  refine ⟨u*v*w, ?_⟩
  rw [hw,hu,hv]
  ring

/-- Recover the trace of the product ratio from a marked abscissa. -/
def traceFromX (m x : ℚ) := 1+2*m^2/x

private def tr (r : ℚ) := (r+r⁻¹)/2

private theorem trace_formula {m r : ℚ} (hm : 0 < m) (hr : 0 < r) (_h1 : r < 1) :
    traceFromX m (abscissa m r) = tr r := by
  dsimp [traceFromX, abscissa, tr]
  field_simp [sub_ne_zero.mpr _h1.ne]
  ring

private theorem trace_mul {r s : ℚ} (hr : 0<r) (hs : 0<s) :
    (tr r)^2+(tr s)^2+(tr (r*s))^2-2*tr r*tr s*tr (r*s)=1 := by
  dsimp [tr]
  field_simp
  ring

/-- Across a vertical strip, the three distinguished abscissas satisfy a single
rational equation because the two adjacent product ratios multiply to the outer ratio. -/
theorem strip_trace {g : G} (hg : SortedRootGrid g) {j l : Fin 3} (hjl : j<l) :
    let T (i k : Fin 3) := traceFromX (vgap g i k) (X g i k j l)
    (T 0 1)^2+(T 1 2)^2+(T 0 2)^2-2*T 0 1*T 1 2*T 0 2=1 := by
  have f {i k : Fin 3} (hik : i<k) :
      traceFromX (vgap g i k) (X g i k j l) = tr (ratio g i k j l) := by
    obtain ⟨hr,h1,_⟩ := mark hg hik hjl
    exact trace_formula (vpos hg hik) hr h1
  dsimp only
  rw [f (by decide : (0 : Fin 3)<1), f (by decide : (1 : Fin 3)<2), f (by decide : (0 : Fin 3)<2)]
  have eq : ratio g 0 2 j l = ratio g 0 1 j l * ratio g 1 2 j l := by
    dsimp [ratio]
    field_simp [(hg.2.1 1 j).ne', (hg.2.1 1 l).ne', (hg.2.1 2 j).ne', (hg.2.1 2 l).ne']
  rw [eq]
  exact trace_mul (mark hg (by decide) hjl).1 (mark hg (by decide) hjl).1

/-- This rational function of the marked abscissa is independent of which axis is vertical. -/
def axisValue (m x : ℚ) := (3*x+4*m^2)^2/x^3

private theorem invariant_ratio {m u v : ℚ} (hm : 0 < m) (hu : 0 < u) (hv : u < v) :
    axisValue m (abscissa m (u/v)) = (v^3-u^3)^2 / (4*m^2*(u*v)^3) := by
  have vp := hu.trans hv
  dsimp [axisValue,abscissa]
  rw [div_sub_one vp.ne']
  field_simp [sub_ne_zero.mpr hv.ne]
  ring

private theorem invariant_rectangle {a b c d m n L : ℚ}
    (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) (hL : 0 < L)
    (hb : b^3=a^3+n*L) (hc : c^3=a^3+m*L) (hd : d^3=a^3+m*L+n*L) :
    axisValue m (abscissa m (a*b/(c*d))) = (L*(a^3+d^3))^2/(4*(a*b*c*d)^3) := by
  have mono := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  have ab : a < b := mono.lt_iff_lt.mp (by linarith [mul_pos hn hL])
  have ac : a < c := mono.lt_iff_lt.mp (by linarith [mul_pos hm hL])
  have bd : b < d := mono.lt_iff_lt.mp (by linarith [mul_pos hm hL])
  have bp := ha.trans ab
  have cp := ha.trans ac
  have dp := bp.trans bd
  rw [invariant_ratio hm (mul_pos ha bp) ((mul_lt_mul_of_pos_right ac bp).trans
    (mul_lt_mul_of_pos_left bd cp))]
  have diff : (c*d)^3-(a*b)^3=m*L*(a^3+d^3) := by
    rw [mul_pow,mul_pow,hb,hc,hd]
    ring
  rw [diff]
  field_simp

/-- An exact equation coupling the quotients for the reciprocal ratios m/n and n/m.
It applies at every positive rational scale. -/
theorem perpendicular_invariant {a b c d m n L : ℚ}
    (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) (hL : 0 < L)
    (hb : b^3=a^3+n*L) (hc : c^3=a^3+m*L) (hd : d^3=a^3+m*L+n*L) :
    axisValue m (abscissa m (a*b/(c*d))) = axisValue n (abscissa n (a*c/(b*d))) := by
  rw [invariant_rectangle ha hm hn hL hb hc hd,
    invariant_rectangle ha hn hm hL hc hb (by linarith only [hd] : d^3=a^3+n*L+m*L)]
  ring

#print axioms mark
#print axioms corner_factor
#print axioms strip_rows
#print axioms strip_cols
#print axioms four_classes
#print axioms strip_trace
#print axioms perpendicular_invariant

end OMA.SemiMagicCubes.RectangleCompatibility
