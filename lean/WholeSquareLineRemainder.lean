import WholeSquareRamifiedCofactorTransverse
import WholeSquareMixedColumnCarrier

/-! The cofactor left after removing a single line, chosen separately for each grid. -/
namespace OMA.SemiMagicCubes.WholeSquareLineRemainder

open ResearchClaims WholeSquareMixedColumnCarrier WholeSquareTwoAgreementResidual
open WholeSquareDoubleLineCofactorAspect WholeSquareRamifiedCofactor

def line (g : Grid ℤ) (rows : Bool) (i : Fin 3) : ℤ :=
  if rows then columnVandermonde (SixGaps.transpose g) i else columnVandermonde g i

def remaining (Q V : ℤ) : ℤ := Q / (Int.gcd Q V : ℤ)

private theorem column_bound {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    0 < columnVandermonde g i ∧ 4 * columnVandermonde g i ≤ (g 2 2)^3 := by
  refine ⟨column_vandermonde_pos hg i, (column_vandermonde_bound hg i).trans ?_⟩
  apply pow_le_pow_left₀
  · exact sub_nonneg.mpr (hg.2.2.2.1 0 (by decide : (0 : Fin 3)<2)).le
  · unfold WholeSquareCoupledSecants.ver
    have e := (hg.2.2.1 2).monotone (show (0 : Fin 3) ≤ 2 by decide)
    linarith only [e,hg.2.1 0 0]

theorem line_bound {g : Grid ℤ} (hg : SortedRootGrid g) (rows : Bool) (i : Fin 3) :
    0 < line g rows i ∧ 4 * line g rows i ≤ (g 2 2)^3 := by
  cases rows
  · exact column_bound hg i
  · exact column_bound (AxialSearch.transpose_grid hg) i

private theorem strip {Z Q V B : ℤ} (zp : 0 < Z) (qp : 0 < Q) (vp : 0 < V)
    (bp : 0 < B) (size : 4*V ≤ Z^3) (low : Z^32 < 2048*B*Q^9) :
    128*Z^5 < B*(remaining Q V)^9 := by
  let G : ℤ := Int.gcd Q V
  let R := remaining Q V
  have gp : 0 < G := by dsimp [G]; exact_mod_cast Int.gcd_pos_of_ne_zero_left V qp.ne'
  have eqn : R*G=Q := Int.ediv_mul_cancel (Int.gcd_dvd_left Q V)
  have rp : 0 < R := pos_of_mul_pos_left (eqn.symm ▸ qp) gp.le
  have bound : 4*G ≤ Z^3 := by
    have gv : G ≤ V := Int.le_of_dvd vp (Int.gcd_dvd_right Q V)
    omega
  apply lt_of_mul_lt_mul_right (a := 2048*Z^27) _ (by positivity)
  calc
    (128*Z^5)*(2048*Z^27) = 4^9*Z^32 := by ring
    _ < 4^9*(2048*B*Q^9) := mul_lt_mul_of_pos_left low (by decide)
    _ = (2048*B*R^9)*(4*G)^9 := by rw [← eqn]; ring
    _ ≤ (2048*B*R^9)*(Z^3)^9 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) bound _) (by positivity)
    _ = _ := by change _ = B*R^9*(2048*Z^27); ring

theorem after_inert_line {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S)
    (rows : Bool) (i : Fin 3) :
    128*(g 2 2)^5 < (remaining (afterInert g S) (line g rows i))^9 := by
  have h := WholeSquareTransverseCofactor.height_lower hg prim hs
  have qp : 0 < afterInert g S := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 9)).lt_iff_lt.mp
    (by simpa using (show 0 < (afterInert g S)^9 by by_contra! hq; nlinarith only [h,hq,pow_pos (hg.2.1 2 2) 32]) : (0:ℤ)^9 < _)
  have sz := line_bound hg rows i
  simpa using strip (hg.2.1 2 2) qp sz.1 (show (0:ℤ)<1 by decide) sz.2 (by simpa using h)

theorem split_line {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S)
    (rows : Bool) (i : Fin 3) :
    128*(g 2 2)^5 < 3^81*(remaining (splitCofactor g S) (line g rows i))^9 := by
  have sz := line_bound hg rows i
  exact strip (hg.2.1 2 2) (split_pos hg S) sz.1 (by decide) sz.2 (transverse_height_split hg prim hs)

theorem sqrt_cutoff {Z R B C : ℤ} (zp : 0 < Z)
    (low : 128*Z^5 < B*R^9) (cap : R^2 ≤ C*Z) : 16384*Z < B^2*C^9 := by
  apply lt_of_mul_lt_mul_right (a := Z^9) _ (pow_nonneg zp.le _)
  calc
    (16384*Z)*Z^9 = (128*Z^5)^2 := by ring
    _ < (B*R^9)^2 := pow_lt_pow_left₀ low (by positivity) (by decide)
    _ = B^2*(R^2)^9 := by ring
    _ ≤ B^2*(C*Z)^9 := mul_le_mul_of_nonneg_left
      ((Odd.strictMono_pow (R := ℤ) (by decide : Odd 9)).monotone cap) (sq_nonneg _)
    _ = _ := by ring

open WholeSquareOuterSpanFloor

private theorem far_column {g : Grid ℤ} (hg : SortedRootGrid g) :
    4*columnVandermonde g 2*(g 2 2)^6 ≤ (verticalSpan g)^3 := by
  let Z := g 2 2
  let a := g 0 2
  let b := g 1 2
  let d := Z-a
  have ap : 0 < a := hg.2.1 0 2
  have zp : 0 < Z := hg.2.1 2 2
  have dp : 0 < d := sub_pos.mpr (hg.2.2.2.1 2 (by decide : (0 : Fin 3)<2))
  have geo : 4*columnVandermonde g 2 ≤ d^3 := by
    change 4*((b-a)*(Z-b)*(Z-a)) ≤ (Z-a)^3
    nlinarith only [mul_nonneg dp.le (sq_nonneg ((b-a)-(Z-b)))]
  have ds : d*Z^2 ≤ verticalSpan g := by
    have eq : verticalSpan g = Z^3-a^3 := by
      unfold verticalSpan Z a
      linarith only [hg.2.2.2.2 2 2]
    rw [eq]
    calc
      _ ≤ d*(Z^2+(Z*a+a^2)) := mul_le_mul_of_nonneg_left (by nlinarith only [mul_pos zp ap, sq_nonneg a]) dp.le
      _ = _ := by dsimp [d]; ring
  calc
    _ ≤ d^3*Z^6 := mul_le_mul_of_nonneg_right geo (pow_nonneg zp.le _)
    _ = (d*Z^2)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ds 3

def thinLine (g : Grid ℤ) : ℤ :=
  if verticalSpan g ≤ horizontalSpan g then line g false 2 else line g true 2

theorem thin_line_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    0 < thinLine g ∧ 4 * thinLine g * (g 2 2)^6 ≤ (minSpan g)^3 := by
  unfold thinLine minSpan
  split_ifs with h
  · rw [min_eq_left h]
    exact ⟨(line_bound hg false 2).1, far_column hg⟩
  · rw [min_eq_right (le_of_not_ge h)]
    exact ⟨(line_bound hg true 2).1, far_column (AxialSearch.transpose_grid hg)⟩

theorem split_thin_line {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S) :
    128*(g 2 2)^86 < 3^81*(remaining (splitCofactor g S) (thinLine g))^9*(minSpan g)^27 := by
  let Q := splitCofactor g S
  let V := thinLine g
  let G : ℤ := Int.gcd Q V
  let R := remaining Q V
  let Z := g 2 2
  let m := minSpan g
  have qp := split_pos hg S
  have zp : 0 < Z := hg.2.1 2 2
  have gp : 0 < G := by dsimp only [G]; exact_mod_cast Int.gcd_pos_of_ne_zero_left V qp.ne'
  have eqn : R*G=Q := Int.ediv_mul_cancel (Int.gcd_dvd_left Q V)
  have rp : 0 < R := pos_of_mul_pos_left (eqn.symm ▸ qp) gp.le
  have sz := thin_line_bound hg
  have gv : G ≤ V := Int.le_of_dvd sz.1 (Int.gcd_dvd_right Q V)
  have size : 4*G*Z^6 ≤ m^3 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left gv (by decide : (0:ℤ) ≤ 4)) (pow_nonneg zp.le _)).trans sz.2
  have low : Z^32 < 2048*3^81*Q^9 := transverse_height_split hg prim hs
  apply lt_of_mul_lt_mul_right (a := (2048:ℤ)) _ (by decide)
  calc
    _ = Z^32*(4^9*Z^54) := by change 128*Z^86*2048 = _; ring
    _ < (2048*3^81*Q^9)*(4^9*Z^54) := mul_lt_mul_of_pos_right low (by positivity)
    _ = (2048*3^81*R^9)*(4*G*Z^6)^9 := by rw [← eqn]; ring
    _ ≤ (2048*3^81*R^9)*(m^3)^9 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) size 9) (by positivity)
    _ = _ := by change _ = (3^81*R^9*m^27)*2048; ring

theorem thin_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) {C : ℤ}
    (cap : (remaining (splitCofactor g S) (thinLine g))^2*(minSpan g)^6 ≤ C*(g 2 2)^19) :
    16384*(g 2 2) < 3^162*C^9 := by
  let Z := g 2 2
  let R := remaining (splitCofactor g S) (thinLine g)
  let m := minSpan g
  have zp : 0 < Z := hg.2.1 2 2
  have low : 128*Z^86 < 3^81*R^9*m^27 := split_thin_line hg prim hs
  apply lt_of_mul_lt_mul_right (a := Z^171) _ (pow_nonneg zp.le _)
  calc
    _ = (128*Z^86)^2 := by change (16384*Z)*Z^171 = _; ring
    _ < (3^81*R^9*m^27)^2 := pow_lt_pow_left₀ low (by positivity) (by decide)
    _ = 3^162*(R^2*m^6)^9 := by ring
    _ ≤ 3^162*(C*Z^19)^9 := mul_le_mul_of_nonneg_left
      ((Odd.strictMono_pow (R := ℤ) (by decide : Odd 9)).monotone cap) (by positivity)
    _ = _ := by ring

#print axioms thin_line_bound
#print axioms split_thin_line
#print axioms thin_cutoff
#print axioms after_inert_line
#print axioms split_line
#print axioms sqrt_cutoff

end OMA.SemiMagicCubes.WholeSquareLineRemainder
