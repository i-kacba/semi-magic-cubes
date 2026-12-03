import WholeSquareProjectiveTransversalGrowth

/-! The two real separations in the ordered chart, with a sharp common
factor from the two additive corner rectangles. -/
namespace OMA.SemiMagicCubes.WholeSquareProjectiveTransversalSeparation

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalPrimitive
open WholeSquareCanonicalAbelianIntegral WholeSquareCanonicalFibres
open WholeSquareProjectiveTransversalFiniteness WholeSquareProjectiveTransversalGrowth

def leftSeparation (g : Grid ℤ) : ℚ := min (g 0 1 : ℚ) (g 1 0 : ℚ) / g 0 0
def rightSeparation (g : Grid ℤ) : ℚ := min (g 1 2 : ℚ) (g 2 1 : ℚ) / g 1 1

/-- On a positive ordered additive rectangle, the larger middle root is
between the last root and its scaled value by the factor cube-root two. -/
theorem rectangle_window {a b c d k p : ℚ} (ap : 0<a) (bp : 0<b)
    (pp : 0<p) (bd : b≤d) (cd : c≤d) (add : a^3+d^3=b^3+c^3)
    (eq : (a*d)*p=k*(b*c)) :
    p≤k*(min b c/a) ∧ (k*(min b c/a))^3<2*p^3 := by
  let l := min b c
  let v := max b c
  let w := k*(l/a)
  have vp : 0<v := bp.trans_le (le_max_left _ _)
  have vl : v≤d := max_le bd cd
  have lv : l*v=b*c := by
    rcases le_total b c with bc|cb
    · simp [l,v,min_eq_left bc,max_eq_right bc]
    · simp [l,v,min_eq_right cb,max_eq_left cb,mul_comm]
  have wa : w*a=k*l := by dsimp [w]; field_simp [ap.ne']
  have ev : p*d=w*v := by
    apply mul_right_cancel₀ ap.ne'
    rw [←lv] at eq
    linear_combination eq - v*wa
  have q : d^3 < 2*v^3 := by
    have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
    have bc := mono.monotone (le_max_left b c)
    have cc := mono.monotone (le_max_right b c)
    linarith only [bc,cc,add,pow_pos ap 3]
  refine ⟨?_,?_⟩
  · apply (mul_le_mul_iff_left₀ vp).mp
    rw [←ev]
    exact mul_le_mul_of_nonneg_left vl pp.le
  · apply (mul_lt_mul_iff_left₀ (pow_pos vp 3)).mp
    calc w^3*v^3 = (w*v)^3 := by ring
      _ = p^3*d^3 := by rw [←ev,mul_pow]
      _ < p^3*(2*v^3) := mul_lt_mul_of_pos_left q (pow_pos pp 3)
      _ = (2*p^3)*v^3 := by ring

/-- Upper and lower comparisons for the actual minimum. The lower comparison
is written cubed so the constant is rational. -/
theorem separation_window {g : Grid ℤ} (hg : SortedRootGrid g) :
    let k : ℚ := score g 1
    let m : ℚ := adjacentMin g
    let sep := min (leftSeparation g) (rightSeparation g)
    m≤k*sep ∧ (k*sep)^3<2*m^3 := by
  dsimp only
  have pos (i j : Fin 3) : (0:ℚ)<g i j := by exact_mod_cast hg.2.1 i j
  have row (i : Fin 3) {j l : Fin 3} (p : j<l) : (g i j:ℚ)≤g i l := by
    exact_mod_cast (hg.2.2.1 i p).le
  have col (j : Fin 3) {i l : Fin 3} (p : i<l) : (g i j:ℚ)≤g l j := by
    exact_mod_cast (hg.2.2.2.1 j p).le
  have kp : (0:ℚ)<score g 1 := by exact_mod_cast score_pos hg 1
  have lp : (0:ℚ)<score g leftSwap := by exact_mod_cast score_pos hg leftSwap
  have rp : (0:ℚ)<score g rightSwap := by exact_mod_cast score_pos hg rightSwap
  obtain ⟨le,re⟩ := ratio_score hg
  have le' := (div_eq_div_iff (mul_pos (pos 0 1) (pos 1 0)).ne' lp.ne').mp le
  have re' := (div_eq_div_iff (mul_pos (pos 1 2) (pos 2 1)).ne' rp.ne').mp re
  obtain ⟨lu,ll⟩ := rectangle_window (pos 0 0) (pos 0 1) lp
    (col 1 (by decide : (0:Fin 3)<1)) (row 1 (by decide : (0:Fin 3)<1))
    (by exact_mod_cast (AxialSearch.rectangle hg 0 1 0 1).trans (add_comm _ _)) le'
  obtain ⟨ru,rl⟩ := rectangle_window (pos 1 1) (pos 1 2) rp
    (col 2 (by decide : (1:Fin 3)<2)) (row 2 (by decide : (1:Fin 3)<2))
    (by exact_mod_cast (AxialSearch.rectangle hg 1 2 1 2).trans (add_comm _ _)) re'
  have mc : (adjacentMin g:ℚ)=min (score g leftSwap:ℚ) (score g rightSwap:ℚ) := by
    unfold adjacentMin
    exact Nat.cast_min _ _
  rw [mc,mul_min_of_nonneg _ _ kp.le]
  constructor
  · exact min_le_min lu ru
  · have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
    rcases le_total (score g leftSwap:ℚ) (score g rightSwap:ℚ) with pq|qp
    · rw [min_eq_left pq]
      exact (mono.monotone (min_le_left _ _)).trans_lt ll
    · rw [min_eq_right qp]
      exact (mono.monotone (min_le_right _ _)).trans_lt rl

theorem finite_bounded_identity_one_separation (curves : FibreFinite)
    (abelian : AbelianIntegralFiniteness) (K C : ℕ) :
    {g ∈ candidates | score g 1≤K ∧ min (leftSeparation g) (rightSeparation g)≤(C:ℚ)}.Finite := by
  apply (finite_bounded_projective_nonidentity curves abelian ((K*C:ℕ):ℤ)).subset
  rintro g ⟨hg,hk,hsep⟩
  obtain ⟨_,_,σ,hn,hs⟩ := adjacent_minimum hg.1
  have pos (i j : Fin 3) : (0:ℚ)≤g i j := by exact_mod_cast (hg.1.2.1 i j).le
  have sp : 0 ≤ min (leftSeparation g) (rightSeparation g) := by
    unfold leftSeparation rightSeparation
    exact le_min (div_nonneg (le_min (pos 0 1) (pos 1 0)) (pos 0 0))
      (div_nonneg (le_min (pos 1 2) (pos 2 1)) (pos 1 1))
  have cap : (adjacentMin g:ℚ)≤(K:ℚ)*C :=
    (separation_window hg.1).1.trans (mul_le_mul (by exact_mod_cast hk) hsep sp (by positivity))
  rw [hs] at cap
  refine ⟨hg,σ,hn,?_⟩
  rw [←score_eq hg.1]
  exact_mod_cast cap

#print axioms AxialSearch.rectangle
#print axioms rectangle_window
#print axioms separation_window
#print axioms finite_bounded_identity_one_separation
end OMA.SemiMagicCubes.WholeSquareProjectiveTransversalSeparation
