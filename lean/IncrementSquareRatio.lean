import Mathlib

/-! Factor pairs for two positive cube differences with square-ratio root increments. -/

namespace OMA.SemiMagicCubes.IncrementSquareRatio

def gap (x h : ℤ) := (x+h)^3 - x^3

/-- The factor-pair search is exact for fixed increments d r² and d s². -/
theorem factor_iff {d r s x y : ℤ} (hd : 0 < d) :
    let U := r*(2*x+d*r^2)
    let V := s*(2*y+d*s^2)
    gap x (d*r^2) = gap y (d*s^2) ↔
      3*(U-V)*(U+V) = d^2*(s^6-r^6) := by
  dsimp only
  let F := 3*(r*(2*x+d*r^2)-s*(2*y+d*s^2))*(r*(2*x+d*r^2)+s*(2*y+d*s^2)) -
    d^2*(s^6-r^6)
  have identity : d*F = 4*(gap x (d*r^2)-gap y (d*s^2)) := by unfold F gap; ring
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at identity
    have hf : F = 0 := (mul_eq_zero.mp identity).resolve_left hd.ne'
    exact sub_eq_zero.mp hf
  · intro he
    have hf : F = 0 := sub_eq_zero.mpr he
    rw [hf, mul_zero] at identity
    linarith only [identity]

/-- A solution supplies a positive ordered factorization, including the linear
reconstruction equations used to recover the two lower roots. -/
theorem factor_pair {d r s x y : ℤ} (hd : 0 < d) (hr : 0 < r) (hrs : r < s)
    (hx : 0 < x) (hy : 0 < y) (same : gap x (d*r^2) = gap y (d*s^2)) :
    ∃ u v : ℤ, 0 < u ∧ u < v ∧ 3*u*v = d^2*(s^6-r^6) ∧
      v+u = 2*r*(2*x+d*r^2) ∧ v-u = 2*s*(2*y+d*s^2) := by
  let U := r*(2*x+d*r^2)
  let V := s*(2*y+d*s^2)
  have hs := hr.trans hrs
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have geq : 3*(U-V)*(U+V) = d^2*(s^6-r^6) := (factor_iff hd).mp same
  have pp : r^6 < s^6 := by gcongr
  have rhs : 0 < d^2*(s^6-r^6) := mul_pos (sq_pos_of_pos hd) (sub_pos.mpr pp)
  have hp : 0 < 3*(U-V) := pos_of_mul_pos_left (geq.symm ▸ rhs) (add_pos hU hV).le
  refine ⟨U-V, U+V, by omega, by omega, geq, ?_, ?_⟩ <;> dsimp [U,V] <;> ring

theorem gap_of_factors {d r s x y u v : ℤ} (hd : 0 < d)
    (factor : 3*u*v = d^2*(s^6-r^6))
    (plus : v+u = 2*r*(2*x+d*r^2)) (minus : v-u = 2*s*(2*y+d*s^2)) :
    gap x (d*r^2) = gap y (d*s^2) := by
  apply (factor_iff hd).mpr
  have hu : r*(2*x+d*r^2)-s*(2*y+d*s^2)=u := by linarith only [plus,minus]
  have hv : r*(2*x+d*r^2)+s*(2*y+d*s^2)=v := by linarith only [plus,minus]
  rw [hu,hv]
  exact factor

/-- A fixed pair of integer increments gives a gap bound independent of both starting roots. -/
theorem gap_bound {d r s x y : ℤ} (hd : 0 < d) (hr : 0 < r) (hrs : r < s)
    (hx : 0 < x) (hy : 0 < y) (same : gap x (d*r^2) = gap y (d*s^2)) :
    let N := d^2*(s^6-r^6)/3
    16*gap x (d*r^2) ≤ 3*d*(N+1)^2+4*(d*r^2)^3 := by
  obtain ⟨u,v,hu,huv,factor,plus,_⟩ := factor_pair hd hr hrs hx hy same
  have Nval : d^2*(s^6-r^6)/3 = u*v := by rw [← factor, mul_assoc, Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]
  dsimp only
  rw [Nval]
  have hsum : v+u ≤ u*v+1 := by nlinarith only [mul_nonneg (show 0 ≤ u-1 by omega) (show 0 ≤ v-1 by omega)]
  have hsquare : (v+u)^2 ≤ (u*v+1)^2 := by
    gcongr
    omega
  have hbound := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ 3*d by omega)
  rw [plus] at hbound
  unfold gap
  linear_combination hbound

/-- Any fixed square ratio of root increments occurs in positive integral rectangles.
The smaller starting root divided by the common scale d can be arbitrarily large. -/
theorem square_ratio_rectangles {r s : ℤ} (hr : 0 < r) (hrs : r < s) (B : ℤ) (hB : 0 ≤ B) :
    ∃ d x y : ℤ, 0 < d ∧ B*d < y ∧ 0 < y ∧ y+d*s^2 < x ∧
      gap x (d*r^2) = gap y (d*s^2) := by
  have hs := hr.trans hrs
  let S := s^3+r^3
  let D := s^3-r^3
  let C := 6*r*s*(r^2+s^2)
  have hS : 0 < S := by dsimp [S]; positivity
  have hD : 0 < D := by dsimp [D]; apply sub_pos.mpr; gcongr
  have hC : 0 < C := by dsimp [C]; positivity
  let W := 1 + D + C + 6*s^3 + 12*s*B
  have hW : 0 < W := by dsimp [W]; positivity
  let d := 12*r*s*W
  let x := s*(3*W^2*S + D - 6*r^3*W)
  let y := r*(3*W^2*S - D - 6*s^3*W)
  have hd : 0 < d := by dsimp [d]; positivity
  have wbig : D + 6*s^3 + 12*s*B < W := by dsimp [W]; linarith only [hC]
  have wC : C < W := by
    dsimp [W]
    linarith only [hD, show 0 ≤ 6*s^3+12*s*B by positivity]
  have w2 : (D+6*s^3+12*s*B)*W < W^2 := by
    simpa only [pow_two] using mul_lt_mul_of_pos_right wbig hW
  have deltale : D ≤ D*W := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ W by omega) hD.le
  have coeff : W^2 ≤ 3*W^2*S := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 3*S by omega) (sq_nonneg W)
    linarith only [h]
  have inner : 12*s*B*W < 3*W^2*S-D-6*s^3*W := by linarith only [w2,deltale,coeff]
  have large : B*d < y := by
    dsimp only [d,y]
    linarith only [mul_lt_mul_of_pos_left inner hr]
  have cross : 1 ≤ 3*(s-r)*S := by
    have : 0 < 3*(s-r)*S := mul_pos (mul_pos (by decide) (sub_pos.mpr hrs)) hS
    omega
  have order : y+d*s^2 < x := by
    have diff : x-(y+d*s^2) = 3*(s-r)*S*W^2 - C*W + (s+r)*D := by
      dsimp only [x,y,d,C]; ring
    have k := mul_le_mul_of_nonneg_right cross (sq_nonneg W)
    have l := mul_lt_mul_of_pos_right wC hW
    have m : 0 < (s+r)*D := mul_pos (add_pos hs hr) hD
    nlinarith only [diff,k,l,m]
  refine ⟨d,x,y,hd,large,(mul_nonneg hB hd.le).trans_lt large,order,?_⟩
  apply (factor_iff hd).mpr
  dsimp only [x,y,d,S,D]
  ring

private theorem noncube_between {a n : ℕ} (lo : a^3 < n) (hi : n < (a+1)^3) :
    ¬ ∃ k : ℕ, n = k^3 := by
  rintro ⟨k, rfl⟩
  rcases le_or_gt k a with h | h
  · have := Nat.pow_le_pow_left h 3
    omega
  · have := Nat.pow_le_pow_left (show a+1 ≤ k from h) 3
    omega

/-- Four explicit ninth entries in the recorded search, with no completeness hypothesis. -/
theorem four_missing_cells : ∀ n ∈ ([17331898827439104, 738171007596105,
    38185395527881792, 12340204266836564] : List ℕ), ¬ ∃ k : ℕ, n = k^3 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact noncube_between (a := 258790) (by decide) (by decide)
  · exact noncube_between (a := 90375) (by decide) (by decide)
  · exact noncube_between (a := 336743) (by decide) (by decide)
  · exact noncube_between (a := 231086) (by decide) (by decide)

#print axioms factor_iff
#print axioms factor_pair
#print axioms gap_of_factors
#print axioms gap_bound
#print axioms square_ratio_rectangles
#print axioms four_missing_cells

end OMA.SemiMagicCubes.IncrementSquareRatio
