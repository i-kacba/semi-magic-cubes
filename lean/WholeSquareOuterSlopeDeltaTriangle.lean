import WholeSquareOuterSlopeSignedBound

/-! Exact relations among the moving ordinary slope differences. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeDeltaTriangle

open ResearchClaims WholeSquareOuterSlopeCharts WholeSquareOuterSlopeGrid
open WholeSquareOuterSlopeSignedGrid WholeSquareOuterSlopeSignedBound

abbrev I := Fin 3

def commonDen (x y : ℚ) : ℕ := x.den.lcm y.den

def delta (x y : ℚ) : ℤ :=
  |numerator x (commonDen x y)-numerator y (commonDen x y)|

theorem delta_clear (x y : ℚ) :
    (delta x y:ℚ)=(commonDen x y:ℚ)*|x-y| := by
  unfold delta commonDen
  push_cast
  have nn : (0:ℚ) ≤ (x.den.lcm y.den:ℚ) := Nat.cast_nonneg _
  rw [num_eq (Nat.dvd_lcm_left x.den y.den),num_eq (Nat.dvd_lcm_right x.den y.den),
    ←sub_mul,abs_mul,abs_of_nonneg nn]
  exact mul_comm _ _

/-- Every common-denominator difference is a primitive slope determinant
divided by the gcd of the two reduced denominators. -/
theorem delta_gcd (x y : ℚ) :
    (x.den.gcd y.den:ℤ)*delta x y=|x.num*(y.den:ℤ)-y.num*(x.den:ℤ)| := by
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [delta_clear]
  rw [show (x.num:ℚ)=x*x.den by exact x.mul_den_eq_num.symm,
      show (y.num:ℚ)=y*y.den by exact y.mul_den_eq_num.symm]
  have e : (x.den.gcd y.den:ℚ)*(commonDen x y:ℚ)=(x.den:ℚ)*(y.den:ℚ) := by
    exact_mod_cast Nat.gcd_mul_lcm x.den y.den
  rw [←mul_assoc,e]
  rw [show x*(x.den:ℚ)*(y.den:ℚ)-y*(y.den:ℚ)*(x.den:ℚ) =
    (x.den:ℚ)*(y.den:ℚ)*(x-y) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤(x.den:ℚ)*(y.den:ℚ))]

theorem delta_ratio (x y : ℚ) :
    (delta x y:ℚ)/(commonDen x y:ℚ)=|x-y| := by
  have H : (0:ℚ)<commonDen x y := by exact_mod_cast Nat.lcm_pos x.den_pos y.den_pos
  rw [delta_clear,mul_comm,mul_div_cancel_right₀ _ H.ne']

/-- The nonadjacent difference is the sum of the adjacent differences,
each in its canonical common denominator. -/
theorem delta_triangle {x y z : ℚ} (h : x≤y ∧ y≤z ∨ z≤y ∧ y≤x) :
    (delta x y:ℚ)/(commonDen x y:ℚ)+(delta y z:ℚ)/(commonDen y z:ℚ)=
      (delta x z:ℚ)/(commonDen x z:ℚ) := by
  rw [delta_ratio,delta_ratio,delta_ratio]
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr a),abs_of_nonpos (sub_nonpos.mpr b),
      abs_of_nonpos (sub_nonpos.mpr (a.trans b))]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr b),abs_of_nonneg (sub_nonneg.mpr a),
      abs_of_nonneg (sub_nonneg.mpr (a.trans b))]
    ring

private theorem row_window {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) :
    0<rowSlope g i ∧ rowSlope g i<1 := by
  have h : (g i 0:ℚ)<g i 1 := by exact_mod_cast hg.2.2.1 i (by decide : (0:I)<1)
  have k : (g i 1:ℚ)<g i 2 := by exact_mod_cast hg.2.2.1 i (by decide : (1:I)<2)
  have p := sub_pos.mpr (h.trans k)
  unfold rowSlope WholeSquareOuterSlopeDenominators.slope
  exact ⟨div_pos (sub_pos.mpr h) p,(div_lt_one p).mpr (sub_lt_sub_right k _)⟩

private theorem low_sub {x y : ℚ} (h : x<1) (k : y<1) :
    x/(x-1)-y/(y-1)= -(x-y)/((1-x)*(1-y)) := by
  have X : x-1≠0 := sub_ne_zero.mpr h.ne
  have Y : y-1≠0 := sub_ne_zero.mpr k.ne
  have X' : 1-x≠0 := sub_ne_zero.mpr h.ne'
  have Y' : 1-y≠0 := sub_ne_zero.mpr k.ne'
  field_simp [X,Y,X',Y']
  ring

private theorem high_sub {x y : ℚ} (h : x≠0) (k : y≠0) :
    1/x-1/y= -(x-y)/(x*y) := by
  field_simp [h,k]
  ring

def axisSlope (g : Grid ℤ) (j i : I) : ℚ := hSlope g middle (chartAxis j) i
def axisWeight (x : ℚ) (j : I) : ℚ := ![1-x,1,x] j

private theorem move_sub {g : Grid ℤ} (hg : SortedRootGrid g) (j i k : I) :
    axisSlope g j i-axisSlope g j k =
    (if j=1 then 1 else -1)*(rowSlope g i-rowSlope g k)/
      (axisWeight (rowSlope g i) j*axisWeight (rowSlope g k) j) := by
  have wi := row_window hg i
  have wk := row_window hg k
  fin_cases j
  · change hSlope g middle low i-hSlope g middle low k =
      -1*(rowSlope g i-rowSlope g k)/((1-rowSlope g i)*(1-rowSlope g k))
    rw [low_ratio hg,low_ratio hg,middle_apply,middle_apply,neg_one_mul]
    exact low_sub wi.2 wk.2
  · change rowSlope g i-rowSlope g k=1*(rowSlope g i-rowSlope g k)/(1*1)
    ring
  · change hSlope g middle high i-hSlope g middle high k =
      -1*(rowSlope g i-rowSlope g k)/(rowSlope g i*rowSlope g k)
    rw [high_ratio hg,high_ratio hg,middle_apply,middle_apply,neg_one_mul]
    exact high_sub wi.1.ne' wk.1.ne'

private theorem weight_pos {x : ℚ} (hx : 0<x ∧ x<1) (j : I) :
    0<axisWeight x j := by
  fin_cases j
  · exact sub_pos.mpr hx.2
  · exact zero_lt_one
  · exact hx.1

theorem chart_transport {g : Grid ℤ} (hg : SortedRootGrid g) (j i k : I) :
    |axisSlope g j i-axisSlope g j k| *
      (axisWeight (rowSlope g i) j*axisWeight (rowSlope g k) j) =
    |rowSlope g i-rowSlope g k| := by
  have d := mul_pos (weight_pos (row_window hg i) j) (weight_pos (row_window hg k) j)
  rw [move_sub hg,abs_div,abs_of_pos d,div_mul_cancel₀ _ d.ne',abs_mul]
  have one : |(if j=1 then (1:ℚ) else -1)|=1 := by split <;> simp
  rw [one,one_mul]

private theorem oriented_axis {g : Grid ℤ} (hg : SortedRootGrid g) (j : I) :
    StrictMono (axisSlope g j) ∨ StrictAnti (axisSlope g j) := by
  by_cases mid : j=1
  · right
    intro i k lt
    have e := move_sub hg j i k
    subst j
    have p : 0<axisSlope g 1 i-axisSlope g 1 k := by
      rw [e]
      change 0<1*(rowSlope g i-rowSlope g k)/(1*1)
      simpa using sub_pos.mpr (phys_strict hg lt)
    exact sub_pos.mp p
  · left
    intro i k lt
    have p : axisSlope g j i-axisSlope g j k<0 := by
      rw [move_sub hg,if_neg mid,neg_one_mul]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr (phys_strict hg lt)))
        (mul_pos (weight_pos (row_window hg i) j) (weight_pos (row_window hg k) j))
    exact sub_neg.mp p

/-- All three exact horizontal deltas for a fixed choice of signed endpoint
chart satisfy one additive relation after dividing by their clearing denominators. -/
theorem chart_triangle {g : Grid ℤ} (hg : SortedRootGrid g) (j : I) :
    let a (i : I) := (hDelta g (chartAxis i) (chartAxis j):ℚ)/(hDen g (chartAxis i) (chartAxis j):ℚ)
    a 0+a 2=a 1 := by
  intro a
  let s := axisSlope g j
  have h : s 0 ≤ s 1 ∧ s 1 ≤ s 2 ∨ s 2 ≤ s 1 ∧ s 1 ≤ s 0 := by
    rcases oriented_axis hg j with m|m
    · exact Or.inl ⟨m.monotone (by decide),m.monotone (by decide)⟩
    · exact Or.inr ⟨m.antitone (by decide),m.antitone (by decide)⟩
  have p : a 0=|s 1-s 2| := delta_ratio (s 1) (s 2)
  have q : a 2=|s 0-s 1| := delta_ratio (s 0) (s 1)
  have r : a 1=|s 0-s 2| := delta_ratio (s 0) (s 2)
  rw [p,q,r,add_comm]
  simpa only [delta_ratio] using delta_triangle h

#print axioms delta_gcd
#print axioms chart_transport
#print axioms chart_triangle

end OMA.SemiMagicCubes.WholeSquareOuterSlopeDeltaTriangle
