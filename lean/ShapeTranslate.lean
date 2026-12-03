import RectangleQuotient

/-! Common translation and lifting conditions for prescribed rational cube offsets. -/

namespace OMA.SemiMagicCubes.ShapeTranslate

open RectangleQuotient

/-- All offsets use the same positive base and the same positive scale. -/
def Realizable (D : Set ℚ) : Prop :=
  ∃ base L : ℚ, 0 < base ∧ 0 < L ∧ ∀ d ∈ D, ∃ y : ℚ, 0 < y ∧ y^3 = base + L*d

/-- Divide every root by the root at offset zero. The normalized base is one. -/
theorem realizable_iff {D : Set ℚ} (h0 : 0 ∈ D) :
    Realizable D ↔ ∃ t : ℚ, 0 < t ∧ ∀ d ∈ D, ∃ y : ℚ, 0 < y ∧ y^3 = (t+d)/t := by
  constructor
  · rintro ⟨base, L, hb, hL, h⟩
    obtain ⟨a, ha, he⟩ := h 0 h0
    simp only [mul_zero, add_zero] at he
    refine ⟨base/L, div_pos hb hL, ?_⟩
    intro d hd
    obtain ⟨y, hy, ey⟩ := h d hd
    refine ⟨y/a, div_pos hy ha, ?_⟩
    rw [div_pow, ey, he]
    field_simp
  · rintro ⟨t, ht, h⟩
    refine ⟨1, 1/t, zero_lt_one, by positivity, ?_⟩
    intro d hd
    obtain ⟨y, hy, ey⟩ := h d hd
    refine ⟨y, hy, ?_⟩
    rw [ey]
    field_simp

/-- A necessary square condition for the abscissa supplied by a rectangle. -/
theorem abscissa_square {m r : ℚ} (hr : r ≠ 1) : IsSquare (abscissa m r + m^2) := by
  refine ⟨m*(r+1)/(r-1), ?_⟩
  unfold abscissa
  field_simp [sub_ne_zero.mpr hr]
  ring

/-- Inverting the abscissa on the positive branch amounts to one square test. -/
theorem marked_abscissa_iff {m x : ℚ} (hm : 0 < m) (hx : 0 < x) :
    (∃ r : ℚ, 0 < r ∧ r < 1 ∧ x = abscissa m r) ↔ IsSquare (x + m^2) := by
  constructor
  · rintro ⟨r, _, hr, rfl⟩
    exact abscissa_square hr.ne
  · rintro ⟨q, hq⟩
    let s := |q|
    have hs : s^2 = x + m^2 := by dsimp [s]; rw [sq_abs, pow_two, ← hq]
    have hsm : m < s := (sq_lt_sq₀ hm.le (abs_nonneg q)).mp (by linarith only [hs, hx])
    have hp : 0 < s+m := by linarith
    refine ⟨(s-m)/(s+m), div_pos (sub_pos.mpr hsm) hp, (div_lt_one hp).mpr (by linarith), ?_⟩
    unfold abscissa
    rw [div_sub_one hp.ne', show s-m-(s+m) = -(2*m) by ring,
      show x = (s-m)*(s+m) by nlinarith only [hs]]
    field_simp
    ring

/-- Candidate normalized lower corner t = a³/L for a specified abscissa. -/
def CompatibleBase (m n x t : ℚ) : Prop :=
  0 < t ∧ ∃ r : ℚ, 0 < r ∧ r < 1 ∧ x = abscissa m r ∧
    r^3*(t+m)*(t+m+n) = t*(t+n)

theorem rectangle_base {a b c d m n L : ℚ}
    (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) (hL : 0 < L)
    (hb : b^3 = a^3+n*L) (hc : c^3 = a^3+m*L) (hd : d^3 = a^3+m*L+n*L) :
    CompatibleBase m n (abscissa m (a*b/(c*d))) (a^3/L) := by
  have mark := rectangle_mark ha hm hn hL hb hc hd
  refine ⟨by positivity, _, mark.1, mark.2.1, rfl, ?_⟩
  rw [div_pow, mul_pow, mul_pow, hb, hc, hd]
  have hc' : a^3+m*L ≠ 0 := by positivity
  have hd' : a^3+m*L+n*L ≠ 0 := by positivity
  field_simp

theorem base_unique {m n x t u : ℚ} (hm : 0 < m) (hn : 0 < n)
    (ht : CompatibleBase m n x t) (hu : CompatibleBase m n x u) : t = u := by
  obtain ⟨ht, r, hr, hr1, hx, et⟩ := ht
  obtain ⟨hu, s, hs, hs1, hx', eu⟩ := hu
  have ex := hx.symm.trans hx'
  unfold abscissa at ex
  field_simp [sub_ne_zero.mpr hr1.ne, sub_ne_zero.mpr hs1.ne] at ex
  have e : (r-s)*(1-r*s)=0 := by linear_combination ex
  have hp : 0 < 1-r*s := by
    linarith [mul_lt_mul_of_pos_left hs1 hr]
  have rs : r = s := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hp.ne')
  subst s
  have q : (t-u)*(m*(2*t*u+(m+n)*(t+u+n))) = 0 := by
    linear_combination (t+m)*(t+m+n)*eu - (u+m)*(u+m+n)*et
  exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_right (by positivity))

/-- An elliptic point passing the square test determines precisely one positive
candidate base. Its three individual shifted ratios still have to be cubes. -/
theorem base_of_point {m n x y : ℚ} (hm : 0 < m) (hn : 0 < n) (hx : 0 < x)
    (hy : y^2 = x^3+(3*n*x+4*n*m^2)^2) (hs : IsSquare (x+m^2)) :
    ∃! t : ℚ, CompatibleBase m n x t := by
  obtain ⟨r, hr, hr1, he⟩ := (marked_abscissa_iff hm hx).mpr hs
  let e := 1-r^3
  let B := n-(2*m+n)*r^3
  let W := (r-1)^3*y/(4*m^2)
  have ep : 0 < e := sub_pos.mpr (by simpa using
    (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3) hr1))
  have disc : W^2 = B^2+4*e*r^3*m*(m+n) := by
    rw [he] at hy
    dsimp [abscissa] at hy
    field_simp [sub_ne_zero.mpr hr1.ne] at hy
    dsimp [W,B,e]
    field_simp
    linear_combination hy
  have lt : |B| < |W| := (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by
    rw [sq_abs, sq_abs, disc]
    have : 0 < 4*e*r^3*m*(m+n) := by positivity
    linarith)
  have pos := (le_abs_self B).trans_lt lt
  let t := (|W|-B)/(2*e)
  have et : e*t^2+B*t-r^3*m*(m+n) = 0 := by
    have hW : |W|^2 = B^2+4*e*r^3*m*(m+n) := by rw [sq_abs, disc]
    dsimp [t]
    field_simp
    linear_combination hW
  have ht : CompatibleBase m n x t := by
    refine ⟨div_pos (sub_pos.mpr pos) (by positivity), r, hr, hr1, he, ?_⟩
    dsimp [e,B] at et
    linear_combination -et
  exact ⟨t, ht, fun _ hu => base_unique hm hn hu ht⟩

/-- Convert a rectangle's reduced gap units and lower-corner offset back to the
common grid base. Every rectangle of a realization recovers the same base/L. -/
theorem recover_grid_base {a b c d m n L k offset base t : ℚ}
    (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) (hL : 0 < L) (hk : 0 < k)
    (ha' : a^3 = base+L*offset)
    (hb : b^3 = a^3+n*(k*L)) (hc : c^3 = a^3+m*(k*L))
    (hd : d^3 = a^3+m*(k*L)+n*(k*L))
    (ht : CompatibleBase m n (abscissa m (a*b/(c*d))) t) :
    k*t-offset = base/L := by
  have h := rectangle_base ha hm hn (mul_pos hk hL) hb hc hd
  rw [base_unique hm hn ht h, ha']
  field_simp
  ring

def secondOffsets : Set ℚ := {0, 3, 231, 60, 63, 291, 130, 133, 361}

theorem second_iff : Realizable secondOffsets ↔
    ∃ t : ℚ, 0 < t ∧ ∀ d ∈ secondOffsets, ∃ y : ℚ, 0 < y ∧ y^3 = (t+d)/t :=
  realizable_iff (by simp [secondOffsets])

/-- A realizing rectangle on the offsets 3, 63, 231 and 291, read after transposition. -/
theorem second_reciprocal (h : Realizable secondOffsets) : PositivePoint 19 5 := by
  obtain ⟨base, L, _, hL, h⟩ := h
  obtain ⟨a, ha, ea⟩ := h 3 (by norm_num [secondOffsets])
  obtain ⟨b, _, eb⟩ := h 63 (by norm_num [secondOffsets])
  obtain ⟨c, _, ec⟩ := h 231 (by norm_num [secondOffsets])
  obtain ⟨d, _, ed⟩ := h 291 (by norm_num [secondOffsets])
  apply rectangle_point (a := a) (b := b) (c := c) (d := d) (L := 12*L)
    ha (by norm_num) (by norm_num) (by positivity) <;> linarith

def firstOffsets : Set ℚ := {0, 1, 14, 45, 46, 59, 105, 106, 119}

theorem first_reciprocal (h : Realizable firstOffsets) : PositivePoint 1 45 := by
  obtain ⟨base, L, _, hL, h⟩ := h
  obtain ⟨a, ha, ea⟩ := h 0 (by norm_num [firstOffsets])
  obtain ⟨b, _, eb⟩ := h 45 (by norm_num [firstOffsets])
  obtain ⟨c, _, ec⟩ := h 1 (by norm_num [firstOffsets])
  obtain ⟨d, _, ed⟩ := h 46 (by norm_num [firstOffsets])
  apply rectangle_point (a := a) (b := b) (c := c) (d := d) (L := L)
    ha (by norm_num) (by norm_num) hL <;> linarith

/-- In the first table, the point at ratio 15/2 and X=1800 passes the square
test. Its unique positive candidate base gives a noncube ratio at offset two. -/
theorem first_last_base (t : ℚ) (h : CompatibleBase 15 2 1800 t) :
    t = 51/7 ∧ ¬ ∃ y : ℚ, y^3 = (t+2)/t := by
  have h0 : CompatibleBase 15 2 1800 (51/7) := by
    refine ⟨by norm_num, 1/2, by norm_num, by norm_num, ?_, ?_⟩ <;> norm_num [abscissa]
  obtain rfl := base_unique (by norm_num) (by norm_num) h h0
  refine ⟨rfl, ?_⟩
  rintro ⟨y, hy⟩
  have hd : y.den^3 = 51 := by
    let q : ℚ := ⟨65, 51, by decide, by decide⟩
    have eq : ((51/7+2)/(51/7) : ℚ) = q := by
      calc
        _ = (q.num : ℚ)/q.den := by norm_num [q]
        _ = q := Rat.num_div_den q
    rw [← Rat.den_pow, hy, eq]
  by_cases le : y.den ≤ 3
  · have := Nat.pow_le_pow_left le 3
    omega
  · have := Nat.pow_le_pow_left (show 4 ≤ y.den by omega) 3
    omega

/-- The numerators of the nine reduced vertical-to-horizontal ratios, paired with
the proposed abscissas in row-major order. -/
def secondPoints : List (ℚ × ℚ) :=
  [(20,120),(5,7980),(20,960),(70,1960),(35,11172),(10,2200),
   (130,6760),(65,14725),(130,270400)]

theorem second_points_fail {m x : ℚ} (h : (m,x) ∈ secondPoints) :
    ¬ IsSquare (x + m^2) := by
  simp [secondPoints] at h
  rcases h with h | h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl, rfl⟩ <;> norm_num

theorem second_points_do_not_lift {m x : ℚ} (h : (m,x) ∈ secondPoints)
    {r : ℚ} (hr : r < 1) : x ≠ abscissa m r := by
  rintro rfl
  exact second_points_fail h (abscissa_square hr.ne)

/-- Every listed point from the first table fails at or before the first
individual cube test. The gap units are the ones used for that point. -/
def firstPoints : List (ℚ × ℚ × ℚ) :=
  [(45,1,675),(45,13,1404),(45,14,8100),(60,1,360),(60,13,3600),
   (30,7,1800),(105,1,1260),(105,13,441000),(15,2,1800)]

theorem first_points_do_not_lift {m n x t : ℚ} (h : (m,n,x) ∈ firstPoints)
    (ht : CompatibleBase m n x t) : ¬ ∃ y : ℚ, y^3 = (t+n)/t := by
  obtain ⟨r,_,hr,hx,_⟩ := ht.2
  have sq : IsSquare (x+m^2) := hx ▸ abscissa_square hr.ne
  simp [firstPoints] at h
  rcases h with h | h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl,rfl,rfl⟩ <;> first | exact (first_last_base t ht).2 | norm_num at sq

#print axioms realizable_iff
#print axioms abscissa_square
#print axioms marked_abscissa_iff
#print axioms rectangle_base
#print axioms base_unique
#print axioms base_of_point
#print axioms recover_grid_base
#print axioms second_iff
#print axioms second_reciprocal
#print axioms first_reciprocal
#print axioms first_last_base
#print axioms second_points_fail
#print axioms second_points_do_not_lift
#print axioms first_points_do_not_lift

end OMA.SemiMagicCubes.ShapeTranslate
