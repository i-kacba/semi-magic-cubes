import WitnessTripleContact

/-! Primitive content and labelled height counting for marked additive cube tables. -/
namespace OMA.WholeSquareRarityScaleCount

def content : List ℕ → ℕ
  | [] => 0
  | x :: r => x.gcd (content r)

def scale (d : ℕ) (r : List ℕ) : List ℕ := r.map (d * ·)

theorem dvd_content {d : ℕ} {r : List ℕ} : d ∣ content r ↔ ∀ x ∈ r, d ∣ x := by
  induction r with
  | nil => simp [content]
  | cons x r h => simp [content, Nat.dvd_gcd_iff, h]

theorem content_scale (d : ℕ) (r : List ℕ) : content (scale d r) = d * content r := by
  induction r with
  | nil => simp [content, scale]
  | cons x r h =>
    change (d*x).gcd (content (scale d r)) = d * x.gcd (content r)
    rw [h, Nat.gcd_mul_left]

theorem unique_normalization {r : List ℕ} {x : ℕ} (hm : x ∈ r) (hx : 0 < x) :
    ∃! q : ℕ × List ℕ, 0 < q.1 ∧ content q.2 = 1 ∧ scale q.1 q.2 = r := by
  let d := content r
  have dd : ∀ a ∈ r, d ∣ a := dvd_content.mp dvd_rfl
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (dd x hm) hx
  let s := r.map (· / d)
  have hs : scale d s = r := by
    simp only [scale, s, List.map_map, Function.comp_def]
    have h : (r.map (fun a => d * (a / d))) = r.map id := by
      apply List.map_congr_left
      intro a ha
      exact Nat.mul_comm _ _ |>.trans (Nat.div_mul_cancel (dd a ha))
    simpa using h
  have hc : content s = 1 := by
    have h := (content_scale d s).symm.trans (congrArg content hs)
    exact Nat.eq_of_mul_eq_mul_left hd (h.trans (Nat.mul_one d).symm)
  refine ⟨(d,s), ⟨hd,hc,hs⟩, ?_⟩
  rintro ⟨e,t⟩ ⟨he,hp,ht⟩
  have hde : e = d := by
    have h := (content_scale e t).symm.trans (congrArg content ht)
    simpa only [hp, Nat.mul_one] using h
  subst e
  congr 1
  simp [s, ← ht, scale, List.map_map, Function.comp_def, Nat.mul_div_cancel_left _ hd]

theorem completion_content {r : List ℕ} {x y z w : ℕ}
    (hx : x ∈ r) (hy : y ∈ r) (hz : z ∈ r)
    (h : w^3 + z^3 = x^3 + y^3) : content (w :: r) = content r := by
  let d := content r
  have hd : ∀ a ∈ r, d ∣ a := dvd_content.mp dvd_rfl
  have hc : d^3 ∣ w^3 := by
    have he : w^3 = x^3 + y^3 - z^3 := by omega
    rw [he]
    refine Nat.dvd_sub (dvd_add ((Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).2 (hd x hx))
      ((Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).2 (hd y hy))) ?_
    exact (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).2 (hd z hz)
  exact Nat.gcd_eq_right ((Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).1 hc)

theorem balance_scaled_iff {d : ℕ} (hd : 0 < d) (x y z w : ℕ) :
    (d*w)^3 + (d*z)^3 = (d*x)^3 + (d*y)^3 ↔ w^3 + z^3 = x^3 + y^3 := by
  simp only [mul_pow, ← mul_add]
  exact ⟨Nat.eq_of_mul_eq_mul_left (pow_pos hd 3), congrArg (d^3 * ·)⟩

theorem ratio_scale {d : ℚ} (hd : d ≠ 0) (a x y z : ℚ) :
    ((d*x)^3 + (d*y)^3 - (d*z)^3) / (d*a)^3 = (x^3+y^3-z^3) / a^3 := by
  by_cases ha : a = 0
  · simp [ha]
  · field_simp [hd, ha]

def height : List ℕ → ℕ
  | [] => 0
  | x :: r => max x (height r)

theorem le_height {x : ℕ} {r : List ℕ} (h : x ∈ r) : x ≤ height r := by
  induction r with
  | nil => simp at h
  | cons y r ih =>
    rcases List.mem_cons.mp h with e|hr
    · subst y; exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

theorem height_scale (d : ℕ) (r : List ℕ) : height (scale d r) = d * height r := by
  induction r with
  | nil => simp [height, scale]
  | cons x r ih =>
    change max (d*x) (height (scale d r)) = d * max x (height r)
    rw [ih]
    rcases le_total x (height r) with h|h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left d h)]
    · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left d h)]

theorem completion_height {r : List ℕ} {x y z w : ℕ}
    (hx : x ∈ r) (hy : y ∈ r) (hz : 0 < z)
    (h : w^3 + z^3 = x^3 + y^3) : w^3 < 2 * height r ^ 3 := by
  have hx' := Nat.pow_le_pow_left (le_height hx) 3
  have hy' := Nat.pow_le_pow_left (le_height hy) 3
  have hz' : 0 < z^3 := pow_pos hz 3
  omega

def dilations (B h : ℕ) : Finset ℕ := (Finset.Icc 1 B).filter (fun d => d*h ≤ B)

theorem dilation_interval {B h : ℕ} (hp : 0 < h) : dilations B h = Finset.Icc 1 (B/h) := by
  ext d
  simp only [dilations, Finset.mem_filter, Finset.mem_Icc]
  rw [← Nat.le_div_iff_mul_le hp]
  have hB := Nat.div_le_self B h
  omega

theorem height_convolution {σ : Type*} (S : Finset σ) (h : σ → ℕ)
    (hp : ∀ s ∈ S, 0 < h s) (B : ℕ) :
    (S.sigma fun s => dilations B (h s)).card = ∑ s ∈ S, B / h s := by
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro s hs
  rw [dilation_interval (hp s hs)]
  simp

theorem dyadic_floor {B h : ℕ} (hp : 0 < h) :
    (2*B)/h = 2*(B/h) + (2*(B%h))/h := by
  have he : 2*B = 2*(B%h) + h*(2*(B/h)) := by
    have hh := Nat.mod_add_div B h
    linear_combination 2 * hh.symm
  rw [he, Nat.add_mul_div_left _ _ hp, Nat.add_comm]

theorem dyadic_indicator {B h : ℕ} (hp : 0 < h) :
    (2*B)/h - 2*(B/h) = if h ≤ 2*(B%h) then 1 else 0 := by
  rw [dyadic_floor hp, Nat.add_sub_cancel_left]
  split_ifs with hle
  · apply Nat.le_antisymm
    · have hlt : 2*(B%h) < 2*h := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hp) (by decide)
      have hq : (2*(B%h))/h < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
      omega
    · exact (Nat.le_div_iff_mul_le hp).2 (by simpa using hle)
  · exact Nat.div_eq_of_lt (by omega)

/-- Real intervals on which the dyadic floor kernel is one for a ray in the window. -/
theorem lower_capture {z t : ℝ} (hz : 1/2 ≤ z ∧ z ≤ 4/5) (ht : 1 ≤ t ∧ t < 5/4) :
    1/2 ≤ z*t ∧ z*t < 1 := by
  constructor
  · calc
      _ ≤ z := hz.1
      _ ≤ z*t := by simpa using mul_le_mul_of_nonneg_left ht.1 (by linarith : 0 ≤ z)
  · calc
      _ ≤ (4/5)*t := mul_le_mul_of_nonneg_right hz.2 (by linarith)
      _ < 1 := by linarith

theorem upper_capture {z t : ℝ} (hz : 4/5 ≤ z ∧ z ≤ 1) (ht : 15/8 ≤ t ∧ t < 2) :
    3/2 ≤ z*t ∧ z*t < 2 := by
  constructor
  · calc
      _ = (4/5)*(15/8) := by norm_num
      _ ≤ (4/5)*t := mul_le_mul_of_nonneg_left ht.1 (by norm_num)
      _ ≤ z*t := mul_le_mul_of_nonneg_right hz.1 (by linarith)
  · calc
      _ ≤ 1*t := mul_le_mul_of_nonneg_right hz.2 (by linarith)
      _ < 2 := by simpa using ht.2

open OMA.WitnessTripleContact

def eulerMarks (t : ℚ) : List ℚ := [aF t, cF t, sF t, dF t, bF t, s2F t, uF t, u2F t]

theorem euler_sorted_at_one : (eulerMarks 1).Nodup ∧
    0 < aF 1 ∧ aF 1 < cF 1 ∧ cF 1 < sF 1 ∧ dF 1 < bF 1 ∧ bF 1 < s2F 1 ∧
    uF 1 < u2F 1 ∧ aF 1 < dF 1 ∧ dF 1 < uF 1 ∧ cF 1 < bF 1 ∧ bF 1 < u2F 1 ∧
    sF 1 < s2F 1 := by decide +kernel

theorem euler_quadratics (t : ℚ) : (eulerMarks t).map (2368 * ·) =
    [-21904+69856*t-21904*t^2, -20535+88578*t+45177*t^2,
      118809+42402*t-20535*t^2, 10767+105006*t-12321*t^2,
      14578+75332*t+46546*t^2, 119086+40700*t-2738*t^2,
      -12321-26418*t+220335*t^2, -2738-23236*t+221038*t^2] := by
  simp [eulerMarks, aF, bF, cF, dF, sF, s2F, uF, u2F]
  ring_nf
  simp

theorem euler_ratio_nonconstant : aF 0 * bF 1 ≠ aF 1 * bF 0 := by
  norm_num [aF, bF]

#print axioms unique_normalization
#print axioms completion_content
#print axioms balance_scaled_iff
#print axioms ratio_scale
#print axioms height_scale
#print axioms completion_height
#print axioms height_convolution
#print axioms dyadic_indicator
#print axioms lower_capture
#print axioms upper_capture
#print axioms euler_sorted_at_one
#print axioms euler_quadratics
#print axioms euler_ratio_nonconstant

end OMA.WholeSquareRarityScaleCount
