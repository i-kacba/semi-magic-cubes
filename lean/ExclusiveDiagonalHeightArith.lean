import Mathlib

/-! # Naive heights of rationals and the tripling bound

`H q = max |num q| (den q)`. Elementary bounds: `H (q + r) ≤ 2 H q H r`, `H (q r) ≤ H q H r`,
`H q⁻¹ ≤ H q`, `H (q²) = (H q)²`.

`triple_height`: if `a/b` is reduced and `q · G(a,b) = F(a,b)` for the tripling forms of
`y² = x³ + 784`,
`F = a⁹ − 96·784·a⁶b³ + 48·784²·a³b⁶ + 64·784³·b⁹` and `G = 9a²b(a³ + 4·784·b³)²`,
then `max(|a|, b)⁹ ≤ C₁ · H q`. The proof uses two explicit cofactor identities
`U F + W G = R₀ b¹⁷` and `U' F + W' G = R₀' a¹⁷` (kernel-checked by `ring`).
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonalHeight

/-- The naive height of a rational. -/
def H (q : ℚ) : ℕ := max q.num.natAbs q.den

theorem one_le_H (q : ℚ) : 1 ≤ H q := le_max_of_le_right q.den_pos

theorem H_frac (n d : ℤ) (hd : d ≠ 0) : H ((n : ℚ) / d) ≤ max n.natAbs d.natAbs := by
  rw [← Rat.divInt_eq_div]
  unfold H
  apply max_le
  · by_cases hn : n = 0
    · simp [hn]
    · exact le_max_of_le_left (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd n hd) hn)
  · have h1 : (Rat.divInt n d).den ∣ d.natAbs := Int.ofNat_dvd_left.mp (Rat.den_dvd n d)
    exact le_max_of_le_right (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) h1)

theorem H_neg (q : ℚ) : H (-q) = H q := by simp [H]

theorem H_add (q r : ℚ) : H (q + r) ≤ 2 * H q * H r := by
  have e : q + r = ((q.num * r.den + r.num * q.den : ℤ) : ℚ) / ((q.den * r.den : ℕ) : ℤ) := by
    have hq := Rat.num_div_den q
    have hr := Rat.num_div_den r
    have dq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have dr : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    conv_lhs => rw [← hq, ← hr]
    push_cast
    field_simp
  rw [e]
  refine (H_frac _ _ (by positivity)).trans (max_le ?_ ?_)
  · have h1 := Int.natAbs_add_le (q.num * r.den) (r.num * q.den)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have a1 : q.num.natAbs ≤ H q := le_max_left _ _
    have a2 : r.den ≤ H r := le_max_right _ _
    have a3 : r.num.natAbs ≤ H r := le_max_left _ _
    have a4 : q.den ≤ H q := le_max_right _ _
    have b1 := Nat.mul_le_mul a1 a2
    have b2 := Nat.mul_le_mul a3 a4
    nlinarith
  · simp only [Int.natAbs_natCast]
    have a2 : r.den ≤ H r := le_max_right _ _
    have a4 : q.den ≤ H q := le_max_right _ _
    have := Nat.mul_le_mul a4 a2
    nlinarith [one_le_H q, one_le_H r]

theorem H_mul (q r : ℚ) : H (q * r) ≤ H q * H r := by
  have e : q * r = ((q.num * r.num : ℤ) : ℚ) / ((q.den * r.den : ℕ) : ℤ) := by
    have hq := Rat.num_div_den q
    have hr := Rat.num_div_den r
    have dq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have dr : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    conv_lhs => rw [← hq, ← hr]
    push_cast
    field_simp
  rw [e]
  refine (H_frac _ _ (by positivity)).trans (max_le ?_ ?_)
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)
  · rw [Int.natAbs_natCast]
    exact Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _)

theorem H_inv (q : ℚ) : H q⁻¹ ≤ H q := by
  by_cases hq : q = 0
  · simp [hq]
  have e : q⁻¹ = ((q.den : ℤ) : ℚ) / (q.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [inv_div]; push_cast; rfl
  rw [e]
  refine (H_frac _ _ (Rat.num_ne_zero.mpr hq)).trans ?_
  rw [Int.natAbs_natCast, max_comm]
  exact le_refl _

theorem H_sub (q r : ℚ) : H (q - r) ≤ 2 * H q * H r := by
  rw [sub_eq_add_neg]; exact (H_add q (-r)).trans (by rw [H_neg])

theorem H_div (q r : ℚ) : H (q / r) ≤ H q * H r := by
  rw [div_eq_mul_inv]; exact (H_mul q r⁻¹).trans (Nat.mul_le_mul_left _ (H_inv r))

theorem H_sq (q : ℚ) : H (q ^ 2) = H q ^ 2 := by
  simp only [H, Rat.num_pow, Rat.den_pow, Int.natAbs_pow]
  rcases le_total q.num.natAbs q.den with h | h
  · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_left h 2)]
  · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_left h 2)]

theorem H_pow (q : ℚ) : ∀ k : ℕ, H (q ^ k) ≤ H q ^ k
  | 0 => by simp [H]
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (H_mul _ _).trans (Nat.mul_le_mul_right _ (H_pow q k))

theorem H_natCast (n : ℕ) (hn : 0 < n) : H (n : ℚ) = n := by
  simp [H]; omega

/- ## Binary forms -/

/-- `form [c₀, …, c_k] a b = Σ cᵢ aⁱ b^(k−i)`. -/
def form : List ℤ → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | c :: cs, a, b => c * b ^ cs.length + a * form cs a b

theorem form_bound (a b m : ℤ) (ha : |a| ≤ m) (hb : |b| ≤ m) :
    ∀ cs : List ℤ, |form cs a b| ≤ (cs.map (fun c => |c|)).sum * m ^ (cs.length - 1)
  | [] => by simp [form]
  | c :: cs => by
    have hm : 0 ≤ m := (abs_nonneg a).trans ha
    have ih := form_bound a b m ha hb cs
    simp only [form, List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
    have hbn : |b ^ cs.length| ≤ m ^ cs.length := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg b) hb _
    have hS : 0 ≤ (cs.map (fun c => |c|)).sum :=
      List.sum_nonneg (fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg y)
    have key : |a * form cs a b| ≤ (cs.map (fun c => |c|)).sum * m ^ cs.length := by
      rcases cs with _ | ⟨d, ds⟩
      · simp [form]
      · rw [abs_mul]
        simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
        calc |a| * |form (d :: ds) a b| ≤ m * ((List.map (fun c => |c|) (d :: ds)).sum * m ^ ds.length) :=
              mul_le_mul ha ih (abs_nonneg _) hm
          _ = _ := by rw [pow_succ]; ring
    calc |c * b ^ cs.length + a * form cs a b|
        ≤ |c * b ^ cs.length| + |a * form cs a b| := abs_add_le _ _
      _ ≤ |c| * m ^ cs.length + (cs.map (fun c => |c|)).sum * m ^ cs.length := by
          rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hbn (abs_nonneg c)) key
      _ = _ := by ring

/- ## The tripling forms -/

def Fab (a b : ℤ) : ℤ := a ^ 9 - 96 * 784 * a ^ 6 * b ^ 3 + 48 * 784 ^ 2 * a ^ 3 * b ^ 6 +
  64 * 784 ^ 3 * b ^ 9

def Gab (a b : ℤ) : ℤ := 9 * a ^ 2 * b * (a ^ 3 + 4 * 784 * b ^ 3) ^ 2

def Ub : List ℤ := [1194891264, 0, 0, 818496, 0, 0, 135, 0, 0]
def Wb : List ℤ := [0, -683497472, 0, 0, 1132096, 0, 0, -15, 0]
def Ua : List ℤ := [0, 0, 2212761600, 0, 0, 1439424, 0, 0, 243]
def Wa : List ℤ := [-771024486400, 0, 0, -747421696, 0, 0, 1872192, 0, 0]

theorem ident_b (a b : ℤ) : form Ub a b * Fab a b + form Wb a b * Gab a b =
    36851616925177872384 * b ^ 17 := by
  simp only [Ub, Wb, form, Fab, Gab, List.length_cons, List.length_nil]
  ring

theorem ident_a (a b : ℤ) : form Ua a b * Fab a b + form Wa a b * Gab a b = 243 * a ^ 17 := by
  simp only [Ua, Wa, form, Fab, Gab, List.length_cons, List.length_nil]
  ring

/-- The constant of the tripling bound. -/
def C₁ : ℤ := 773987981555 * 243 * 36851616925177872384

/-- **Tripling lower bound.** For reduced `a/b` and `q · G(a,b) = F(a,b)`,
`max(|a|, b)⁹ ≤ C₁ · max(|num q|, den q)`. -/
theorem triple_height {a b : ℤ} (hb : 0 < b) (cop : IsCoprime a b) {q : ℚ}
    (hG : Gab a b ≠ 0) (hq : q * Gab a b = Fab a b) :
    max |a| b ^ 9 ≤ C₁ * max |q.num| q.den := by
  -- `q = n/d` reduced: `n G = F d`, hence `G = d k`, `F = n k`
  have h1 : q.num * Gab a b = Fab a b * q.den := by
    have e : (q.num : ℚ) * Gab a b = Fab a b * q.den := by
      rw [← Rat.mul_den_eq_num, ← hq]; ring
    exact_mod_cast e
  have cnd : IsCoprime (q.den : ℤ) q.num :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd, Nat.Coprime] using q.reduced.symm))
  obtain ⟨k, hk⟩ : (q.den : ℤ) ∣ Gab a b :=
    cnd.dvd_of_dvd_mul_right ⟨Fab a b, by linear_combination h1⟩
  have dpos : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  have hF : Fab a b = q.num * k := by
    have : Fab a b * q.den = q.num * k * q.den := by rw [← h1, hk]; ring
    exact mul_right_cancel₀ dpos.ne' this
  have k0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hG hk
  have kF : k ∣ Fab a b := ⟨q.num, by rw [hF]; ring⟩
  have kG : k ∣ Gab a b := ⟨q.den, by rw [hk]; ring⟩
  -- `k ∣ 243 · R₀`
  have dkb : k ∣ 36851616925177872384 * b ^ 17 := by
    rw [← ident_b a b]
    exact dvd_add (dvd_mul_of_dvd_right kF _) (dvd_mul_of_dvd_right kG _)
  have dka : k ∣ 243 * a ^ 17 := by
    rw [← ident_a a b]
    exact dvd_add (dvd_mul_of_dvd_right kF _) (dvd_mul_of_dvd_right kG _)
  obtain ⟨u, v, huv⟩ := (cop.pow (m := 17) (n := 17))
  have dK : k ∣ 243 * 36851616925177872384 := by
    have e : (243 * 36851616925177872384 : ℤ) =
        u * 36851616925177872384 * (243 * a ^ 17) + v * 243 * (36851616925177872384 * b ^ 17) := by
      linear_combination (-(243 * 36851616925177872384 : ℤ)) * huv
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right dka _) (dvd_mul_of_dvd_right dkb _)
  have kle : |k| ≤ 243 * 36851616925177872384 := by
    have := Int.le_of_dvd (by norm_num) ((abs_dvd k _).mpr dK)
    exact this
  -- the height of `q`
  set Hq := max |q.num| (q.den : ℤ) with hHq
  have Hq1 : |q.num| ≤ Hq := le_max_left _ _
  have Hq2 : (q.den : ℤ) ≤ Hq := le_max_right _ _
  have Hq0 : 0 ≤ Hq := (abs_nonneg _).trans Hq1
  have aF : |Fab a b| ≤ Hq * (243 * 36851616925177872384) := by
    rw [hF, abs_mul]; exact mul_le_mul Hq1 kle (abs_nonneg _) Hq0
  have aG : |Gab a b| ≤ Hq * (243 * 36851616925177872384) := by
    rw [hk, abs_mul, abs_of_pos dpos]; exact mul_le_mul Hq2 kle (abs_nonneg _) Hq0
  set m := max |a| b with hm
  have ma : |a| ≤ m := le_max_left _ _
  have mb : |b| ≤ m := by rw [abs_of_pos hb]; exact le_max_right _ _
  have m1 : 1 ≤ m := by rw [hm]; exact le_max_of_le_right hb
  have m8 : 0 < m ^ 8 := by positivity
  -- one identity for each side of `max`
  have key : ∀ (U W : List ℤ) (R0 : ℤ), 1 ≤ R0 →
      (U.map (fun c => |c|)).sum + (W.map (fun c => |c|)).sum ≤ 773987981555 →
      U.length = 9 → W.length = 9 →
      form U a b * Fab a b + form W a b * Gab a b = R0 * m ^ 17 ∨
        form U a b * Fab a b + form W a b * Gab a b = -(R0 * m ^ 17) →
      m ^ 9 ≤ C₁ * Hq := by
    intro U W R0 hR0 hS hU hW hid
    have bU := form_bound a b m ma mb U
    have bW := form_bound a b m ma mb W
    rw [hU] at bU
    rw [hW] at bW
    simp only [show 9 - 1 = 8 from rfl] at bU bW
    have hsum : |form U a b * Fab a b + form W a b * Gab a b| = R0 * m ^ 17 := by
      rcases hid with h | h <;> rw [h] <;> simp [abs_of_nonneg (by positivity : (0 : ℤ) ≤ R0 * m ^ 17)]
    have up : |form U a b * Fab a b + form W a b * Gab a b| ≤
        ((U.map (fun c => |c|)).sum + (W.map (fun c => |c|)).sum) * m ^ 8 *
          (Hq * (243 * 36851616925177872384)) := by
      calc |form U a b * Fab a b + form W a b * Gab a b| ≤ |form U a b| * |Fab a b| + |form W a b| * |Gab a b| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (U.map (fun c => |c|)).sum * m ^ 8 * (Hq * (243 * 36851616925177872384)) +
            (W.map (fun c => |c|)).sum * m ^ 8 * (Hq * (243 * 36851616925177872384)) :=
          add_le_add (mul_le_mul bU aF (abs_nonneg _) ((abs_nonneg _).trans bU))
            (mul_le_mul bW aG (abs_nonneg _) ((abs_nonneg _).trans bW))
        _ = _ := by ring
    rw [hsum] at up
    have hS0 : 0 ≤ (U.map (fun c => |c|)).sum + (W.map (fun c => |c|)).sum := by
      apply add_nonneg <;> exact List.sum_nonneg (fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg y)
    have : m ^ 8 * m ^ 9 ≤ m ^ 8 * (C₁ * Hq) := by
      have e17 : m ^ 8 * m ^ 9 = m ^ 17 := by ring
      rw [e17]
      calc m ^ 17 ≤ R0 * m ^ 17 := le_mul_of_one_le_left (by positivity) hR0
        _ ≤ _ := up
        _ ≤ 773987981555 * m ^ 8 * (Hq * (243 * 36851616925177872384)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hS (by positivity)
        _ = m ^ 8 * (C₁ * Hq) := by rw [C₁]; ring
    exact le_of_mul_le_mul_left this m8
  rcases le_total |a| b with hab | hab
  · have mb' : m = b := max_eq_right hab
    apply key Ub Wb 36851616925177872384 (by norm_num) (by simp [Ub, Wb]) rfl rfl
    left; rw [ident_b, mb']
  · have ma' : m = |a| := max_eq_left hab
    apply key Ua Wa 243 (by norm_num) (by simp [Ua, Wa]) rfl rfl
    rw [ident_a, ma']
    rcases abs_choice a with h | h
    · left; rw [h]
    · right; rw [h]; ring

#print axioms H_add
#print axioms H_mul
#print axioms triple_height

end OMA.SemiMagicCubes.ExclusiveDiagonalHeight
