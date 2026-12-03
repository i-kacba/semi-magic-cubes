import ExclusiveDiagonalHeightArith

/-! # The tripling height bound on `y² = x³ + 246615616`

Reuses the naive height `H` and the binary-form bound `form_bound` of
`ExclusiveDiagonalHeightArith`.

* `triple_height_of`: the tripling lower bound for any pair of binary forms `F, G` with cofactor
  identities `U F + W G = R_b b¹⁷` and `U' F + W' G = R_a a¹⁷`. For reduced `a/b` and
  `q · G(a,b) = F(a,b)` it gives `max(|a|, b)⁹ ≤ S · R_a R_b · max(|num q|, den q)`, where `S`
  bounds the coefficient sums.
* `triple_height3`: the instance for the tripling forms of `y² = x³ + D` with `D = 246615616`.
  These are `F = a⁹ − 96D a⁶b³ + 48D² a³b⁶ + 64D³ b⁹` and `G = 9a²b(a³ + 4D b³)²`. The
  identities are weighted-homogeneous (`a` of weight 1, `D` of weight 3), so the cofactors of the
  784 case scale by powers of `D`: `R_b = 124416 D⁵`, `R_a = 243`. `ring` checks them.
-/

namespace OMA.SemiMagicCubes.ExclusiveDiagonal3926HeightArith

open ExclusiveDiagonalHeight (H form form_bound)

/-- **Tripling lower bound from cofactor identities.** -/
theorem triple_height_of {F G : ℤ → ℤ → ℤ} {Ub Wb Ua Wa : List ℤ} {Rb Ra S : ℤ}
    (hRb : 1 ≤ Rb) (hRa : 1 ≤ Ra)
    (hSb : (Ub.map (fun c => |c|)).sum + (Wb.map (fun c => |c|)).sum ≤ S)
    (hSa : (Ua.map (fun c => |c|)).sum + (Wa.map (fun c => |c|)).sum ≤ S)
    (lUb : Ub.length = 9) (lWb : Wb.length = 9) (lUa : Ua.length = 9) (lWa : Wa.length = 9)
    (idb : ∀ a b, form Ub a b * F a b + form Wb a b * G a b = Rb * b ^ 17)
    (ida : ∀ a b, form Ua a b * F a b + form Wa a b * G a b = Ra * a ^ 17)
    {a b : ℤ} (hb : 0 < b) (cop : IsCoprime a b) {q : ℚ}
    (hq : q * G a b = F a b) :
    max |a| b ^ 9 ≤ S * (Ra * Rb) * max |q.num| q.den := by
  -- `q = n/d` reduced: `n G = F d`, hence `G = d k`, `F = n k`
  have h1 : q.num * G a b = F a b * q.den := by
    have e : (q.num : ℚ) * G a b = F a b * q.den := by
      rw [← Rat.mul_den_eq_num, ← hq]; ring
    exact_mod_cast e
  have cnd : IsCoprime (q.den : ℤ) q.num :=
    (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd, Nat.Coprime] using q.reduced.symm))
  obtain ⟨k, hk⟩ : (q.den : ℤ) ∣ G a b :=
    cnd.dvd_of_dvd_mul_right ⟨F a b, by linear_combination h1⟩
  have dpos : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  have hF : F a b = q.num * k := by
    have : F a b * q.den = q.num * k * q.den := by rw [← h1, hk]; ring
    exact mul_right_cancel₀ dpos.ne' this
  have kF : k ∣ F a b := ⟨q.num, by rw [hF]; ring⟩
  have kG : k ∣ G a b := ⟨q.den, by rw [hk]; ring⟩
  -- `k ∣ R_a R_b`
  have dkb : k ∣ Rb * b ^ 17 := by
    rw [← idb a b]
    exact dvd_add (dvd_mul_of_dvd_right kF _) (dvd_mul_of_dvd_right kG _)
  have dka : k ∣ Ra * a ^ 17 := by
    rw [← ida a b]
    exact dvd_add (dvd_mul_of_dvd_right kF _) (dvd_mul_of_dvd_right kG _)
  obtain ⟨u, v, huv⟩ := (cop.pow (m := 17) (n := 17))
  have dK : k ∣ Ra * Rb := by
    have e : Ra * Rb = u * Rb * (Ra * a ^ 17) + v * Ra * (Rb * b ^ 17) := by
      linear_combination (-(Ra * Rb)) * huv
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right dka _) (dvd_mul_of_dvd_right dkb _)
  have K0 : 0 < Ra * Rb := mul_pos (by linarith) (by linarith)
  have kle : |k| ≤ Ra * Rb := Int.le_of_dvd K0 ((abs_dvd k _).mpr dK)
  -- the height of `q`
  set Hq := max |q.num| (q.den : ℤ) with hHq
  have Hq1 : |q.num| ≤ Hq := le_max_left _ _
  have Hq2 : (q.den : ℤ) ≤ Hq := le_max_right _ _
  have Hq0 : 0 ≤ Hq := (abs_nonneg _).trans Hq1
  have aF : |F a b| ≤ Hq * (Ra * Rb) := by
    rw [hF, abs_mul]; exact mul_le_mul Hq1 kle (abs_nonneg _) Hq0
  have aG : |G a b| ≤ Hq * (Ra * Rb) := by
    rw [hk, abs_mul, abs_of_pos dpos]; exact mul_le_mul Hq2 kle (abs_nonneg _) Hq0
  set m := max |a| b with hm
  have ma : |a| ≤ m := le_max_left _ _
  have mb : |b| ≤ m := by rw [abs_of_pos hb]; exact le_max_right _ _
  have m1 : 1 ≤ m := by rw [hm]; exact le_max_of_le_right hb
  have m0 : 0 ≤ m := by linarith
  have m8 : 0 < m ^ 8 := by positivity
  have HK : 0 ≤ Hq * (Ra * Rb) := mul_nonneg Hq0 K0.le
  -- one identity for each side of `max`
  have key : ∀ (U W : List ℤ) (R0 : ℤ), 1 ≤ R0 →
      (U.map (fun c => |c|)).sum + (W.map (fun c => |c|)).sum ≤ S →
      U.length = 9 → W.length = 9 →
      (form U a b * F a b + form W a b * G a b = R0 * m ^ 17 ∨
        form U a b * F a b + form W a b * G a b = -(R0 * m ^ 17)) →
      m ^ 9 ≤ S * (Ra * Rb) * Hq := by
    intro U W R0 hR0 hS hU hW hid
    have bU := form_bound a b m ma mb U
    have bW := form_bound a b m ma mb W
    rw [hU] at bU
    rw [hW] at bW
    simp only [show 9 - 1 = 8 from rfl] at bU bW
    have R0m : 0 ≤ R0 * m ^ 17 := mul_nonneg (by linarith) (pow_nonneg m0 _)
    have hsum : |form U a b * F a b + form W a b * G a b| = R0 * m ^ 17 := by
      rcases hid with h | h <;> rw [h] <;> simp [abs_of_nonneg R0m]
    have up : |form U a b * F a b + form W a b * G a b| ≤
        ((U.map (fun c => |c|)).sum + (W.map (fun c => |c|)).sum) * m ^ 8 *
          (Hq * (Ra * Rb)) := by
      calc |form U a b * F a b + form W a b * G a b|
            ≤ |form U a b| * |F a b| + |form W a b| * |G a b| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (U.map (fun c => |c|)).sum * m ^ 8 * (Hq * (Ra * Rb)) +
            (W.map (fun c => |c|)).sum * m ^ 8 * (Hq * (Ra * Rb)) :=
          add_le_add (mul_le_mul bU aF (abs_nonneg _) ((abs_nonneg _).trans bU))
            (mul_le_mul bW aG (abs_nonneg _) ((abs_nonneg _).trans bW))
        _ = _ := by ring
    rw [hsum] at up
    have : m ^ 8 * m ^ 9 ≤ m ^ 8 * (S * (Ra * Rb) * Hq) := by
      have e17 : m ^ 8 * m ^ 9 = m ^ 17 := by ring
      rw [e17]
      calc m ^ 17 ≤ R0 * m ^ 17 := le_mul_of_one_le_left (pow_nonneg m0 _) hR0
        _ ≤ _ := up
        _ ≤ S * m ^ 8 * (Hq * (Ra * Rb)) := by
            apply mul_le_mul_of_nonneg_right _ HK
            exact mul_le_mul_of_nonneg_right hS m8.le
        _ = m ^ 8 * (S * (Ra * Rb) * Hq) := by ring
    exact le_of_mul_le_mul_left this m8
  rcases le_total |a| b with hab | hab
  · have mb' : m = b := max_eq_right hab
    apply key Ub Wb Rb hRb hSb lUb lWb
    left; rw [idb, mb']
  · have ma' : m = |a| := max_eq_left hab
    apply key Ua Wa Ra hRa hSa lUa lWa
    rw [ida, ma']
    rcases abs_choice a with h | h
    · left; rw [h]
    · right; rw [h]; ring

/- ## The tripling forms of `y² = x³ + 246615616` -/

def Fab3 (a b : ℤ) : ℤ := a ^ 9 - 96 * 246615616 * a ^ 6 * b ^ 3 +
  48 * 246615616 ^ 2 * a ^ 3 * b ^ 6 + 64 * 246615616 ^ 3 * b ^ 9

def Gab3 (a b : ℤ) : ℤ := 9 * a ^ 2 * b * (a ^ 3 + 4 * 246615616 * b ^ 3) ^ 2

/-- `1944D², 1044D, 135` at `b⁸, a³b⁵, a⁶b²`. -/
def Ub3 : List ℤ := [118232645435035582464, 0, 0, 257466703104, 0, 0, 135, 0, 0]
/-- `-1112D², 1444D, -15` at `ab⁷, a⁴b⁴, a⁷b`. -/
def Wb3 : List ℤ := [0, -67631019405226115072, 0, 0, 356112949504, 0, 0, -15, 0]
/-- `3600D², 1836D, 243` at `a²b⁶, a⁵b³, a⁸`. -/
def Ua3 : List ℤ := [0, 0, 218949343398214041600, 0, 0, 452786270976, 0, 0, 243]
/-- `-1600D³, -1216D², 2388D` at `b⁸, a³b⁵, a⁶b²`. -/
def Wa3 : List ℤ :=
  [-23998367642198261852903833600, 0, 0, -73956222658952298496, 0, 0, 588918091008, 0, 0]

/-- `R_b = 124416·D⁵`. -/
theorem ident_b3 (a b : ℤ) : form Ub3 a b * Fab3 a b + form Wb3 a b * Gab3 a b =
    113495619698386318347214094708571325598181359616 * b ^ 17 := by
  simp only [Ub3, Wb3, form, Fab3, Gab3, List.length_cons, List.length_nil]
  ring

theorem ident_a3 (a b : ℤ) : form Ua3 a b * Fab3 a b + form Wa3 a b * Gab3 a b = 243 * a ^ 17 := by
  simp only [Ua3, Wa3, form, Fab3, Gab3, List.length_cons, List.length_nil]
  ring

/-- The constant of the tripling bound: `S · 243 · R_b`. -/
def C3 : ℤ := 23998367935103828951774535923 *
  (243 * 113495619698386318347214094708571325598181359616)

/-- **Tripling lower bound on `y² = x³ + 246615616`.** For reduced `a/b` and
`q · G(a,b) = F(a,b)`, `max(|a|, b)⁹ ≤ C₃ · max(|num q|, den q)`. -/
theorem triple_height3 {a b : ℤ} (hb : 0 < b) (cop : IsCoprime a b) {q : ℚ}
    (hq : q * Gab3 a b = Fab3 a b) :
    max |a| b ^ 9 ≤ C3 * max |q.num| q.den :=
  triple_height_of (F := Fab3) (G := Gab3) (Ub := Ub3) (Wb := Wb3) (Ua := Ua3) (Wa := Wa3)
    (Rb := 113495619698386318347214094708571325598181359616) (Ra := 243)
    (S := 23998367935103828951774535923) (by norm_num) (by norm_num)
    (by norm_num [Ub3, Wb3]) (by norm_num [Ua3, Wa3]) rfl rfl rfl rfl ident_b3 ident_a3 hb cop
    hq

end OMA.SemiMagicCubes.ExclusiveDiagonal3926HeightArith

#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926HeightArith.triple_height_of
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926HeightArith.ident_b3
#print axioms OMA.SemiMagicCubes.ExclusiveDiagonal3926HeightArith.triple_height3
