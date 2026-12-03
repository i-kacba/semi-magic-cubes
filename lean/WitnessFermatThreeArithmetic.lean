import WitnessFermatPrimePower

/-! Complete signed discriminant check at multipliers divisible by three. -/

namespace OMA.WitnessFermatCycle

open OMA.WitnessFixedSum
open OMA.SemiMagicCubes.RationalGapDenominator (Q)

def checkThreeStep (q s t : ℕ) (sx sy : Bool) : Bool :=
  let a := 9 * (t^3*s)
  let disc := 4*q - 27*(t^3*s)^2
  let r := disc.sqrt
  r^2 != disc || if sx == sy then decide (r ≤ a) else decide (a ≤ r)

/-- Every divisor (s) with unit quotient is tested up to the exact cubic bound. -/
def checkThreeGap (D cap : ℕ) (F : List (ℕ × ℕ)) (sx sy : Bool) : Bool :=
  (divs F).all fun s =>
    let q := D/s
    if q % 3 = 1 then
      (List.range (cap/s).sqrt).all fun j => checkThreeStep q s (j+1) sx sy
    else true

theorem three_gap_excluded {D cap : ℕ} {F : List (ℕ × ℕ)} {sx sy : Bool}
    (hD : 0 < D) (hcap : 4*D < 27*(cap+1)^3)
    (hF : ∀ x ∈ F, x.1.Prime) (hprod : prodPow F = D) (hCheck : checkThreeGap D cap F sx sy = true)
    {t : ℕ} (ht : 0 < t) {X Y q : ℤ} (hx : HasSign sx X) (hy : HasSign sy Y)
    (hY : ¬ (3:ℤ) ∣ Y) (hQ : Q X Y = 3*q)
    (he : X^3-Y^3 = ((3:ℤ)*t)^3*(D:ℤ)) (hdv : 9*(t:ℤ)^3 ∣ X-Y) : False := by
  have hXY : Y < X := by
    apply (Odd.strictMono_pow (R := ℤ) (show Odd 3 by decide)).lt_iff_lt.mp
    have hp : 0 < ((3:ℤ)*t)^3*(D:ℤ) := by positivity
    omega
  obtain ⟨s0, hs0⟩ := hdv
  have hsP : 0 < s0 := by
    by_contra! h
    have hp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 9*(t:ℤ)^3 by positivity) h
    omega
  let s := s0.toNat
  have hsZ : (s:ℤ) = s0 := Int.toNat_of_nonneg hsP.le
  have hsN : 0 < s := by omega
  let b := t^3*s
  have hdiff : X-Y = 9*(b:ℤ) := by
    dsimp [b]
    push_cast
    rw [hsZ]
    linear_combination hs0
  have hDq : (D:ℤ) = (s:ℤ)*q := by
    apply mul_left_cancel₀ (show ((3:ℤ)*t)^3 ≠ 0 by positivity)
    have fact : X^3-Y^3 = (X-Y)*Q X Y := by unfold Q; ring
    rw [hdiff,hQ] at fact
    rw [← he]
    dsimp [b] at fact
    push_cast at fact
    linear_combination fact
  have hdiscZ : 4*q = (X+Y)^2 + 27*(b:ℤ)^2 := by
    have e : 4*Q X Y = 3*(X+Y)^2+(X-Y)^2 := by unfold Q; ring
    rw [hQ,hdiff] at e
    have z : 3*(4*q-((X+Y)^2+27*(b:ℤ)^2))=0 := by linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by decide))
  have hq0 : 0 ≤ q := by nlinarith [sq_nonneg (X+Y),sq_nonneg (b:ℤ)]
  have hqZ : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
  have hProd : D = s*q.toNat := by
    exact_mod_cast (show (D:ℤ) = (s:ℤ)*(q.toNat:ℤ) by rwa [hqZ])
  have hsMem : s ∈ divs F := mem_divs hF (by rw [hprod,hProd]; exact dvd_mul_right _ _)
  have hN : D/s = q.toNat := by rw [hProd, Nat.mul_div_cancel_left _ hsN]
  have hMod : (D/s)%3=1 := by
    have expand : q = Y^2+9*(b:ℤ)*Y+27*(b:ℤ)^2 := by
      have hX : X=Y+9*(b:ℤ) := by omega
      rw [hX] at hQ
      unfold Q at hQ
      have z : 3*(q-(Y^2+9*(b:ℤ)*Y+27*(b:ℤ)^2))=0 := by linear_combination -hQ
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by decide))
    have key : ∀ y : ZMod 3, y ≠ 0 → y^2 = 1 := by decide
    have y0 : (Y : ZMod 3) ≠ 0 := fun h => hY ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h)
    have q1 : (q : ZMod 3) = 1 := by
      have eq := congrArg (fun z : ℤ => (z:ZMod 3)) expand
      push_cast at eq
      have nine : (9 : ZMod 3) = 0 := by decide
      have twentySeven : (27 : ZMod 3) = 0 := by decide
      simpa [key _ y0, nine, twentySeven] using eq
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (q-1) 3).mp (by push_cast; simp [q1])
    rw [hN]
    omega
  have hBz : 27*((t^2*s : ℕ):ℤ)^3 ≤ 4*(D:ℤ) := by
    have hq : 27*(b:ℤ)^2 ≤ 4*q := by nlinarith [sq_nonneg (X+Y)]
    calc
      _ = (s:ℤ)*(27*(b:ℤ)^2) := by dsimp [b]; push_cast; ring
      _ ≤ (s:ℤ)*(4*q) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := by rw [hDq]; ring
  have hB : 27*(t^2*s)^3 ≤ 4*D := by exact_mod_cast hBz
  have hBound : t^2*s ≤ cap := by
    by_contra! hh
    have e : (cap+1)^3 ≤ (t^2*s)^3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have htCap : t ≤ (cap/s).sqrt := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hsN).mpr hBound)
  have hL := List.all_eq_true.mp hCheck s hsMem
  simp only [if_pos hMod] at hL
  have hStep := List.all_eq_true.mp hL (t-1) (List.mem_range.mpr (by omega))
  rw [show t-1+1=t by omega] at hStep
  let r := (X+Y).natAbs
  have hAbs : (r:ℤ)^2 = (X+Y)^2 := by
    dsimp [r]
    rw [← Int.natCast_pow, ← Int.natAbs_pow, Int.natAbs_of_nonneg (sq_nonneg _)]
  have hNat : 4*(D/s) = r^2 + 27*b^2 := by
    rw [hN]
    exact_mod_cast (show 4*(q.toNat:ℤ) = (r:ℤ)^2+27*(b:ℤ)^2 by rwa [hqZ,hAbs])
  have hDisc : 4*(D/s)-27*b^2=r^2 := by omega
  have hBad : (if sx == sy then decide (r ≤ 9*b) else decide (9*b ≤ r)) = true := by
    have hb : t^3*s=b := rfl
    simpa [checkThreeStep, hb, hDisc, Nat.sqrt_eq'] using hStep
  have hsum : (r:ℤ) = X+Y ∨ (r:ℤ) = -(X+Y) := by
    by_cases hz : 0 ≤ X+Y
    · exact Or.inl (Int.natAbs_of_nonneg hz)
    · exact Or.inr (by dsimp [r]; rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)])
  rcases hsum with hr | hr <;> cases sx <;> cases sy <;>
    simp [HasSign] at hx hy hBad <;> omega

end OMA.WitnessFermatCycle

#print axioms OMA.WitnessFermatCycle.three_gap_excluded
