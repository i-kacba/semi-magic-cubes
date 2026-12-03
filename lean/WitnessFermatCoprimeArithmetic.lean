import WitnessFermatThree

/-! Divisible signed gaps at the remaining multipliers prime to three. -/

namespace OMA.WitnessFermatCycle

open OMA.WitnessFixedSum

def checkCoprimeGap (D cap : ℕ) (F : List (ℕ × ℕ)) (sx sy : Bool) : Bool :=
  (divs F).all fun s =>
    (List.range ((cap / s).sqrt-6)).all fun j =>
      let k := j+7
      if k%3 ≠ 0 ∧ k%6 ≠ 1 then checkSignedStep D s k sx sy else true

theorem coprime_gap_excluded {D cap : ℕ} {F : List (ℕ × ℕ)} {sx sy : Bool}
    (hD : 0 < D) (hcap : 4*D < (cap+1)^3)
    (hF : ∀ x ∈ F, x.1.Prime) (hprod : prodPow F = D) (hCheck : checkCoprimeGap D cap F sx sy = true)
    {k : ℕ} (hk : 7 ≤ k) (h3 : k%3 ≠ 0) (h6 : k%6 ≠ 1) {X Y : ℤ} (hx : HasSign sx X) (hy : HasSign sy Y)
    (he : X^3-Y^3 = (k:ℤ)^3*(D:ℤ)) (hdv : (k:ℤ)^3 ∣ X-Y) : False := by
  have hkP : 0 < (k : ℤ)^3 := by positivity
  have hXY : Y < X := by
    apply (Odd.strictMono_pow (R := ℤ) (show Odd 3 by decide)).lt_iff_lt.mp
    have hp : 0 < (k:ℤ)^3*(D:ℤ) := by positivity
    omega
  obtain ⟨s0,hs0⟩ := hdv
  have hsP : 0 < s0 := by
    by_contra! h
    have hp := mul_nonpos_of_nonneg_of_nonpos hkP.le h
    omega
  let s := s0.toNat
  have hsZ : (s : ℤ) = s0 := Int.toNat_of_nonneg hsP.le
  have hsN : 0 < s := by omega
  let a := k^3*s
  have ha : X = Y + (a : ℤ) := by
    dsimp [a]
    rw [hsZ]
    omega
  let M := 3*Y^2 + 3*(a:ℤ)*Y + (a:ℤ)^2
  have hm4 : 4*M = 3*(2*Y+(a:ℤ))^2 + (a:ℤ)^2 := by dsimp [M]; ring
  have hM0 : 0 ≤ M := by nlinarith [sq_nonneg (2*Y+(a:ℤ)), sq_nonneg (a:ℤ)]
  have hMC : (M.toNat : ℤ) = M := Int.toNat_of_nonneg hM0
  have hEq : (D : ℤ) = (s : ℤ) * M := by
    apply mul_left_cancel₀ hkP.ne'
    rw [ha] at he
    dsimp [M, a] at he ⊢
    linear_combination -he
  have hProd : D = s * M.toNat := by
    exact_mod_cast (show (D:ℤ) = (s:ℤ)*(M.toNat:ℤ) by rwa [hMC])
  have hsMem : s ∈ divs F := mem_divs hF (by rw [hprod,hProd]; exact dvd_mul_right _ _)
  have hN : D / s = M.toNat := by rw [hProd, Nat.mul_div_cancel_left _ hsN]
  have hQN : ((D/s : ℕ) : ℤ) = M := by rw [hN,hMC]
  have hBz : ((k^2*s : ℕ) : ℤ)^3 ≤ 4*(D:ℤ) := by
    have hq : (a:ℤ)^2 ≤ 4*M := by nlinarith [sq_nonneg (2*Y+(a:ℤ))]
    calc
      _ = (s:ℤ)*(a:ℤ)^2 := by dsimp [a]; ring
      _ ≤ (s:ℤ)*(4*M) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 4*(D:ℤ) := by rw [hEq]; ring
  have hB : (k^2*s)^3 ≤ 4*D := by exact_mod_cast hBz
  have hBound : k^2*s ≤ cap := by
    by_contra! hh
    have ep : (cap+1)^3 ≤ (k^2*s)^3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hC : k ≤ (cap/s).sqrt := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hsN).mpr hBound)
  let j := k-7
  have hj : j+7 = k := by dsimp [j]; omega
  have hRange : j < (cap/s).sqrt-6 := by omega
  have hL := List.all_eq_true.mp hCheck s hsMem
  have hStep := List.all_eq_true.mp hL j (List.mem_range.mpr hRange)
  change (if (j+7)%3 ≠ 0 ∧ (j+7)%6 ≠ 1 then checkSignedStep D s (j+7) sx sy else true) = true at hStep
  rw [hj, if_pos ⟨h3, h6⟩] at hStep
  let z := 6*Y+3*(a:ℤ)
  have hZ : 12*((D/s : ℕ) : ℤ) = 3*(a:ℤ)^2+z^2 := by rw [hQN]; dsimp [z,M]; ring
  have habs : (z.natAbs : ℤ)^2 = z^2 := by
    rw [← Int.natCast_pow, ← Int.natAbs_pow, Int.natAbs_of_nonneg (sq_nonneg _)]
  have hNat : 12*(D/s) = 3*a^2+z.natAbs^2 := by
    exact_mod_cast (show 12*((D/s : ℕ):ℤ) = 3*(a:ℤ)^2+(z.natAbs:ℤ)^2 by rwa [habs])
  have hdisc : 3*a^2 ≤ 12*(D/s) := by omega
  have hSq : 12*(D/s)-3*a^2 = z.natAbs^2 := by omega
  have hStep' : !signedCandidate a z.natAbs sx sy && !signedCandidate a (-(z.natAbs : ℤ)) sx sy = true := by
    simpa [checkSignedStep,a,hdisc,hSq,Nat.sqrt_eq'] using hStep
  have hSub : z-3*(a:ℤ) = 6*Y := by dsimp [z]; ring
  have hDiv : (6*Y)/6=Y := by omega
  have hMod : (6*Y)%6=0 := by omega
  have hvalid : signedCandidate a z sx sy = true := by
    simpa [signedCandidate,hSub,hDiv,hMod,←ha] using And.intro hx hy
  simp only [Bool.and_eq_true] at hStep'
  obtain ⟨hplus,hminus⟩ := hStep'
  by_cases hz : 0 ≤ z
  · have e : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
    simp [e,hvalid] at hplus
  · have e : (z.natAbs : ℤ) = -z := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
    simp [e,hvalid] at hminus

end OMA.WitnessFermatCycle

#print axioms OMA.WitnessFermatCycle.coprime_gap_excluded
