import WitnessFermatCycleIntegral
import WholeSquareBlackboard

/-! Fixing the R16 edge, a primitive multiplier supported on inert primes forces the full
cube of the multiplier to divide an opposite root difference. The resulting finite scan
uses only divisors of the original, unscaled cube gap. -/

namespace OMA.WitnessFermatCycle

open OMA.WitnessFixedSum
open OMA.SemiMagicCubes.WholeSquareBlackboard (inert_norm_zero)

def anchorGap : ℕ := 210396786242092834141

def floorH (n a : ℕ) : ℕ := ((12 * n - 3 * a ^ 2).sqrt - 3 * a) / 6

theorem floorH_of_phi (a h : ℕ) : floorH (phi a h) a = h := by
  have e : 12 * phi a h = 3 * a ^ 2 + (6 * h + 3 * a) ^ 2 := by unfold phi; ring
  have hsq : 12 * phi a h - 3 * a ^ 2 = (6 * h + 3 * a) ^ 2 := by omega
  rw [floorH, hsq, Nat.sqrt_eq']
  omega

def scaledPairCheck (s k : ℕ) : Bool :=
  let a := k ^ 3 * s
  let h := floorH (anchorGap / s) a
  h == 0 || phi a h != anchorGap / s ||
    (k == 1 && ((h + a == 6653040 && h == 4381019) || (h + a == 9226981 && h == 8316300)))

def scaledDiffCheck : Bool :=
  (divs FFermatAnchora).all fun s =>
    (List.range ((5947663 : ℕ) / s).sqrt).all fun i => scaledPairCheck s (i + 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem scaledDiffCheck_ok : scaledDiffCheck = true := by decide +kernel

/-- All positive pairs in the prescribed divisible-difference family, for every multiplier. -/
theorem scaled_diff_only {k f h : ℕ} (hk : 0 < k) (hh : 0 < h) (hhf : h < f)
    (he : f ^ 3 = h ^ 3 + k ^ 3 * anchorGap) (hdvd : k ^ 3 ∣ f - h) :
    k = 1 ∧ ((f = 6653040 ∧ h = 4381019) ∨ (f = 9226981 ∧ h = 8316300)) := by
  obtain ⟨s, hs⟩ := hdvd
  have hf : f = h + k ^ 3 * s := by omega
  have hs0 : 0 < s := by
    by_contra! h0
    have : s = 0 := by omega
    simp [this] at hf
    omega
  have hprod : anchorGap = s * phi (k ^ 3 * s) h := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hk 3)
    calc
      _ = f^3 - h^3 := by omega
      _ = _ := by
        have hPoly : (h + k^3*s)^3 = h^3 + k^3 * (s * phi (k^3*s) h) := by unfold phi; ring
        rw [← hf] at hPoly
        omega
  have hF : prodPow FFermatAnchora = anchorGap := by
    rw [FFermatAnchora_ok.1]
    decide
  have hdiv : s ∣ prodPow FFermatAnchora := by rw [hF, hprod]; exact dvd_mul_right _ _
  have hmem : s ∈ divs FFermatAnchora :=
    mem_divs (chain_primes chainFermatAnchor_ok FFermatAnchora_ok.2) hdiv
  have hphi : (k ^ 3 * s)^2 < phi (k ^ 3 * s) h := by unfold phi; nlinarith
  have hbound : (k ^ 2 * s)^3 < anchorGap := by
    rw [hprod]
    convert Nat.mul_lt_mul_of_pos_left hphi hs0 using 1 <;> ring
  have hle : k ^ 2 * s ≤ 5947663 := by
    by_contra! ho
    have hp : (5947664 : ℕ)^3 ≤ (k ^ 2 * s)^3 := Nat.pow_le_pow_left (by omega) 3
    norm_num [anchorGap] at hp hbound
    omega
  have hkS : k ≤ ((5947663 : ℕ) / s).sqrt := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hs0).mpr hle)
  have hChosen := List.all_eq_true.mp scaledDiffCheck_ok s hmem
  have hcase := List.all_eq_true.mp hChosen (k-1) (List.mem_range.mpr (by omega))
  have hdivphi : anchorGap / s = phi (k ^ 3 * s) h := by rw [hprod, Nat.mul_div_cancel_left _ hs0]
  have hk1 : k - 1 + 1 = k := by omega
  simp [scaledPairCheck, hk1, hdivphi, floorH_of_phi, hh.ne', ← hf] at hcase
  exact hcase

def InertSupport (k : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ k → p % 3 = 2

theorem inert_gap {k f h gap : ℕ} (hinert : InertSupport k) (hcop : Nat.Coprime k h)
    (hhf : h ≤ f) (he : f ^ 3 = h ^ 3 + k ^ 3 * gap) : k ^ 3 ∣ f - h := by
  have cop : Nat.Coprime (k^3) (f^2 + f*h + h^2) := by
    by_contra he
    obtain ⟨p,hp,hk,hNorm⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
    have hkp : p ∣ k := hp.dvd_of_dvd_pow hk
    letI : Fact p.Prime := ⟨hp⟩
    have hz := (ZMod.natCast_eq_zero_iff (f^2+f*h+h^2) p).mpr hNorm
    push_cast at hz
    obtain ⟨-, hzH⟩ := inert_norm_zero (hinert p hp hkp) hz
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hkp,(ZMod.natCast_eq_zero_iff h p).mp hzH⟩) hcop
  apply cop.dvd_of_dvd_mul_right
  have e : (f-h)*(f^2+f*h+h^2) = k^3*gap := by
    zify [hhf] at he ⊢
    linear_combination he
  rw [e]
  exact dvd_mul_right _ _

def Anchored (k e f h i : ℕ) : Prop :=
  IsCubeSquare (k*4989780) (k*6653040) (k*8316300) (k*4381019) e f (k*9226981) h i

private theorem h_coprime {k e f h i : ℕ} (hs : Anchored k e f h i)
    (hprimitive : ∀ p : ℕ, p.Prime → p ∣ k → ¬ (p ∣ e ∧ p ∣ f ∧ p ∣ h ∧ p ∣ i)) :
    Nat.Coprime k h := by
  by_contra hc
  obtain ⟨p,hp,hkp,hhp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  letI : Fact p.Prime := ⟨hp⟩
  have hk0 := (ZMod.natCast_eq_zero_iff k p).mpr hkp
  have hh0 := (ZMod.natCast_eq_zero_iff h p).mpr hhp
  obtain ⟨-, -, hr1, hr2, -, hc1, -⟩ := hs
  have hEz := congrArg (fun n : ℕ => (n : ZMod p)) hc1
  have hFz := congrArg (fun n : ℕ => (n : ZMod p)) hr1
  have hIz := congrArg (fun n : ℕ => (n : ZMod p)) hr2
  push_cast at hEz hFz hIz
  have he0 : (e : ZMod p) = 0 := by simpa [hk0, hh0] using hEz
  have hf0 : (f : ZMod p) = 0 := by simpa [hk0, he0] using hFz
  have hi0 : (i : ZMod p) = 0 := by simpa [hk0, hh0] using hIz
  exact hprimitive p hp hkp ⟨(ZMod.natCast_eq_zero_iff e p).mp he0,
    (ZMod.natCast_eq_zero_iff f p).mp hf0, hhp, (ZMod.natCast_eq_zero_iff i p).mp hi0⟩

/-- No completion of the R16 edge at any primitive inert-only multiplier. -/
theorem anchored_inert_exclusion {k e f h i : ℕ} (hk : 0 < k) (hinert : InertSupport k)
    (hprimitive : ∀ p : ℕ, p.Prime → p ∣ k → ¬ (p ∣ e ∧ p ∣ f ∧ p ∣ h ∧ p ∣ i)) :
    ¬ Anchored k e f h i := by
  intro hs
  have hc := h_coprime hs hprimitive
  have hrel := (square_relations hs (Nat.mul_le_mul_left k (by decide))
    (Nat.mul_le_mul_left k (by decide))).1
  rw [mul_pow,mul_pow,← Nat.mul_sub_left_distrib] at hrel
  change f^3 = h^3 + k^3 * anchorGap at hrel
  have hh : 0 < h := hs.2.1 h (by simp)
  have hhf : h < f := by
    by_contra! hc
    have hh' : f^3 ≤ h^3 := Nat.pow_le_pow_left hc 3
    have hk' : 0 < k^3 * anchorGap := by unfold anchorGap; positivity
    omega
  obtain ⟨rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := scaled_diff_only hk hh hhf hrel
    (inert_gap hinert hc hhf.le hrel)
  · simpa using hs.1
  · simpa using hs.1

end OMA.WitnessFermatCycle

#print axioms OMA.WitnessFermatCycle.floorH_of_phi
#print axioms OMA.WitnessFermatCycle.scaledDiffCheck_ok
#print axioms OMA.WitnessFermatCycle.scaled_diff_only
#print axioms OMA.WitnessFermatCycle.inert_gap
#print axioms OMA.WitnessFermatCycle.anchored_inert_exclusion
