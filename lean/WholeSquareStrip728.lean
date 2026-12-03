import WholeSquarePellStrip
import WholeSquareLocalGapContent

/-! The integer strip supplied in the external analysis of gap gcds. -/
namespace OMA.SemiMagicCubes.WholeSquareStrip728

open WholeSquarePellStrip WholeSquareLocalGapContent

def strip : Strip :=
  ![![14329251,128963259], ![143292510,171951012], ![384234031,389010439]]

theorem control_sorted : SortedAdditive strip := by
  unfold SortedAdditive Function.Injective2 StrictMono
  decide +kernel

theorem control_gap_gcd :
    Int.gcd (Int.gcd (strip 0 1^3-strip 0 0^3) (strip 1 0^3-strip 0 0^3) : ℤ)
      (strip 2 0^3-strip 1 0^3) = 1 := by decide +kernel

theorem control_rectangles :
    let a := box strip 0 1 0 1
    let b := box strip 1 2 0 1
    let c := box strip 0 2 0 1
    (a.content,a.reduced.gapGcd) = (14329251,1) ∧
    (b.content,b.reduced.gapGcd) = (1,13) ∧
    (c.content,c.reduced.gapGcd) = (1,28) := by decide +kernel

/-- The two fixed gaps 728 and 999 are coprime. Clearing a third normalized row
keeps the full gcd of all strip gaps equal to one, at every denominator. -/
theorem full_gap_gcd (L A : ℤ) (cop : IsCoprime L A) :
    Int.gcd (Int.gcd (728*L^3) (999*L^3) : ℤ) (A^3-(10*L)^3) = 1 := by
  apply Int.isCoprime_iff_gcd_eq_one.mp
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp pair ver
  have h := pair.trans (Int.gcd_dvd_left (728*L^3) (999*L^3))
  have v := pair.trans (Int.gcd_dvd_right (728*L^3) (999*L^3))
  have l3 : (p : ℤ) ∣ L^3 := by
    rw [show L^3 = 188*(728*L^3)-137*(999*L^3) by ring]
    exact dvd_sub (h.mul_left _) (v.mul_left _)
  have a3 : (p : ℤ) ∣ A^3 := by
    have t : (p : ℤ) ∣ (10*L)^3 := by rw [mul_pow]; exact l3.mul_left _
    simpa using dvd_add ver t
  have prime := Nat.prime_iff_prime_int.mp hp
  exact prime.not_isUnit (cop.isUnit_of_dvd' (prime.dvd_of_dvd_pow l3) (prime.dvd_of_dvd_pow a3))

/-- Uniform cubic lower bound throughout the indicated chart, conditional only on
the displayed inputs. Existence of infinitely many inputs is a separate statement. -/
theorem cubic_scale {L A B : ℤ} (hL : 0 < L) (lo : 26*L < A) (hi : A < 27*L)
    (cube : B^3-A^3 = 728*L^3) :
    B < 28*L ∧ 728*B^3 < 28^3*(728*L^3) ∧ 728*L^3 < A^3-(10*L)^3 := by
  have mono := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3))
  have low := mono lo
  have high := mono hi
  have lpos := pow_pos hL 3
  have cap : B^3 < (28*L)^3 := by linarith only [cube,high,lpos]
  exact ⟨mono.lt_iff_lt.mp cap,by linarith only [cap],by linarith only [low,lpos]⟩

#print axioms control_sorted
#print axioms control_gap_gcd
#print axioms control_rectangles
#print axioms full_gap_gcd
#print axioms cubic_scale

end OMA.SemiMagicCubes.WholeSquareStrip728
