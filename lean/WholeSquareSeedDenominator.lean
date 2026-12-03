import OneGapDenominator
import WholeSquareShiftLift

/-! Denominator restriction for rational extensions of the strip with gap 3367. -/
namespace OMA.SemiMagicCubes.WholeSquareSeedDenominator

open OneGapDenominator ThreeRationalTranslates

theorem search_721 : search 721 9 = [(15, 1), (2, 1)] := by decide +kernel

theorem roots_of_nonsplit_den {x y : ℚ} (hx : 0 < x) (hxy : x < y)
    (gap : y^3 - x^3 = 721) (den : ∀ p : ℕ, p.Prime → p ∣ x.den → p % 3 ≠ 1) :
    x = 2 ∨ x = 15 := by
  have mem := mem_search (H := 721) (t := 9) (by norm_num) hx hxy (by rw [gap]; norm_num) den
  rw [search_721] at mem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with h | h <;> rw [eq_of_pair hx h] <;> norm_num

/-- Every new shift, of either sign, whose three cube values are positive
has a prime factor congruent to one modulo three in its reduced denominator. -/
theorem third_shift_split {s : ℚ} (mem : s+8 ∈ starts 721 35929)
    (new₀ : s ≠ 0) (new₁ : s ≠ 3367) : ∃ p : ℕ, p.Prime ∧ p ∣ s.den ∧ p % 3 = 1 := by
  obtain ⟨pos, ⟨x,hx⟩, ⟨y,hy⟩, _⟩ := mem
  have mono := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  have xpos : 0 < x := mono.lt_iff_lt.mp (by simpa only [zero_pow (by decide : 3 ≠ 0), hx] using pos)
  have xy : x < y := mono.lt_iff_lt.mp (by linarith)
  have den : s.den = x.den^3 := WholeSquareShiftLift.shift_denominator (n := 8) hx
  by_contra! h
  have restricted (p : ℕ) (hp : p.Prime) (hd : p ∣ x.den) : p % 3 ≠ 1 :=
    h p hp (den ▸ dvd_pow hd (by decide : 3 ≠ 0))
  rcases roots_of_nonsplit_den xpos xy (by linarith) restricted with r | r
  · apply new₀
    rw [r] at hx
    linarith only [hx]
  · apply new₁
    rw [r] at hx
    linarith only [hx]

#print axioms search_721
#print axioms roots_of_nonsplit_den
#print axioms third_shift_split

end OMA.SemiMagicCubes.WholeSquareSeedDenominator
