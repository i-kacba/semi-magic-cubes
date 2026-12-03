import Mathlib

/-! Fourth-power divisibility from the nine pairs of incident edge products. -/

namespace OMA.SemiMagicCubes.WholeSquareScoreDerivativeGcd

open Finset

abbrev I := Fin 3

def edgeProduct (d : I → ℤ) := d 0 * d 1 * d 2

def incident (d : I → ℤ) (i : I) := d (i + 1) * d (i + 2)

/-- Split a divisor of the edge product along the three edges. Pairing its
parts gives three incident divisors whose product is its square. -/
private theorem exists_incident_dvd {g : ℤ} {d : I → ℤ} (h : g ∣ edgeProduct d) :
    ∃ a : I → ℤ, (∏ i, a i) = g ^ 2 ∧ ∀ i, a i ∣ g ∧ a i ∣ incident d i := by
  obtain ⟨u, z, hu, hz, hg⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (show g ∣ d 0 * d 1 * d 2 from h)
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_dvd_and_dvd_of_dvd_mul hu
  rw [hxy] at hg
  refine ⟨![y * z, z * x, x * y], ?_, ?_⟩
  · rw [Fin.prod_univ_three, hg]
    change (y * z) * (z * x) * (x * y) = (x * y * z) ^ 2
    ring
  · intro i
    rw [hg]
    fin_cases i
    · exact ⟨⟨x, by change x * y * z = (y * z) * x; ring⟩, mul_dvd_mul hy hz⟩
    · exact ⟨⟨y, by change x * y * z = (z * x) * y; ring⟩, mul_dvd_mul hz hx⟩
    · exact ⟨dvd_mul_right (x * y) z, mul_dvd_mul hx hy⟩

/-- Each incident divisor from the first split admits a second split on the
other triple. Multiplying the nine resulting divisibilities gives the fourth
power, including when both edge products vanish. -/
theorem fourth_dvd (L : I → I → ℤ) (d e : I → ℤ)
    (h : ∀ i j, (Int.gcd (incident d i) (incident e j) : ℤ) ∣ L i j) :
    (Int.gcd (edgeProduct d) (edgeProduct e) : ℤ) ^ 4 ∣ ∏ i, ∏ j, L i j := by
  let g : ℤ := Int.gcd (edgeProduct d) (edgeProduct e)
  obtain ⟨a, ha, hda⟩ :=
    exists_incident_dvd (g := g) (Int.gcd_dvd_left (edgeProduct d) (edgeProduct e))
  have hr (i : I) : a i ^ 2 ∣ ∏ j, L i j := by
    obtain ⟨b, hb, heb⟩ := exists_incident_dvd
      ((hda i).1.trans (Int.gcd_dvd_right (edgeProduct d) (edgeProduct e)))
    rw [← hb]
    apply prod_dvd_prod_of_dvd
    intro j _
    have hdj : b j ∣ incident d i := (heb j).1.trans (hda i).2
    have hgcd : b j ∣ (Int.gcd (incident d i) (incident e j) : ℤ) :=
      Int.dvd_coe_gcd hdj (heb j).2
    exact hgcd.trans (h i j)
  change g ^ 4 ∣ ∏ i, ∏ j, L i j
  calc
    g ^ 4 = (g ^ 2) ^ 2 := by rw [← pow_mul]
    _ = ∏ i, (a i) ^ 2 := by rw [Finset.prod_pow, ha]
    _ ∣ ∏ i, ∏ j, L i j := prod_dvd_prod_of_dvd _ _ fun i _ => hr i

/-- For any specified cell, there is an example where the full product is
exactly the fourth power and omitting that cell leaves only the third power. -/
theorem sharp_at_each_cell (i j : I) :
    ∃ (L : I → I → ℤ) (d e : I → ℤ),
      (∀ r s, (Int.gcd (incident d r) (incident e s) : ℤ) ∣ L r s) ∧
      Int.gcd (edgeProduct d) (edgeProduct e) = 2 ∧
      (∏ r, ∏ s, L r s) = 16 ∧
      (∏ q ∈ (univ : Finset (I × I)).erase (i, j), L q.1 q.2) = 8 := by
  let d : I → ℤ := fun k => if k = i + 1 then 2 else 1
  let e : I → ℤ := fun k => if k = j + 1 then 2 else 1
  let L : I → I → ℤ := fun r s => Int.gcd (incident d r) (incident e s)
  refine ⟨L, d, e, fun _ _ => dvd_rfl, ?_⟩
  fin_cases i <;> fin_cases j <;> decide

#print axioms fourth_dvd
#print axioms sharp_at_each_cell

end OMA.SemiMagicCubes.WholeSquareScoreDerivativeGcd
