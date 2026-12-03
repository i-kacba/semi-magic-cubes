import FourRectangles
import WitnessSearch

/-! Integer cube products at a common rational base and the local conditions at 2 and 3. -/

namespace OMA.SemiMagicCubes.CommonBaseDenominator

open FourRectangles

/-- All offsets use the same normalized base T, whose cell at zero has root one. -/
def AtBase (D : List ℕ) (T : ℚ) : Prop :=
  0 < T ∧ ∀ d ∈ D, Cube ((T+d)/T)

/-- The three factors carry the same rational cube class, so their product is an
integer cube after clearing the reduced denominator of T. -/
theorem triple_cube {D : List ℕ} {T : ℚ} (h : AtBase D T)
    {d e f : ℕ} (hd : d ∈ D) (he : e ∈ D) (hf : f ∈ D) :
    ∃ k : ℤ, (T.num+(T.den:ℤ)*d)*(T.num+(T.den:ℤ)*e)*(T.num+(T.den:ℤ)*f) = k^3 := by
  obtain ⟨r,hr⟩ := h.2 d hd
  obtain ⟨s,hs⟩ := h.2 e he
  obtain ⟨u,hu⟩ := h.2 f hf
  apply OMA.WitnessSearch.int_cube_of_rat_cube (r := T.num*r*s*u)
  push_cast
  have E {v : ℚ} {n : ℕ} (hv : v^3 = (T+n)/T) :
      (T.num:ℚ)+(T.den:ℚ)*n = T.num*v^3 := by
    rw [← Rat.mul_den_eq_num T,hv]
    field_simp [h.1.ne']
  rw [E hr,E hs,E hu]
  ring

def offsets : List ℕ := [0,5,58,34,39,92,81,86,139]

def shape : Set ℚ := {q | ∃ d ∈ offsets, q = (d : ℚ)}

theorem shape_iff : ShapeTranslate.Realizable shape ↔ ∃ T : ℚ, AtBase offsets T := by
  have zero : 0 ∈ shape := ⟨0,by decide,rfl⟩
  rw [ShapeTranslate.realizable_iff zero]
  constructor
  · rintro ⟨T,hT,h⟩
    refine ⟨T,hT,?_⟩
    intro d hd
    obtain ⟨r,_,e⟩ := h _ ⟨d,hd,rfl⟩
    exact ⟨r,e⟩
  · rintro ⟨T,hT,h⟩
    refine ⟨T,hT,?_⟩
    rintro _ ⟨d,hd,rfl⟩
    obtain ⟨r,e⟩ := h d hd
    refine ⟨r,?_,e⟩
    apply (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).lt_iff_lt.mp
    rw [e,zero_pow (by decide : 3 ≠ 0)]
    positivity

private abbrev LocalProducts (n : ℕ) (a b : ZMod n) : Prop :=
  ∀ i j : Fin offsets.length, ∃ k : ZMod n,
    k^3 = (a+b*offsets[i])*(a+b*offsets[j])^2

private theorem local_products (n : ℕ) {T : ℚ} (h : AtBase offsets T) :
    LocalProducts n T.num T.den := by
  intro i j
  obtain ⟨k,eq⟩ := triple_cube h (List.get_mem offsets i) (List.get_mem offsets j)
    (List.get_mem offsets j)
  refine ⟨k,?_⟩
  have e := congrArg (fun z : ℤ => (z : ZMod n)) eq
  push_cast at e
  linear_combination -e

theorem small_divisors {T : ℚ} (h : AtBase offsets T) : 18 ∣ T.den := by
  have h8 : ∀ a b : ZMod 8, LocalProducts 8 a b → 4*b = 0 := by decide +kernel
  have h9 : ∀ a b : ZMod 9, LocalProducts 9 a b → b = 0 ∨ (3*a=0 ∧ 3*b=0) := by decide +kernel
  have z8 := h8 _ _ (local_products 8 h)
  have d8 : 8 ∣ 4*T.den := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact z8)
  have two : 2 ∣ T.den := by omega
  apply (show Nat.Coprime 2 9 by decide).mul_dvd_of_dvd_of_dvd two
  rcases h9 _ _ (local_products 9 h) with e | ⟨ea,eb⟩
  · exact (ZMod.natCast_eq_zero_iff ..).mp e
  · have da : (9:ℤ) ∣ 3*T.num :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; exact ea)
    have db : 9 ∣ 3*T.den := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact eb)
    have ha : 3 ∣ T.num.natAbs := Int.natCast_dvd.mp (show (3:ℤ) ∣ T.num by omega)
    have hd : 3 ∣ T.den := by omega
    have contra := Nat.dvd_gcd ha hd
    rw [show T.num.natAbs.gcd T.den = 1 from T.reduced] at contra
    omega

#print axioms triple_cube
#print axioms shape_iff
#print axioms small_divisors

end OMA.SemiMagicCubes.CommonBaseDenominator
