import WholeSquareCanonicalFibres
import AxialGapSearch

/-! The two outer root steps share the opposite-product content. The centre
enters through the actual primitive identity transversal and its two rectangles. -/
namespace OMA.SemiMagicCubes.WholeSquareIdentitySteps

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalPrimitive
open WholeSquareCanonicalFibres (content computed_budget)

abbrev topStep (g : Grid ℤ) := g 1 2 - g 0 2
abbrev leftStep (g : Grid ℤ) := g 2 1 - g 2 0
def q (x y : ℤ) := x^2+x*y+y^2

theorem content_dvd_steps {g : Grid ℤ} {G M : ℤ} (bd : Budget g G M) :
    G ∣ topStep g * leftStep g := by
  have t := dvd_sub (dvd_sub (bd 1 2 2 1 (by decide) (by decide)).1
    (bd 1 2 2 0 (by decide) (by decide)).1)
    (dvd_sub (bd 0 2 2 1 (by decide) (by decide)).1
    (bd 0 2 2 0 (by decide) (by decide)).1)
  rw [show topStep g * leftStep g =
    (g 1 2*g 2 1-g 1 2*g 2 0)-(g 0 2*g 2 1-g 0 2*g 2 0) by
      unfold topStep leftStep; ring]
  exact t

theorem centre_and_steps {g : Grid ℤ} (hg : SortedRootGrid g) :
    topStep g*q (g 1 2) (g 0 2) = g 1 0^3-g 0 0^3 ∧
    leftStep g*q (g 2 1) (g 2 0) = g 0 1^3-g 0 0^3 ∧
    g 1 1^3+g 0 0^3=g 0 1^3+g 1 0^3 ∧
    g 2 2^3+g 1 1^3=g 1 2^3+g 2 1^3 := by
  dsimp [q]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination AxialSearch.rectangle hg 1 0 2 0
  · linear_combination AxialSearch.rectangle hg 2 0 1 0
  · linarith only [AxialSearch.rectangle hg 1 0 1 0]
  · linarith only [AxialSearch.rectangle hg 2 1 2 1]

private theorem separation {s y x a b : ℤ} (sp : 0<s) (xp : 0<x) (yp : 0<y)
    (ap : 0<a) (gap : s*q y x=b^3-a^3) : s*y^2<b^3 := by
  have pos : 0<s*(y*x+x^2) := mul_pos sp (add_pos (mul_pos yp xp) (sq_pos_of_pos xp))
  unfold q at gap
  linarith only [show s*q y x=s*y^2+s*(y*x+x^2) by unfold q; ring,
    (show s*q y x=b^3-a^3 from gap),pos,pow_pos ap 3]

/-- Exact cofactor and the strict height inequality for actual primitive candidates. -/
theorem primitive_step_budget {g : Grid ℤ} (hg : g ∈ candidates) :
    ∃ k J : ℤ, 0<k ∧ 0<J ∧
    g 0 0*g 1 1*g 2 2=(content g:ℤ)^2*k ∧
    topStep g*leftStep g=(content g:ℤ)*J ∧
    (g 0 0*g 1 1*g 2 2)*J^2*(q (g 1 2) (g 0 2)*q (g 2 1) (g 2 0))^2 =
      k*((g 1 0^3-g 0 0^3)*(g 0 1^3-g 0 0^3))^2 ∧
    (g 0 0*g 1 1*g 2 2)*(g 1 2*g 2 1)^4 < k*(g 0 1*g 1 0)^6 := by
  obtain ⟨gp,bd⟩ := computed_budget hg
  obtain ⟨k,kp,eq,_⟩ := transversal_coordinates hg.1 hg.2 gp bd 1
  change g 0 0*g 1 1*g 2 2=(content g:ℤ)^2*k at eq
  obtain ⟨J,ej⟩ := content_dvd_steps bd
  have pos := hg.1.2.1
  have mp : 0<topStep g := sub_pos.mpr (hg.1.2.2.2.1 2 (show (0:Fin 3)<1 by decide))
  have np : 0<leftStep g := sub_pos.mpr (hg.1.2.2.1 2 (show (0:Fin 3)<1 by decide))
  have jp := pos_of_mul_pos_right (ej ▸ mul_pos mp np) gp.le
  obtain ⟨m,n,_,_⟩ := centre_and_steps hg.1
  refine ⟨k,J,kp,jp,eq,ej,?_,?_⟩
  · rw [eq,←m,←n]
    calc _ = k*((content g:ℤ)*J)^2*(q (g 1 2) (g 0 2)*q (g 2 1) (g 2 0))^2 := by ring
         _ = _ := by rw [←ej]; ring
  · have a := separation mp (pos 0 2) (pos 1 2) (pos 0 0) m
    have b := separation np (pos 2 0) (pos 2 1) (pos 0 0) n
    have u := mul_lt_mul_of_pos_right a (mul_pos np (sq_pos_of_pos (pos 2 1)))
    have v := mul_lt_mul_of_pos_left b (pow_pos (pos 1 0) 3)
    have le := Int.le_of_dvd (mul_pos mp np) (content_dvd_steps bd)
    have tight : (content g:ℤ)*(g 1 2*g 2 1)^2 < (g 0 1*g 1 0)^3 := by
      calc _ ≤ (topStep g*leftStep g)*(g 1 2*g 2 1)^2 :=
                mul_le_mul_of_nonneg_right le (sq_nonneg _)
           _ = _ := by ring_nf
           _ < _ := u.trans v
           _ = _ := by ring
    have sq := pow_lt_pow_left₀ tight (mul_nonneg gp.le (sq_nonneg _)) (by decide : 2≠0)
    calc _ = k*((content g:ℤ)*(g 1 2*g 2 1)^2)^2 := by rw [eq]; ring
         _ < _ := mul_lt_mul_of_pos_left sq kp
         _ = _ := by ring

#print axioms content_dvd_steps
#print axioms centre_and_steps
#print axioms primitive_step_budget
end OMA.SemiMagicCubes.WholeSquareIdentitySteps
