import WholeSquareEightGapContent

namespace OMA.SemiMagicCubes.WholeSquareEightGapContent

open Finset RationalGapDenominator

private def Clears (x : Fin 8 → ℚ) (L : ℕ) : Prop :=
  0 < L ∧ ∃ y : Fin 8 → ℤ, ∀ i, (y i : ℚ) = (L : ℚ)*x i

private theorem clears_exists (x : Fin 8 → ℚ) : ∃ L, Clears x L := by
  let L : ℕ := ∏ i, (x i).den
  refine ⟨L,Finset.prod_pos (fun i _ => (x i).den_pos),?_⟩
  have clear (i : Fin 8) : ∃ z : ℤ, (z : ℚ) = (L : ℚ)*x i := by
    obtain ⟨k,hk⟩ : (x i).den ∣ L :=
      Finset.dvd_prod_of_mem _ (mem_univ i)
    refine ⟨(x i).num*k,?_⟩
    push_cast
    rw [← Rat.mul_den_eq_num, hk]
    push_cast
    ring
  choose y hy using clear
  exact ⟨y,hy⟩

/-- Two coprime integral anchors force the least integer clearing scale
to give a primitive vector. -/
theorem primitive_clear {x : Fin 8 → ℚ} {A B : ℤ}
    (a : x 0=(A : ℚ)) (b : x 1=(B : ℚ)) (cop : IsCoprime A B) :
    ∃ L : ℤ, 0 < L ∧ ∃ y : Fin 8 → ℤ, Primitive y ∧
      ∀ i, (y i : ℚ) = (L : ℚ)*x i := by
  classical
  let L := Nat.find (clears_exists x)
  obtain ⟨hL,y,hy⟩ : Clears x L := Nat.find_spec (clears_exists x)
  refine ⟨L,by exact_mod_cast hL,y,?_,by simpa using hy⟩
  intro p hp all
  have ya : y 0 = (L : ℤ)*A := by have := hy 0; rw [a] at this; exact_mod_cast this
  have yb : y 1 = (L : ℤ)*B := by have := hy 1; rw [b] at this; exact_mod_cast this
  obtain ⟨u,v,uv⟩ := cop
  have e : (L : ℤ) = u*(y 0)+v*(y 1) := by
    rw [ya,yb]
    linear_combination -(L : ℤ)*uv
  have pL : p ∣ L := by
    have d : (p : ℤ) ∣ (L : ℤ) := by
      rw [e]
      exact dvd_add ((all 0).mul_left _) ((all 1).mul_left _)
    exact_mod_cast d
  have small : Clears x (L/p) := by
    refine ⟨Nat.div_pos (Nat.le_of_dvd hL pL) hp.pos,fun i => y i/(p : ℤ),?_⟩
    intro i
    apply mul_right_cancel₀ (show (p : ℚ) ≠ 0 by exact_mod_cast hp.ne_zero)
    have left : ((y i/(p : ℤ) : ℤ) : ℚ)*(p : ℚ)=(y i : ℚ) := by
      exact_mod_cast Int.ediv_mul_cancel (all i)
    have right : ((L/p : ℕ) : ℚ)*(p : ℚ)=(L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel pL
    rw [left, mul_right_comm, right, hy]
  exact (not_lt_of_ge (Nat.find_min' (clears_exists x) small)) (Nat.div_lt_self hL hp.one_lt)

theorem compatible_scale {x : Fin 8 → ℚ} {y : Fin 8 → ℤ} {L : ℤ}
    (hy : ∀ i, (y i : ℚ) = (L : ℚ)*x i) (hx : Compatible x) :
    Compatible y := by
  obtain ⟨box,row,col⟩ := hx
  refine ⟨?_,?_,?_⟩ <;> apply Int.cast_injective (α := ℚ) <;> push_cast <;> rw [hy,hy,hy,hy]
  · linear_combination (L : ℚ)^3*box
  · linear_combination (L : ℚ)^3*row
  · linear_combination (L : ℚ)^3*col

theorem gaps_scale {x : Fin 8 → ℚ} {y : Fin 8 → ℤ} {L : ℤ}
    (hy : ∀ i, (y i : ℚ) = (L : ℚ)*x i) (i : Fin 6) :
    ((gaps y i : ℤ) : ℚ) = (L : ℚ)^3*gaps x i := by
  fin_cases i <;> simp [gaps, Int.cast_sub, Int.cast_pow, hy] <;> ring

/-- Any prime of a common gap divisor is disjoint from the dilation of
the original rectangle. Cancelling it recovers the original two gaps. -/
theorem pell_inert_content_one {n : ℕ} {y : Fin 8 → ℤ} {L q : ℤ}
    (hy : Compatible y) (prim : Primitive y)
    (a : y 0=L*WholeSquarePellRectangle.a n)
    (b : y 1=L*(WholeSquarePellRectangle.a n+9))
    (c : y 2=L*WholeSquarePellRectangle.c n)
    (hq : 0 < q) (support : WholeSquarePellRectangle.InertSupported q)
    (divides : ∀ j, q ∣ gaps y j) : q=1 := by
  have cop : IsCoprime q L := by
    apply isCoprime_of_primes
    intro p hp hpq pL
    exact base_unit hy prim hp (fun i => hpq.trans (divides i)) (by rw [a]; exact pL.mul_right _)
  have hH := divides 0
  have hV := divides 3
  have hor : gaps y 0=L^3*WholeSquarePellRectangle.horizontal n := by
    simp [gaps,a,b,WholeSquarePellRectangle.horizontal]
    ring
  have vert : gaps y 3=L^3*WholeSquarePellRectangle.vertical n := by
    simp [gaps,a,c,WholeSquarePellRectangle.vertical]
    ring
  rw [hor,mul_comm] at hH
  rw [vert,mul_comm] at hV
  exact WholeSquarePellRectangle.inert_divisor_eq_one n q hq support
    ((cop.pow_right).dvd_of_dvd_mul_right hH) ((cop.pow_right).dvd_of_dvd_mul_right hV)

#print axioms primitive_clear
#print axioms compatible_scale
#print axioms gaps_scale
#print axioms pell_inert_content_one

end OMA.SemiMagicCubes.WholeSquareEightGapContent
