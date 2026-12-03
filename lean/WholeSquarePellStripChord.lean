import WholeSquarePellRectangle
import WitnessQuotientSection

/-! A reflected secant through the two Pell rows gives a third positive pair,
separated from the first two pairs by a growing interval of roots. -/
namespace OMA.SemiMagicCubes.WholeSquarePellStrip

open OMA.WitnessQuotientSection (chordX chordY chordLam chord_third_point)

theorem chord_pair {a t : ℚ} (ha : 200 ≤ a) (hlt : a/2 ≤ t) (hut : t ≤ a)
    (rect : a^3+(a+t+3)^3=(a+9)^3+(a+t)^3) :
    ∃ x y : ℚ, 0 < x ∧ x < y ∧ y ≤ 3*a/4+42 ∧ y^3-x^3=(a+9)^3-a^3 := by
  have ht : 0 < t := by linarith
  let den := t^2-6*t+12
  have hhalf : t^2/2 ≤ den := by
    dsimp [den]
    nlinarith only [mul_nonneg ht.le (show 0 ≤ t-12 by linarith)]
  have hden : 0 < den := (div_pos (sq_pos_of_pos ht) (by norm_num)).trans_le hhalf
  let slope := chordLam a (a+9) (a+t) (a+t+3)
  let x := -chordY a (a+9) (a+t) (a+t+3)
  let y := -chordX a (a+9) (a+t) (a+t+3)
  let N := (a+9)^2*(t-6)-a^2*t
  let e := 3*(2*a+3*t)*(t-4)/den
  have dx : (a+t)-a=t := by ring
  have dy : (a+t+3)-(a+9)=t-6 := by ring
  have delta : ((a+t+3)-(a+9))^3-((a+t)-a)^3=-18*den := by
    rw [dx,dy]
    dsimp [den]
    ring
  have hs : (6*den)*slope = -N := by
    dsimp only [slope,chordLam]
    rw [delta,dx,dy]
    change (6*den)*(3*N/(-18*den)) = -N
    field_simp [hden.ne']
    ring
  have he : den*e=3*(2*a+3*t)*(t-4) := by
    dsimp [e]
    field_simp
  have hy0 : y=-(a+slope*t) := by
    dsimp only [y,chordX,slope]
    rw [dx]
  have hx0 : x=-(a+9+slope*(t-6)) := by
    dsimp only [x,chordY,slope]
    rw [dy]
  have hy : y=a-t/2+e := by
    rw [hy0]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (6 : ℚ) ≠ 0) hden.ne')
    dsimp only [den,N] at hs he ⊢
    linear_combination (t/3)*rect - t*hs - 6*he
  have he0 : 0 ≤ e := by
    dsimp [e]
    exact div_nonneg (by
      have h₁ : 0 ≤ 2*a+3*t := by linarith
      have h₂ : 0 ≤ t-4 := by linarith
      positivity) hden.le
  have he42 : e ≤ 42 := by
    dsimp only [e]
    apply (div_le_iff₀ hden).2
    have hu : 2*a+3*t ≤ 7*t := by linarith
    have hl : 0 ≤ t-4 := by linarith
    calc
      _ ≤ 3*(7*t)*t := by gcongr <;> linarith
      _ ≤ 42*den := by nlinarith only [hhalf]
  have hylo : a/2 ≤ y := by linarith only [hy,hut,he0]
  have hyhi : y ≤ 3*a/4+42 := by linarith only [hy,hlt,he42]
  have hx : x=((t-6)/t)*y-(9+6*a/t) := by
    rw [hx0,hy0]
    field_simp [ht.ne']
    ring
  have hm : 1/2 ≤ (t-6)/t := (le_div_iff₀ ht).2 (by linarith)
  have hi : 9+6*a/t ≤ 21 := by
    have : 6*a/t ≤ 12 := (div_le_iff₀ ht).2 (by linarith)
    linarith
  have hypos : 0 < y := by linarith
  have hmul := mul_le_mul_of_nonneg_right hm hypos.le
  have xpos : 0 < x := by linarith only [hx,hmul,hylo,hi,ha]
  have hsec := chord_third_point (x1 := a) (y1 := a+9) (x2 := a+t) (y2 := a+t+3)
    rfl (by linear_combination rect)
    (by rw [delta]; exact mul_ne_zero (by norm_num) hden.ne')
  have gap : y^3-x^3=(a+9)^3-a^3 := by
    dsimp only [x,y]
    linear_combination hsec
  have cub := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  have gp : 0 < (a+9)^3-a^3 := sub_pos.mpr (cub (by linarith : a<a+9))
  rw [← gap] at gp
  exact ⟨x,y,xpos,cub.lt_iff_lt.mp (sub_pos.mp gp),hyhi,gap⟩

open WholeSquarePellRectangle

theorem span_ratio {n : ℕ} (hn : 4 ≤ n) :
    WholeSquarePellRectangle.a n ≤ 2*(WholeSquarePellRectangle.c n-WholeSquarePellRectangle.a n) ∧
    WholeSquarePellRectangle.c n-WholeSquarePellRectangle.a n ≤ WholeSquarePellRectangle.a n := by
  cases n with
  | zero => omega
  | succ n =>
    have ha : a (n+1)=2*a n+c n+6 := by simp [a,c,corners]
    have hc : c (n+1)=3*a n+2*c n+15 := by simp [a,c,corners]
    obtain ⟨h₁,h₂,_,_⟩ := growth_and_units n
    rw [ha,hc]
    omega

theorem third_rational_row (n : ℕ) (hn : 200 ≤ n) :
    ∃ x y : ℚ, 0 < x ∧ x < y ∧ y ≤ 3*(WholeSquarePellRectangle.a n : ℚ)/4+42 ∧
      y^3-x^3=(WholeSquarePellRectangle.horizontal n : ℚ) := by
  let A : ℚ := a n
  let T : ℚ := (c n : ℚ)-a n
  have ha : (200 : ℤ) ≤ a n := by have := (growth_and_units n).1; omega
  obtain ⟨hl,hu⟩ := span_ratio (by omega : 4 ≤ n)
  have lower : A ≤ 2*T := by dsimp [A,T]; exact_mod_cast hl
  have upper : T ≤ A := by dsimp [A,T]; exact_mod_cast hu
  have rect : A^3+(A+T+3)^3=(A+9)^3+(A+T)^3 := by
    have hC : A+T=(c n : ℚ) := by dsimp [A,T]; ring
    rw [show A+T+3=(A+T)+3 by ring,hC]
    dsimp [A]
    exact_mod_cast cube_rectangle n
  obtain ⟨x,y,hx,hxy,hy,hgap⟩ := chord_pair (a := A) (t := T)
    (by dsimp [A]; exact_mod_cast ha) (by linarith) upper rect
  refine ⟨x,y,hx,hxy,hy,?_⟩
  simpa only [A,WholeSquarePellRectangle.horizontal,Int.cast_sub,Int.cast_pow,Int.cast_add,Int.cast_ofNat] using hgap

#print axioms chord_pair
#print axioms span_ratio
#print axioms third_rational_row

end OMA.SemiMagicCubes.WholeSquarePellStrip
