import WholeSquareHeronTraceGapHeight
import AdditiveGrid

/-! Orthogonal cube gaps and unrestricted support for linked trace gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronGapCount

open WholeSquareUnitaryCubes (I first second third)
open WholeSquareUnitaryScale (ZTable)
open WholeSquareUnitaryScaleLocal (pair)
open WholeSquareRarityCornerProduct (Physical height height_attained)
open WholeSquareHeronTraceGapHeight (gap gap_budgets)

private theorem cube_mono : StrictMono (fun x : ℤ => x ^ 3) :=
  Odd.strictMono_pow (by decide : Odd 3)

private theorem square_lt_abs_cube_gap {a b : ℤ} (ap : 0 < a) (bp : 0 < b)
    (ne : a ≠ b) : a^2 < |a^3-b^3| := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [abs_of_neg (sub_neg.mpr (cube_mono lt)),neg_sub]
    exact (pow_le_pow_left₀ ap.le lt.le 2).trans_lt (AxialSearch.square_lt_cube_gap ap lt)
  · rw [abs_of_pos (sub_pos.mpr (cube_mono gt))]
    exact AxialSearch.square_lt_cube_gap bp gt

private theorem reindex {g : ZTable} {S : ℤ} (h : Physical g S) (r c : Equiv.Perm I) :
    Physical (fun i j => g (r i) (c j)) S :=
  ⟨fun i j => h.pos (r i) (c j), fun _ _ _ _ e =>
    ⟨r.injective (h.distinct e).1, c.injective (h.distinct e).2⟩,
    fun i => (Equiv.sum_comp c (fun j => g (r i) j ^ 3)).trans (h.rows _),
    fun j => (Equiv.sum_comp r (fun i => g i (c j) ^ 3)).trans (h.cols _)⟩

private theorem positioned_product_bound {g : ZTable} {S U : ℤ} (h : Physical g S)
    (up : 0 ≤ U) (us : U^3 ≤ S) (a₁ : g 0 1 ≤ g 0 0) (a₂ : g 1 0 ≤ g 0 0)
    (a₃ : g 1 1 ≤ g 0 0) :
    U^4 < 1024 * max ((g 0 0*g 1 0)^3) ((g 0 1*g 1 1)^3) := by
  let A := g 0 0
  let a := g 1 0
  let x := g 0 1
  let y := g 1 1
  let e := g 0 2
  let f := g 1 2
  let p := g 2 0
  let q := g 2 1
  let l := g 2 2
  change x ≤ A at a₁
  change a ≤ A at a₂
  change y ≤ A at a₃
  change U^4 < 1024 * max ((A*a)^3) ((x*y)^3)
  have Ap : 0 < A := h.pos _ _
  have ap : 0 < a := h.pos _ _
  have xp : 0 < x := h.pos _ _
  have yp : 0 < y := h.pos _ _
  have ep : 0 < e := h.pos _ _
  have fp : 0 < f := h.pos _ _
  have pp : 0 < p := h.pos _ _
  have qp : 0 < q := h.pos _ _
  have lp : 0 < l := h.pos _ _
  have r₀ : A^3+x^3+e^3=S := by simpa only [Fin.sum_univ_three] using h.rows 0
  have r₁ : a^3+y^3+f^3=S := by simpa only [Fin.sum_univ_three] using h.rows 1
  have r₂ : p^3+q^3+l^3=S := by simpa only [Fin.sum_univ_three] using h.rows 2
  have c₀ : A^3+a^3+p^3=S := by simpa only [Fin.sum_univ_three] using h.cols 0
  have c₁ : x^3+y^3+q^3=S := by simpa only [Fin.sum_univ_three] using h.cols 1
  have Aq : A^3-q^3=y^3-e^3 := by linarith only [r₀,c₁]
  have el : e^3+l^3=a^3+y^3 := by linarith only [r₀,r₂,c₀,c₁]
  have fq : f^3-q^3=x^3-a^3 := by linarith only [r₁,c₁]
  have pe : p^3-e^3=x^3-a^3 := by linarith only [r₀,c₀]
  have Slt : S < 4*A^3 := by
    linarith only [r₂,c₀,c₁,pow_pos lp 3,cube_mono.monotone a₁,
      cube_mono.monotone a₂,cube_mono.monotone a₃]
  have Ult : U < 2*A := cube_mono.lt_iff_lt.mp (by nlinarith only [Slt,us,pow_pos Ap 3])
  have U₄ : U^4 < 16*A^4 := by
    simpa only [mul_pow, show (2:ℤ)^4=16 by decide] using
      pow_lt_pow_left₀ Ult up (by decide : (4:ℕ) ≠ 0)
  suffices A^4 ≤ 64*max ((A*a)^3) ((x*y)^3) by linarith only [U₄,this]
  have Aone : 1 ≤ A := by omega
  have A₂ : A ≤ A^2 := by simpa using pow_le_pow_right₀ Aone (by decide : 1 ≤ 2)
  have A₄ : A^3 ≤ A^4 := pow_le_pow_right₀ Aone (by decide)
  by_cases large : A ≤ 64*a^3
  · have t := mul_le_mul_of_nonneg_left large (pow_nonneg Ap.le 3)
    have v := le_max_left ((A*a)^3) ((x*y)^3)
    nlinarith only [t,v]
  have asm : 64*a^3 < A := lt_of_not_ge large
  have absA := square_lt_abs_cube_gap Ap qp (show A ≠ q from
    fun hEq => (by decide : (0:I) ≠ 2) (h.distinct hEq).1)
  rw [Aq] at absA
  have ay : A^2 < a^3+y^3 := absA.trans_le (abs_le.mpr
    ⟨by linarith only [el,pow_pos lp 3,pow_pos yp 3],
      by linarith only [pow_pos ep 3,pow_pos ap 3]⟩)
  have ylarge : A^2 < 2*y^3 := by linarith only [ay,A₂,asm,pow_pos ap 3]
  have finish (bound : A^4 ≤ 64*(x*y)^3) : A^4 ≤ 64*max ((A*a)^3) ((x*y)^3) :=
    bound.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by decide))
  apply finish
  by_cases qlarge : A ≤ 2*q
  · have bq := square_lt_abs_cube_gap qp fp (show q ≠ f from
      fun hEq => (by decide : (2:I) ≠ 1) (h.distinct hEq).1)
    rw [abs_sub_comm,fq] at bq
    have qcap : |x^3-a^3| ≤ x^3+a^3 := abs_le.mpr
      ⟨by linarith only [pow_pos xp 3],by linarith only [pow_pos ap 3]⟩
    have xx : q^2 < x^3+a^3 := bq.trans_le qcap
    have qq : A^2 ≤ 4*q^2 := by nlinarith only [pow_le_pow_left₀ Ap.le qlarge 2]
    have xlarge : A^2 < 8*x^3 := by linarith only [xx,qq,A₂,asm,pow_pos ap 3]
    have v : (A^2)*(A^2) < (8*x^3)*(2*y^3) := by gcongr
    have w : 0 ≤ (x*y)^3 := pow_nonneg (mul_pos xp yp).le 3
    nlinarith only [v,w]
  · have cq := cube_mono (lt_of_not_ge qlarge : 2*q < A)
    have yc : A^3 < 2*y^3 := by nlinarith only [cq,Aq,pow_pos ep 3,pow_pos Ap 3]
    have Y : A < 2*y := cube_mono.lt_iff_lt.mp (by nlinarith only [yc,pow_pos yp 3])
    have yy : A^2 < 4*y^2 := by
      nlinarith only [pow_lt_pow_left₀ Y Ap.le (by decide : (2:ℕ) ≠ 0)]
    have byy := square_lt_abs_cube_gap yp lp (show y ≠ l from
      fun hEq => (by decide : (1:I) ≠ 2) (h.distinct hEq).1)
    rw [show y^3-l^3=e^3-a^3 by linarith only [el]] at byy
    have ye : y^2 < e^3+a^3 := by
      exact byy.trans_le (abs_le.mpr
        ⟨by linarith only [pow_pos ep 3],by linarith only [pow_pos ap 3]⟩)
    have ee : A^2 < 8*e^3 := by linarith only [ye,yy,A₂,asm,pow_pos ap 3]
    have es := pow_lt_pow_left₀ ee (sq_nonneg A) (by decide : (2:ℕ) ≠ 0)
    have elarge : A < 8*e^2 := cube_mono.lt_iff_lt.mp
      (by nlinarith only [es,A₄,pow_pos ep 6])
    have bep := square_lt_abs_cube_gap ep pp (show e ≠ p from
      fun hEq => (by decide : (0:I) ≠ 2) (h.distinct hEq).1)
    rw [abs_sub_comm,pe] at bep
    have ex : e^2 < x^3+a^3 := by
      exact bep.trans_le (abs_le.mpr
        ⟨by linarith only [pow_pos xp 3],by linarith only [pow_pos ap 3]⟩)
    have xx : A < 16*x^3 := by linarith only [ex,elarge,asm,pow_pos ap 3]
    have v : A*(A^3) < (16*x^3)*(2*y^3) := by gcongr
    have w : 0 ≤ (x*y)^3 := pow_nonneg (mul_pos xp yp).le 3
    nlinarith only [v,w]

private theorem first_product_bound {g : ZTable} {S U : ℤ} (h : Physical g S)
    (up : 0 ≤ U) (us : U^3 ≤ S) :
    U^4 < 1024 * max ((g 0 0*g 1 0)^3) ((g 0 1*g 1 1)^3) := by
  have choose :
      (g 0 1 ≤ g 0 0 ∧ g 1 0 ≤ g 0 0 ∧ g 1 1 ≤ g 0 0) ∨
      (g 0 0 ≤ g 0 1 ∧ g 1 1 ≤ g 0 1 ∧ g 1 0 ≤ g 0 1) ∨
      (g 1 1 ≤ g 1 0 ∧ g 0 0 ≤ g 1 0 ∧ g 0 1 ≤ g 1 0) ∨
      (g 1 0 ≤ g 1 1 ∧ g 0 1 ≤ g 1 1 ∧ g 0 0 ≤ g 1 1) := by omega
  rcases choose with h₀ | h₁ | h₂ | h₃
  · exact positioned_product_bound h up us h₀.1 h₀.2.1 h₀.2.2
  · have v := positioned_product_bound (reindex h 1 (Equiv.swap 0 1)) up us h₁.1 h₁.2.1 h₁.2.2
    simpa only [Equiv.Perm.one_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,max_comm] using v
  · have v := positioned_product_bound (reindex h (Equiv.swap 0 1) 1) up us h₂.1 h₂.2.1 h₂.2.2
    simpa only [Equiv.Perm.one_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,mul_comm] using v
  · have v := positioned_product_bound (reindex h (Equiv.swap 0 1) (Equiv.swap 0 1)) up us
      h₃.1 h₃.2.1 h₃.2.2
    simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right,mul_comm,max_comm] using v

private def perm (i : I) : Equiv.Perm I :=
  ![1, Equiv.swap 1 2, (Equiv.swap 1 2).trans (Equiv.swap 0 1)] i

private theorem perm_first (i : I) : perm i 0 = first i := by fin_cases i <;> decide
private theorem perm_second (i : I) : perm i 1 = second i := by fin_cases i <;> decide

/-- The larger vertical paired-root product in every rectangle is at
least a constant times height to the power four-thirds. -/
theorem paired_product_budget {g : ZTable} {S : ℤ} (h : Physical g S) (r c : I) :
    (height g)^4 < 1024*max (pair g r (first c)^3) (pair g r (second c)^3) := by
  have zp : 0 ≤ height g := by obtain ⟨i,j,e⟩ := height_attained g; rw [e]; exact (h.pos _ _).le
  have zs : (height g)^3 ≤ S := by
    obtain ⟨i,j,e⟩ := height_attained g
    rw [e, ← h.rows i]
    exact Finset.single_le_sum (fun k _ => pow_nonneg (h.pos i k).le 3) (Finset.mem_univ j)
  simpa only [perm_first,perm_second,pair] using first_product_bound (reindex h (perm r) (perm c)) zp zs

/-- A nonzero gap of spacing `k` satisfies `k³ Z⁸ < 2²⁰ |L|³`. -/
theorem gap_power_budget {g : ZTable} {S : ℤ} (h : Physical g S) (r c : I)
    (nz : gap g r c ≠ 0) :
    |pair g r (first c)-pair g r (second c)|^3*(height g)^8 <
      1048576 * |gap g r c|^3 := by
  let b := pair g r (first c)
  let e := pair g r (second c)
  let q := b^2+b*e+e^2
  let k := |b-e|
  change k^3*(height g)^8 < _
  have bp : 0 < b := mul_pos (h.pos _ _) (h.pos _ _)
  have ep : 0 < e := mul_pos (h.pos _ _) (h.pos _ _)
  have kp : 0 < k := by
    apply abs_pos.mpr
    intro E
    apply nz
    change b^3-e^3 = 0
    rw [sub_eq_zero.mp E, sub_self]
  obtain ⟨_,_,id⟩ := gap_budgets h (m:=1) (by decide) (fun i j => h.pos i j) r c
  change |gap g r c| = k*q at id
  have bound := paired_product_budget h r c
  change (height g)^4 < 1024*max (b^3) (e^3) at bound
  have power (w : ℤ) (leq : w^2 ≤ q) (cap : (height g)^4 < 1024*w^3) :
      (height g)^8 < 1048576*q^3 := by
    have sq := pow_lt_pow_left₀ cap (pow_nonneg (show 0 ≤ height g by obtain ⟨i,j,E⟩ := height_attained g; rw [E]; exact (h.pos _ _).le) 4)
      (by decide : (2:ℕ) ≠ 0)
    have t := cube_mono.monotone leq
    nlinarith only [sq,t]
  have result : (height g)^8 < 1048576*q^3 := by
    rcases le_total b e with be | eb
    · rw [max_eq_right (cube_mono.monotone be)] at bound
      exact power e (by dsimp [q]; nlinarith only [mul_pos bp ep,sq_nonneg b,sq_nonneg e]) bound
    · rw [max_eq_left (cube_mono.monotone eb)] at bound
      exact power b (by dsimp [q]; nlinarith only [mul_pos bp ep,sq_nonneg b,sq_nonneg e]) bound
  rw [id]
  simpa only [mul_pow, mul_left_comm (k^3)] using mul_lt_mul_of_pos_left result (pow_pos kp 3)

/-- Positive integer pairs with step at most `H` and cube gap at most `X`
fit into the disjoint roster of these `H` step ranges. -/
theorem support_step {n k X : ℕ} (h : (n+k)^3 ≤ n^3+X) :
    k^3 ≤ X ∧ n^2 ≤ X / (3*k) ∨ k = 0 := by
  by_cases kp : k = 0
  · exact Or.inr kp
  have kk : 0 < k := Nat.pos_of_ne_zero kp
  have t : 3*k*n^2+k^3 ≤ X := by
    nlinarith only [h,Nat.zero_le (3*n*k^2)]
  exact Or.inl ⟨by omega,(Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith only [t,Nat.zero_le (k^3)])⟩

theorem inverse_sqrt_sum (H : ℕ) :
    ∑ j ∈ Finset.range H, (1 / Real.sqrt (j+1 : ℝ)) ≤ 2*Real.sqrt (H : ℝ) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hp : (0:ℝ) < H+1 := by positivity
    have hx := Real.sq_sqrt hp.le
    have hy := Real.sq_sqrt (Nat.cast_nonneg H : (0:ℝ) ≤ H)
    have hh := Real.sqrt_le_sqrt (show (H:ℝ) ≤ H+1 by linarith)
    have hp' := Real.sqrt_pos.mpr hp
    have one : (1:ℝ) ≤ 2*(Real.sqrt (H+1)-Real.sqrt H)*Real.sqrt (H+1) := by
      nlinarith only [hx,hy,sq_nonneg (Real.sqrt (H+1)-Real.sqrt H)]
    have step : 1 / Real.sqrt (H+1 : ℝ) ≤ 2*(Real.sqrt (H+1)-Real.sqrt H) :=
      (div_le_iff₀ hp').2 one
    linarith only [ih,step]

/-- Explicit upper bound for the sum of the unsigned pair-roster lengths. -/
theorem support_card_bound (X H : ℕ) :
    (↑(∑ j ∈ Finset.range H, (X / (3*(j+1))).sqrt) : ℝ) ≤
      2 * Real.sqrt ((X:ℝ)/3) * Real.sqrt H := by
  rw [Nat.cast_sum]
  have per (j : ℕ) : (↑(X / (3*(j+1))).sqrt : ℝ) ≤
      Real.sqrt ((X:ℝ)/3) * (1 / Real.sqrt (j+1 : ℝ)) := by
    let t := (X / (3*(j+1))).sqrt
    have nat : t^2*(3*(j+1)) ≤ X := (Nat.le_div_iff_mul_le (by positivity)).1
      ((Nat.le_sqrt').1 le_rfl)
    have re : (t:ℝ)^2*(3*((j:ℝ)+1)) ≤ X := by exact_mod_cast nat
    have jp : (0:ℝ) < j+1 := by positivity
    have sp := Real.sqrt_pos.mpr jp
    have prod : ((t:ℝ)*Real.sqrt (j+1 : ℝ))^2 ≤ (X:ℝ)/3 := by
      rw [mul_pow,Real.sq_sqrt jp.le]
      linarith only [re]
    have cap := Real.le_sqrt_of_sq_le prod
    change (t:ℝ) ≤ _
    rw [← div_eq_mul_one_div]
    exact (le_div_iff₀ sp).2 cap
  calc
    _ ≤ ∑ j ∈ Finset.range H, Real.sqrt ((X:ℝ)/3) * (1 / Real.sqrt (j+1 : ℝ)) :=
      Finset.sum_le_sum (fun j _ => per j)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ Real.sqrt ((X:ℝ)/3) * (2 * Real.sqrt H) :=
          mul_le_mul_of_nonneg_left (inverse_sqrt_sum H) (Real.sqrt_nonneg _)
        _ = _ := by ring

private theorem positioned_matching_bound {g : ZTable} {S T : ℤ} (h : Physical g S)
    (tp : 0 < T) (a₁ : g 0 1 ≤ g 0 0) (a₂ : g 1 0 ≤ g 0 0) (a₃ : g 1 1 ≤ g 0 0)
    (left : (g 0 0*g 1 0)^3 ≤ T^5) (right : (g 0 1*g 1 1)^3 ≤ T^5) :
    ∃ σ : Equiv.Perm I, ∀ i j, j ≠ σ i → g i j ≤ 4*T := by
  let A := g 0 0
  let a := g 1 0
  let x := g 0 1
  let y := g 1 1
  let e := g 0 2
  let f := g 1 2
  let p := g 2 0
  let q := g 2 1
  let l := g 2 2
  change x ≤ A at a₁
  change a ≤ A at a₂
  change y ≤ A at a₃
  have Ap : 0 < A := h.pos 0 0
  have ap : 0 < a := h.pos 1 0
  have xp : 0 < x := h.pos 0 1
  have yp : 0 < y := h.pos 1 1
  have ep : 0 < e := h.pos 0 2
  have fp : 0 < f := h.pos 1 2
  have pp : 0 < p := h.pos 2 0
  have qp : 0 < q := h.pos 2 1
  have lp : 0 < l := h.pos 2 2
  have r₀ : A^3+x^3+e^3=S := by simpa only [Fin.sum_univ_three] using h.rows 0
  have r₁ : a^3+y^3+f^3=S := by simpa only [Fin.sum_univ_three] using h.rows 1
  have r₂ : p^3+q^3+l^3=S := by simpa only [Fin.sum_univ_three] using h.rows 2
  have c₀ : A^3+a^3+p^3=S := by simpa only [Fin.sum_univ_three] using h.cols 0
  have c₁ : x^3+y^3+q^3=S := by simpa only [Fin.sum_univ_three] using h.cols 1
  have Aq : A^3-q^3=y^3-e^3 := by linarith only [r₀,c₁]
  have el : e^3+l^3=a^3+y^3 := by linarith only [r₀,r₂,c₀,c₁]
  have fq : f^3-q^3=x^3-a^3 := by linarith only [r₁,c₁]
  have pe : p^3-e^3=x^3-a^3 := by linarith only [r₀,c₀]
  by_cases As : A ≤ 2*T
  · have Slt : S < 4*A^3 := by
      linarith only [r₂,c₀,c₁,pow_pos lp 3,cube_mono.monotone a₁,
        cube_mono.monotone a₂,cube_mono.monotone a₃]
    refine ⟨1,fun i j _ => cube_mono.le_iff_le.mp ?_⟩
    have r : g i j ^ 3 ≤ S := by
      rw [← h.rows i]
      exact Finset.single_le_sum (fun k _ => pow_nonneg (h.pos i k).le 3) (Finset.mem_univ j)
    have a4 := cube_mono.monotone As
    nlinarith only [r,Slt,a4,pow_nonneg tp.le 3]
  have Al : 2*T < A := lt_of_not_ge As
  have Al₂ : 4*T^2 < A^2 := by
    nlinarith only [pow_lt_pow_left₀ Al (by positivity : 0 ≤ 2*T) (by decide : (2:ℕ) ≠ 0)]
  have Al₅ : 8*T^5 < A^5 := by
    nlinarith only [pow_lt_pow_left₀ Al (by positivity : 0 ≤ 2*T) (by decide : (5:ℕ) ≠ 0),
      pow_pos tp 5]
  have left' : A^3*a^3 ≤ T^5 := by simpa only [← mul_pow] using left
  have right' : x^3*y^3 ≤ T^5 := by simpa only [← mul_pow] using right
  have asmall : 8*a^3 < A^2 := by
    by_contra! bad
    have t := mul_le_mul_of_nonneg_left bad (pow_nonneg Ap.le 3)
    linarith only [Al₅,show A^5 ≤ 8*(A^3*a^3) by nlinarith only [t],left']
  have T₂ : T^2 ≤ T^3 := pow_le_pow_right₀ (by omega) (by decide)
  have small {u v : ℤ} (vT : T < v) (cap : v^3*u^3 ≤ T^5) : u^3 < T^2 := by
    by_contra! bad
    have b := mul_le_mul_of_nonneg_left bad (pow_nonneg (tp.trans vT).le 3)
    have c := mul_lt_mul_of_pos_right (cube_mono vT) (pow_pos tp 2)
    nlinarith only [b,c,cap]
  have atwo : a^3 < T^2 := small (by omega) left'
  have abe : |x^3-a^3| ≤ x^3+a^3 := abs_le.mpr
    ⟨by linarith only [pow_pos xp 3],by linarith only [pow_pos ap 3]⟩
  have qgap : q^2 < |x^3-a^3| := by
    rw [← fq,abs_sub_comm]
    exact square_lt_abs_cube_gap qp fp (fun E => (by decide : (2:I) ≠ 1) (h.distinct E).1)
  by_cases qlarge : A ≤ 2*q
  · have agap := square_lt_abs_cube_gap Ap qp (show A ≠ q from
      fun E => (by decide : (0:I) ≠ 2) (h.distinct E).1)
    rw [Aq] at agap
    have ay : A^2 < a^3+y^3 := agap.trans_le (abs_le.mpr
      ⟨by linarith only [el,pow_pos lp 3,pow_pos yp 3],
        by linarith only [pow_pos ep 3,pow_pos ap 3]⟩)
    have yy : T^2 < 2*y^3 := by linarith only [ay,asmall,Al₂,pow_pos ap 3]
    have qq : A^2 ≤ 4*q^2 := by nlinarith only [pow_le_pow_left₀ Ap.le qlarge 2]
    have xx : T^2 < 2*x^3 := by linarith only [qgap.trans_le abe,qq,asmall,Al₂]
    have small3 {u v : ℤ} (up : 0 < u) (big : T^2 < 2*v^3)
        (cap : u^3*v^3 ≤ T^5) : u^3 < 2*T^3 := by
      by_contra! bad
      have a := mul_lt_mul_of_pos_right big (pow_pos up 3)
      have b := mul_le_mul_of_nonneg_left bad (sq_nonneg T)
      nlinarith only [a,b,cap]
    have xc := small3 xp yy right'
    have yc := small3 yp xx (by simpa only [mul_comm] using right')
    have ac : a ≤ 4*T := cube_mono.le_iff_le.mp (by nlinarith only [atwo,T₂,pow_nonneg tp.le 3])
    have xcap : x ≤ 4*T := cube_mono.le_iff_le.mp (by nlinarith only [xc,pow_nonneg tp.le 3])
    have ycap : y ≤ 4*T := cube_mono.le_iff_le.mp (by nlinarith only [yc,pow_nonneg tp.le 3])
    have ec : e ≤ 4*T := cube_mono.le_iff_le.mp
      (by nlinarith only [el,atwo,T₂,yc,pow_pos lp 3,pow_nonneg tp.le 3])
    have lc : l ≤ 4*T := cube_mono.le_iff_le.mp
      (by nlinarith only [el,atwo,T₂,yc,pow_pos ep 3,pow_nonneg tp.le 3])
    have pc : p ≤ 4*T := cube_mono.le_iff_le.mp
      (by nlinarith only [el,pe,xc,yc,pow_pos lp 3,pow_nonneg tp.le 3])
    change g 1 0 ≤ 4*T at ac
    change g 0 1 ≤ 4*T at xcap
    change g 1 1 ≤ 4*T at ycap
    change g 0 2 ≤ 4*T at ec
    change g 2 2 ≤ 4*T at lc
    change g 2 0 ≤ 4*T at pc
    refine ⟨Equiv.swap 1 2,fun i j ne => ?_⟩
    fin_cases i <;> fin_cases j <;> first | assumption | exact False.elim (ne (by decide))
  · have cq := cube_mono (lt_of_not_ge qlarge : 2*q < A)
    have yc : A < 2*y := cube_mono.lt_iff_lt.mp
      (by nlinarith only [cq,Aq,pow_pos ep 3,pow_pos Ap 3,pow_pos yp 3])
    have xtwo : x^3 < T^2 := small (v:=y) (by omega) (by simpa only [mul_comm] using right')
    have gx : |x^3-a^3| < T^2 := abs_lt.mpr
      ⟨by linarith only [atwo,pow_pos xp 3],by linarith only [xtwo,pow_pos ap 3]⟩
    have bound {u : ℤ} (hs : u^2 < T^2) : u ≤ 4*T := by
      have ul : u < T := lt_of_not_ge fun E => (not_lt_of_ge (pow_le_pow_left₀ tp.le E 2)) hs
      omega
    have ac : a ≤ 4*T := cube_mono.le_iff_le.mp (by nlinarith only [atwo,T₂,pow_nonneg tp.le 3])
    have xcap : x ≤ 4*T := cube_mono.le_iff_le.mp (by nlinarith only [xtwo,T₂,pow_nonneg tp.le 3])
    have fc : f ≤ 4*T := bound (lt_trans (by
      rw [← fq]; exact square_lt_abs_cube_gap fp qp (fun E => (by decide : (1:I) ≠ 2) (h.distinct E).1)) gx)
    have qc : q ≤ 4*T := bound (qgap.trans gx)
    have ec : e ≤ 4*T := bound (lt_trans (by
      rw [← pe,abs_sub_comm]
      exact square_lt_abs_cube_gap ep pp (fun E => (by decide : (0:I) ≠ 2) (h.distinct E).1)) gx)
    have pc : p ≤ 4*T := bound (lt_trans (by
      rw [← pe]; exact square_lt_abs_cube_gap pp ep (fun E => (by decide : (2:I) ≠ 0) (h.distinct E).1)) gx)
    change g 1 0 ≤ 4*T at ac
    change g 0 1 ≤ 4*T at xcap
    change g 1 2 ≤ 4*T at fc
    change g 2 1 ≤ 4*T at qc
    change g 0 2 ≤ 4*T at ec
    change g 2 0 ≤ 4*T at pc
    refine ⟨1,fun i j ne => ?_⟩
    fin_cases i <;> fin_cases j <;> first | assumption | exact False.elim (ne (by decide))

private theorem restore_matching {g : ZTable} {B : ℤ} {r c : Equiv.Perm I}
    (h : ∃ σ : Equiv.Perm I, ∀ i j, j ≠ σ i → g (r i) (c j) ≤ B) :
    ∃ σ : Equiv.Perm I, ∀ i j, j ≠ σ i → g i j ≤ B := by
  obtain ⟨σ,hs⟩ := h
  refine ⟨(r.symm.trans σ).trans c,fun i j ne => ?_⟩
  have w : c.symm j ≠ σ (r.symm i) := fun Eq => ne (by simpa only
    [Equiv.apply_symm_apply,Equiv.trans_apply] using congrArg c Eq)
  simpa only [Equiv.apply_symm_apply] using hs (r.symm i) (c.symm j) w

private theorem first_matching_bound {g : ZTable} {S T : ℤ} (h : Physical g S) (tp : 0 < T)
    (l : (g 0 0*g 1 0)^3 ≤ T^5) (u : (g 0 1*g 1 1)^3 ≤ T^5) :
    ∃ σ : Equiv.Perm I, ∀ i j, j ≠ σ i → g i j ≤ 4*T := by
  have choose :
      (g 0 1 ≤ g 0 0 ∧ g 1 0 ≤ g 0 0 ∧ g 1 1 ≤ g 0 0) ∨
      (g 0 0 ≤ g 0 1 ∧ g 1 1 ≤ g 0 1 ∧ g 1 0 ≤ g 0 1) ∨
      (g 1 1 ≤ g 1 0 ∧ g 0 0 ≤ g 1 0 ∧ g 0 1 ≤ g 1 0) ∨
      (g 1 0 ≤ g 1 1 ∧ g 0 1 ≤ g 1 1 ∧ g 0 0 ≤ g 1 1) := by omega
  rcases choose with h₀ | h₁ | h₂ | h₃
  · exact positioned_matching_bound h tp h₀.1 h₀.2.1 h₀.2.2 l u
  · exact restore_matching (r:=1) (c:=Equiv.swap 0 1)
      (positioned_matching_bound (reindex h 1 (Equiv.swap 0 1)) tp h₁.1 h₁.2.1 h₁.2.2 u l)
  · exact restore_matching (r:=Equiv.swap 0 1) (c:=1)
      (positioned_matching_bound (reindex h (Equiv.swap 0 1) 1) tp h₂.1 h₂.2.1 h₂.2.2
        (by simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.Perm.one_apply,mul_comm] using l)
        (by simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.Perm.one_apply,mul_comm] using u))
  · exact restore_matching (r:=Equiv.swap 0 1) (c:=Equiv.swap 0 1)
      (positioned_matching_bound (reindex h (Equiv.swap 0 1) (Equiv.swap 0 1)) tp h₃.1 h₃.2.1 h₃.2.2
        (by simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right,mul_comm] using u)
        (by simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right,mul_comm] using l))

/-- Two paired products with cubes at most `T^5` force six roots at most
`4T` off one physical permutation, for every rectangle placement. -/
theorem paired_matching_bound {g : ZTable} {S T : ℤ} (h : Physical g S) (tp : 0 < T)
    (r c : I) (left : pair g r (first c)^3 ≤ T^5) (right : pair g r (second c)^3 ≤ T^5) :
    ∃ σ : Equiv.Perm I, ∀ i j, j ≠ σ i → g i j ≤ 4*T := by
  apply restore_matching (r:=perm r) (c:=perm c)
  apply first_matching_bound (reindex h (perm r) (perm c)) tp
  · simpa only [perm_first,perm_second,pair] using left
  · simpa only [perm_first,perm_second,pair] using right

/-- A physical permutation is a whole coordinate line in the additive chart. -/
theorem matching_is_additive_line : ∀ σ : Equiv.Perm I,
    (∃ i : I, ∀ j, (cell (j,σ j)).1 = i) ∨ (∃ i : I, ∀ j, (cell (j,σ j)).2 = i) := by
  decide +kernel

/-- Entire complementary additive strip from a polynomial gap cap. -/
theorem gap_additive_strip {g : ZTable} {S T : ℤ} (h : Physical g S) (tp : 0 < T)
    (r c : I) (nz : gap g r c ≠ 0)
    (bound : |gap g r c|^3 ≤ |pair g r (first c)-pair g r (second c)|^3*T^10) :
    let root (i j : I) := g (cell.symm (i,j)).1 (cell.symm (i,j)).2
    (∃ i : I, ∀ a s, a ≠ i → root a s ≤ 4*T) ∨ (∃ j : I, ∀ a s, s ≠ j → root a s ≤ 4*T) := by
  let b := pair g r (first c)
  let e := pair g r (second c)
  let q := b^2+b*e+e^2
  let k := |b-e|
  change |gap g r c|^3 ≤ k^3*T^10 at bound
  have bp : 0 < b := mul_pos (h.pos _ _) (h.pos _ _)
  have ep : 0 < e := mul_pos (h.pos _ _) (h.pos _ _)
  have kp : 0 < k := by
    apply abs_pos.mpr
    intro E
    apply nz
    change b^3-e^3 = 0
    rw [sub_eq_zero.mp E, sub_self]
  obtain ⟨_,_,id⟩ := gap_budgets h (m:=1) (by decide) (fun i j => h.pos i j) r c
  change |gap g r c| = k*q at id
  rw [id,mul_pow] at bound
  have qcap := le_of_mul_le_mul_left bound (pow_pos kp 3)
  have cube_cap (w : ℤ) (lo : w^2 ≤ q) : w^3 ≤ T^5 := by
    by_contra! hi
    have a := pow_lt_pow_left₀ hi (pow_nonneg tp.le 5) (by decide : (2:ℕ) ≠ 0)
    nlinarith only [a,cube_mono.monotone lo,qcap]
  have bc : b^3 ≤ T^5 := cube_cap b (by dsimp [q]; nlinarith only [mul_pos bp ep,sq_nonneg e])
  have ec : e^3 ≤ T^5 := cube_cap e (by dsimp [q]; nlinarith only [mul_pos bp ep,sq_nonneg b])
  obtain ⟨σ,hs⟩ := paired_matching_bound h tp r c bc ec
  rcases matching_is_additive_line σ with ⟨i,hi⟩ | ⟨j,hj⟩
  · refine Or.inl ⟨i,fun a s ne => hs _ _ ?_⟩
    let p := cell.symm (a,s)
    have ap : (cell p).1 = a := congrArg Prod.fst (cell.apply_symm_apply (a,s))
    change p.2 ≠ σ p.1
    intro Eq
    apply ne
    rw [← ap,show p = (p.1,σ p.1) from Prod.ext rfl Eq]
    exact hi p.1
  · refine Or.inr ⟨j,fun a s ne => hs _ _ ?_⟩
    let p := cell.symm (a,s)
    have sp : (cell p).2 = s := congrArg Prod.snd (cell.apply_symm_apply (a,s))
    change p.2 ≠ σ p.1
    intro Eq
    apply ne
    rw [← sp,show p = (p.1,σ p.1) from Prod.ext rfl Eq]
    exact hj p.1

/-- The exact elementary factor used for the common-factor filter. -/
theorem inverse_square_sum (Q N : ℕ) (qp : 0 < Q) :
    ∑ j ∈ Finset.range N, 1 / ((Q:ℝ)+j)^2 ≤ 2/(Q:ℝ)-2/((Q:ℝ)+N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    let a : ℝ := (Q:ℝ)+N
    have qone : (1:ℝ) ≤ Q := by exact_mod_cast qp
    have aone : 1 ≤ a := by dsimp [a]; linarith only [qone, (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    have ap : 0 < a := by linarith only [aone]
    have ap' : 0 < a+1 := by linarith only [ap]
    have step : 1/a^2 ≤ 2/a-2/(a+1) := by
      have eq : 2/a-2/(a+1) = 2/(a*(a+1)) := by
        field_simp [ap.ne',ap'.ne']
        ring
      rw [eq]
      exact (div_le_div_iff₀ (pow_pos ap 2) (mul_pos ap ap')).2
        (by nlinarith only [mul_nonneg ap.le (sub_nonneg.mpr aone)])
    change _ + 1/a^2 ≤ 2/(Q:ℝ)-2/((Q:ℝ)+(N+1))
    rw [← add_assoc]
    linarith only [ih,step]

#print axioms gap_additive_strip
#print axioms inverse_square_sum

#print axioms paired_matching_bound
#print axioms matching_is_additive_line

#print axioms paired_product_budget
#print axioms gap_power_budget
#print axioms support_step
#print axioms inverse_sqrt_sum
#print axioms support_card_bound

end OMA.SemiMagicCubes.WholeSquareHeronGapCount
