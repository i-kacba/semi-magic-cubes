import WholeSquareSharpMixedAreaKernel
import WholeSquareMixedHeight

/-! A sharp mixed-area bound from the weighted secants of the cube-root kernel. -/
namespace OMA.SemiMagicCubes.WholeSquareSharpMixedArea

open ResearchClaims RootDeterminantUpper Set WholeSquareMixedMinor
open WholeSquareMixedDistortion (mixed_pos mixed_sum outside)

private theorem step {f f' : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (df : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) :
    ∃ t ∈ Ioo a b, f b-f a=(b-a)*f' t := by
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun s hs => (df s hs).continuousAt.continuousWithinAt)
    (fun s hs => df s (Ioo_subset_Icc_self hs))
  exact ⟨t,ht,by rw [eq,mul_div_cancel₀ _ (sub_pos.mpr h).ne']⟩

/-- Both terms share one evaluation point per interval.
The weight is held fixed in both applications of the mean value theorem. -/
private theorem weighted_secant (w : ℝ) {f g f' g' : ℝ → ℝ} {a b c : ℝ}
    (ab : a < b) (bc : b < c)
    (df : ∀ t, a ≤ t → HasDerivAt f (f' t) t)
    (dg : ∀ t, a ≤ t → HasDerivAt g (g' t) t) :
    ∃ x ∈ Ioo a b, ∃ y ∈ Ioo b c,
    w*(f b-f a)*(g c-g b)-(g b-g a)*(f c-f b) =
      (b-a)*(c-b)*(w*f' x*g' y-g' x*f' y) := by
  obtain ⟨x,hx,ex⟩ := step (f := fun t => (w*(g c-g b))*f t-(f c-f b)*g t)
    (f' := fun t => (w*(g c-g b))*f' t-(f c-f b)*g' t) ab (by
      intro t ht
      exact ((df t ht.1).const_mul _).sub ((dg t ht.1).const_mul _))
  obtain ⟨y,hy,ey⟩ := step (f := fun t => (w*f' x)*g t-g' x*f t)
    (f' := fun t => (w*f' x)*g' t-g' x*f' t) bc (by
      intro t ht
      exact ((dg t (ab.le.trans ht.1)).const_mul _).sub
        ((df t (ab.le.trans ht.1)).const_mul _))
  exact ⟨x,hx,y,hy,by linear_combination ex+(b-a)*ey⟩

private theorem weighted_evaluation (w : ℝ) (A B : Fin 3 → ℝ)
    (ha : StrictMono A) (hb : StrictMono B) (h0 : 0 < A 0+B 0) :
    let f : Grid ℝ := fun i j => Φ 0 (A i+B j)
    ∃ x ∈ Ioo (A 0) (A 1), ∃ X ∈ Ioo (A 1) (A 2),
    ∃ y ∈ Ioo (B 0) (B 1), ∃ Y ∈ Ioo (B 1) (B 2),
      w*m f 0 0*m f 1 1-m f 0 1*m f 1 0 =
        (A 1-A 0)*(A 2-A 1)*((B 1-B 0)*(B 2-B 1))*
          (w*Φ 2 (x+y)*Φ 2 (X+Y)-Φ 2 (x+Y)*Φ 2 (X+y)) := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  let diff (j k : Fin 3) (n : ℕ) (u : ℝ) := Φ n (u+B k)-Φ n (u+B j)
  have pd (j : Fin 3) (t : ℝ) (ht : A 0 ≤ t) : 0 < t+B j :=
    h0.trans_le (add_le_add ht (hb.monotone (Fin.zero_le j)))
  have dd (j k : Fin 3) (t : ℝ) (ht : A 0 ≤ t) :
      HasDerivAt (diff j k 0) (diff j k 1 t) t :=
    ((hasDerivAt_Φ 0 (pd k t ht)).comp_add_const t (B k)).sub
      ((hasDerivAt_Φ 0 (pd j t ht)).comp_add_const t (B j))
  obtain ⟨x,hx,X,hX,rows⟩ := weighted_secant w (ha h01) (ha h12) (dd 0 1) (dd 1 2)
  have d (s : ℝ) (hs : A 0 ≤ s) (t : ℝ) (ht : B 0 ≤ t) :
      HasDerivAt (fun z => Φ 1 (s+z)) (Φ 2 (s+t)) t :=
    (hasDerivAt_Φ 1 (h0.trans_le (add_le_add hs ht))).comp_const_add s t
  obtain ⟨y,hy,Y,hY,cols⟩ := weighted_secant w (hb h01) (hb h12) (d x hx.1.le)
    (d X ((ha h01).le.trans hX.1.le))
  refine ⟨x,hx,X,hX,y,hy,Y,hY,?_⟩
  dsimp only [diff] at rows cols
  simp only [m, show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
    show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  linear_combination rows+((A 1-A 0)*(A 2-A 1))*cols

theorem height_real {g : Grid ℝ} (hg : SortedRootGrid g) :
    8*g 0 0*minor g < 15*(outside g)^3 := by
  let a := g 0 0
  let S := outside g
  let A (i : Fin 3) := g i 0^3-a^3
  let B (j : Fin 3) := g 0 j^3
  let w := 1-15*S/(2*a)
  have ha : 0 < a := hg.2.1 0 0
  have cube := Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)
  have aStrict : StrictMono A := by
    intro i j h
    exact sub_lt_sub_right (cube (hg.2.2.2.1 0 h)) _
  have bStrict : StrictMono B := fun _ _ h => cube (hg.2.2.1 0 h)
  have coord (i j : Fin 3) : A i+B j=g i j^3 := by
    dsimp [A,B,a]
    linarith only [hg.2.2.2.2 i j]
  have h0 : 0 < A 0+B 0 := (coord 0 0) ▸ pow_pos ha 3
  have grid : (fun i j => Φ 0 (A i+B j)) = g := by
    funext i j
    rw [coord,cube_root_eq (hg.2.1 i j)]
  have out : rectMixed (A 0) (A 2) (B 0) (B 2) = S := by
    change _ = outside g
    simp only [rectMixed,coord,cube_root_eq (hg.2.1 0 0),cube_root_eq (hg.2.1 0 2),
      cube_root_eq (hg.2.1 2 0),cube_root_eq (hg.2.1 2 2),outside]
  obtain ⟨x,hx,X,hX,y,hy,Y,hY,ev⟩ := weighted_evaluation w A B aStrict bStrict h0
  rw [grid] at ev
  have xx := hx.2.trans hX.1
  have yy := hy.2.trans hY.1
  have roots : a ≤ Φ 0 (x+y) := by
    have r := root_strict h0 (add_lt_add hx.1 hy.1)
    rw [coord,cube_root_eq ha] at r
    exact r.le
  have inside := rect_le h0 hx.1 xx hX.2 hy.1 yy hY.2
  rw [out] at inside
  have neg := weighted_kernel_neg ha (h0.trans (add_lt_add hx.1 hy.1)) xx yy roots inside
  change w*Φ 2 (x+y)*Φ 2 (X+Y)-Φ 2 (x+Y)*Φ 2 (X+y) < 0 at neg
  have widths : 0 < (A 1-A 0)*(A 2-A 1)*((B 1-B 0)*(B 2-B 1)) :=
    mul_pos (mul_pos (sub_pos.mpr (aStrict (by decide))) (sub_pos.mpr (aStrict (by decide))))
      (mul_pos (sub_pos.mpr (bStrict (by decide))) (sub_pos.mpr (bStrict (by decide))))
  have weighted : w*m g 0 0*m g 1 1-m g 0 1*m g 1 0 < 0 := by
    rw [ev]
    exact mul_neg_of_pos_of_neg widths neg
  have smaller : minor g < (15*S/(2*a))*(m g 0 0*m g 1 1) := by
    unfold minor
    dsimp only [w] at weighted
    nlinarith only [weighted]
  have ap : 0 < 2*a := by positivity
  have scaled := mul_lt_mul_of_pos_left smaller ap
  have cancel : (2*a)*(15*S/(2*a))=15*S := by rw [mul_comm,div_mul_cancel₀ _ ap.ne']
  rw [← mul_assoc (2*a) (15*S/(2*a)),cancel] at scaled
  have p (i j : Fin 2) : 0 < m g i j := mixed_pos hg i j
  have sum : m g 0 0+m g 0 1+m g 1 0+m g 1 1=S := mixed_sum g
  have sp : 0 < S := by linarith only [sum,p 0 0,p 0 1,p 1 0,p 1 1]
  have diag : 4*(m g 0 0*m g 1 1) ≤ S^2 := by
    have bound : m g 0 0+m g 1 1 ≤ S := by linarith only [sum,p 0 1,p 1 0]
    calc
      _ ≤ (m g 0 0+m g 1 1)^2 := by nlinarith only [sq_nonneg (m g 0 0-m g 1 1)]
      _ ≤ _ := pow_le_pow_left₀ (add_nonneg (p 0 0).le (p 1 1).le) bound 2
  change 8*a*minor g < 15*S^3
  calc
    _ = 4*((2*a)*minor g) := by ring
    _ < 4*((15*S)*(m g 0 0*m g 1 1)) := mul_lt_mul_of_pos_left scaled (by norm_num)
    _ = (15*S)*(4*(m g 0 0*m g 1 1)) := by ring
    _ ≤ (15*S)*S^2 := mul_le_mul_of_nonneg_left diag (by positivity)
    _ = _ := by ring

/-- The sharp mixed-area bound for sorted integral cube grids. -/
theorem height {g : Grid ℤ} (hg : SortedRootGrid g) :
    8*g 0 0*minor g < 15*(WholeSquareMixedHeight.outer g)^3 := by
  let f : Grid ℝ := fun i j => g i j
  have hf : SortedRootGrid f := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i k j l e
      apply hg.1
      change (g i j : ℝ) = g k l at e
      exact_mod_cast e
    · intro i j; dsimp [f]; exact_mod_cast hg.2.1 i j
    · intro i j k h; dsimp [f]; exact_mod_cast hg.2.2.1 i h
    · intro j i k h; dsimp [f]; exact_mod_cast hg.2.2.2.1 j h
    · intro i j; dsimp [f]; exact_mod_cast hg.2.2.2.2 i j
  have h := height_real hf
  unfold minor m outside at h
  unfold minor m WholeSquareMixedHeight.outer
  dsimp only [f] at h
  exact_mod_cast h

#print axioms height_real
#print axioms height

end OMA.SemiMagicCubes.WholeSquareSharpMixedArea
