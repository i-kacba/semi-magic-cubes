import RootDeterminantUpper

/-! Strict positivity of the determinant of the four adjacent mixed root differences. -/

namespace OMA.SemiMagicCubes.WholeSquareMixedMinor

open ResearchClaims RootDeterminantUpper Set

/-- Adjacent mixed difference on the root grid, with both adjacent pairs indexed by Fin 2. -/
def m {R : Type} [AddCommGroup R] (g : Grid R) (i j : Fin 2) : R :=
  g i.castSucc j.succ + g i.succ j.castSucc - g i.castSucc j.castSucc - g i.succ j.succ

def minor {R : Type} [CommRing R] (g : Grid R) : R :=
  m g 0 0 * m g 1 1 - m g 0 1 * m g 1 0

/-- Scalar mean value theorem in a form that also works for linear combinations
of the two rows of a determinant. -/
private lemma step {f f' : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (df : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) :
    ∃ t ∈ Ioo a b, f b - f a = (b-a) * f' t := by
  obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun s hs => (df s hs).continuousAt.continuousWithinAt)
    (fun s hs => df s (Ioo_subset_Icc_self hs))
  exact ⟨t, ht, by rw [eq, mul_div_cancel₀ _ (sub_pos.mpr h).ne']⟩

/-- The two columns of each derivative row share an evaluation point. -/
private lemma secant_minor (K : ℝ) {f g f' g' : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (df : ∀ t, a ≤ t → HasDerivAt f (f' t) t)
    (dg : ∀ t, a ≤ t → HasDerivAt g (g' t) t) :
    ∃ x ∈ Ioo a b, ∃ y ∈ Ioo b c,
    (f b - f a)*(g c - g b) - (g b - g a)*(f c - f b) - K*(b-a)*(c-b)*(c-a)/2 =
    (b-a)*(c-b)*(f' x*g' y - g' x*f' y - K*(y-x)) := by
  have sqd (s : ℝ) : HasDerivAt (fun t : ℝ => t^2/2) s s :=
    ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
  obtain ⟨x, hx, ex⟩ := step (f := fun t => (g c-g b)*f t-(f c-f b)*g t -
      (K*(c-b))*(((b+c)/2)*t-t^2/2))
    (f' := fun t => (g c-g b)*f' t-(f c-f b)*g' t -
      (K*(c-b))*((b+c)/2-t)) hab (by
      intro t ht
      exact ((((df t ht.1).const_mul _).sub ((dg t ht.1).const_mul _)).sub
        ((((hasDerivAt_id t).const_mul ((b+c)/2)).sub (sqd t)).const_mul _)).congr_deriv (by ring))
  obtain ⟨y, hy, ey⟩ := step (f := fun t => f' x*g t-g' x*f t - K*(t^2/2-x*t))
    (f' := fun t => f' x*g' t-g' x*f' t - K*(t-x)) hbc (by
      intro t ht
      exact ((((dg t (hab.le.trans ht.1)).const_mul _).sub
        ((df t (hab.le.trans ht.1)).const_mul _)).sub
        (((sqd t).sub ((hasDerivAt_id t).const_mul x)).const_mul K)).congr_deriv (by ring))
  refine ⟨x,hx,y,hy,?_⟩
  linear_combination ex + (b-a)*ey

/-- One scalar secant for the power on the products of opposite corners. -/
private lemma kernel_value {x X y Y : ℝ} (h : 0 < x+y) (hx : x < X) (hy : y < Y) :
    ∃ z ∈ Ioo ((x+y)*(X+Y)) ((x+Y)*(X+y)),
    Φ 2 (x+y)*Φ 2 (X+Y) - Φ 2 (x+Y)*Φ 2 (X+y) =
      (20/243)*(X-x)*(Y-y)*z^(-(8:ℝ)/3) := by
  have h1 : 0 < x+Y := by linarith
  have h2 : 0 < X+y := by linarith
  have h3 : 0 < X+Y := by linarith
  have p : (x+y)*(X+Y) < (x+Y)*(X+y) := by
    nlinarith only [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]
  obtain ⟨z,hz,eq⟩ := step (f := fun s : ℝ => s^(-(5:ℝ)/3))
    (f' := fun s : ℝ => (-(5:ℝ)/3)*s^(-(8:ℝ)/3)) p (by
      intro s hs
      have hs0 := (mul_pos h h3).trans_le hs.1
      exact (Real.hasDerivAt_rpow_const (p := -(5:ℝ)/3) (Or.inl hs0.ne')).congr_deriv
        (by norm_num))
  have φ (s : ℝ) : Φ 2 s = -(2/9)*s^(-(5:ℝ)/3) := by
    rw [Φ,P_values.2.1]; norm_num
  rw [Real.mul_rpow h.le h3.le, Real.mul_rpow h1.le h2.le] at eq
  refine ⟨z,hz,?_⟩
  simp only [φ]
  linear_combination -(4/81)*eq

/-- Product of the three pairwise spacings on an axis. -/
def delta {R : Type} [CommRing R] (a : Fin 3 → R) :=
  (a 1-a 0)*(a 2-a 1)*(a 2-a 0)

/-- Every mixed minor on strictly increasing real cube coordinates admits four
ordered evaluation points, one per interval. -/
theorem evaluation (K : ℝ) (A B : Fin 3 → ℝ) (ha : StrictMono A) (hb : StrictMono B)
    (h0 : 0 < A 0 + B 0) :
    ∃ x ∈ Ioo (A 0) (A 1), ∃ X ∈ Ioo (A 1) (A 2),
    ∃ y ∈ Ioo (B 0) (B 1), ∃ Y ∈ Ioo (B 1) (B 2),
    minor (fun i j => Φ 0 (A i + B j)) - K*delta A*delta B/4 =
      (A 1-A 0)*(A 2-A 1)*((B 1-B 0)*(B 2-B 1))*
      (Φ 2 (x+y)*Φ 2 (X+Y) - Φ 2 (x+Y)*Φ 2 (X+y) - K*(X-x)*(Y-y)) := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  let diff (j k : Fin 3) (n : ℕ) (u : ℝ) := Φ n (u + B k) - Φ n (u + B j)
  have pd (j : Fin 3) (t : ℝ) (ht : A 0 ≤ t) : 0 < t + B j :=
    h0.trans_le (add_le_add ht (hb.monotone (Fin.zero_le j)))
  have dd (j k : Fin 3) (t : ℝ) (ht : A 0 ≤ t) :
      HasDerivAt (diff j k 0) (diff j k 1 t) t :=
    ((hasDerivAt_Φ 0 (pd k t ht)).comp_add_const t (B k)).sub
      ((hasDerivAt_Φ 0 (pd j t ht)).comp_add_const t (B j))
  obtain ⟨x,hx,X,hX,er⟩ := secant_minor (K*delta B/2) (ha h01) (ha h12) (dd 0 1) (dd 1 2)
  have d (s : ℝ) (hs : A 0 ≤ s) (t : ℝ) (ht : B 0 ≤ t) :
      HasDerivAt (fun z => Φ 1 (s+z)) (Φ 2 (s+t)) t :=
    (hasDerivAt_Φ 1 (h0.trans_le (add_le_add hs ht))).comp_const_add s t
  obtain ⟨y,hy,Y,hY,ec⟩ := secant_minor (K*(X-x)) (hb h01) (hb h12) (d x hx.1.le)
    (d X ((ha h01).le.trans hX.1.le))
  refine ⟨x,hx,X,hX,y,hy,Y,hY,?_⟩
  dsimp only [diff] at er ec
  simp only [minor,m,delta, show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
    show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  unfold delta at er
  linear_combination er + ((A 1-A 0)*(A 2-A 1))*ec

private lemma delta_pos (A : Fin 3 → ℝ) (h : StrictMono A) : 0 < delta A :=
  mul_pos (mul_pos (sub_pos.mpr (h (by decide))) (sub_pos.mpr (h (by decide))))
    (sub_pos.mpr (h (by decide)))

/-- The factor left after dividing by the six gaps is the same power of a
single intermediate value for all four cells. -/
theorem normalized_evaluation (A B : Fin 3 → ℝ) (ha : StrictMono A) (hb : StrictMono B)
    (h0 : 0 < A 0+B 0) :
    ∃ z ∈ Ioo ((A 0+B 0)^2) ((A 2+B 2)^2),
      minor (fun i j => Φ 0 (A i+B j)) = 5/243*(delta A*delta B)*z^(-(8:ℝ)/3) := by
  let M := minor (fun i j => Φ 0 (A i+B j))
  let K := 4*M/(delta A*delta B)
  have DA := delta_pos A ha
  have DB := delta_pos B hb
  have cancel : K*delta A*delta B/4 = M := by dsimp [K]; field_simp
  obtain ⟨x,hx,X,hX,y,hy,Y,hY,ev⟩ := evaluation K A B ha hb h0
  have xx := hx.2.trans hX.1
  have yy := hy.2.trans hY.1
  have s0 := h0.trans (add_lt_add hx.1 hy.1)
  obtain ⟨z,hz,ke⟩ := kernel_value s0 xx yy
  have wr : 0 < (A 1-A 0)*(A 2-A 1)*((B 1-B 0)*(B 2-B 1)) :=
    mul_pos (mul_pos (sub_pos.mpr (ha (by decide))) (sub_pos.mpr (ha (by decide))))
      (mul_pos (sub_pos.mpr (hb (by decide))) (sub_pos.mpr (hb (by decide))))
  rw [cancel, show minor (fun i j => Φ 0 (A i+B j)) = M from rfl, sub_self, ke] at ev
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp ev.symm).resolve_left wr.ne')
  have Kval : K = 20/243*z^(-(8:ℝ)/3) := by
    apply mul_right_cancel₀ (mul_ne_zero (sub_pos.mpr xx).ne' (sub_pos.mpr yy).ne')
    linarith only [eq]
  have lo : (A 0+B 0)^2 < (x+y)*(X+Y) := by
    rw [sq]
    exact (mul_lt_mul_of_pos_right (add_lt_add hx.1 hy.1) h0).trans
      (mul_lt_mul_of_pos_left (add_lt_add (hx.1.trans xx) (hy.1.trans yy)) s0)
  have hi : (x+Y)*(X+y) < (A 2+B 2)^2 := by
    rw [sq]
    have h1 := add_lt_add (xx.trans hX.2) hY.2
    have h2 := add_lt_add hX.2 (yy.trans hY.2)
    exact (mul_lt_mul_of_pos_right h1 (by linarith only [s0,xx])).trans
      (mul_lt_mul_of_pos_left h2 (by linarith only [s0,h2,xx]))
  refine ⟨z,⟨lo.trans hz.1,hz.2.trans hi⟩,?_⟩
  change M = _
  rw [← cancel,Kval]
  ring

/-- Product of the three strictly positive cube differences on each axis. -/
def sixGaps {R : Type} [CommRing R] (g : Grid R) :=
  delta (fun i => (g i 0)^3) * delta (fun j => (g 0 j)^3)

/-- Formula in the original coordinates, with the intermediate value between
the sixth powers of the smallest and largest roots. -/
theorem grid_evaluation {g : Grid ℝ} (hg : SortedRootGrid g) :
    ∃ z ∈ Ioo ((g 0 0)^6) ((g 2 2)^6), minor g = 5/243*sixGaps g*z^(-(8:ℝ)/3) := by
  let A (i : Fin 3) := g i 0 ^ 3
  let B (j : Fin 3) := g 0 j ^ 3 - g 0 0 ^ 3
  have cube := (Odd.strictMono_pow (by decide : Odd 3) : StrictMono (fun z : ℝ => z^3))
  have ha : StrictMono A := fun _ _ h => cube (hg.2.2.2.1 0 h)
  have hb : StrictMono B := fun _ _ h => sub_lt_sub_right (cube (hg.2.2.1 0 h)) _
  have coord (i j : Fin 3) : A i+B j = g i j^3 := by
    dsimp [A,B]; linarith only [hg.2.2.2.2 i j]
  have h0 : 0 < A 0+B 0 := (coord 0 0) ▸ pow_pos (hg.2.1 0 0) 3
  have eq : g = fun i j => Φ 0 (A i + B j) := by
    funext i j; rw [coord, cube_root_eq (hg.2.1 i j)]
  obtain ⟨z,hz,v⟩ := normalized_evaluation A B ha hb h0
  have ds : delta A * delta B = sixGaps g := by unfold sixGaps delta; dsimp [A,B]; ring
  rw [← eq,ds] at v
  rw [coord,coord,← pow_mul,← pow_mul] at hz
  exact ⟨z,hz,v⟩

private lemma sixGaps_pos {g : Grid ℝ} (hg : SortedRootGrid g) : 0 < sixGaps g := by
  have cube := (Odd.strictMono_pow (by decide : Odd 3) : StrictMono (fun z : ℝ => z^3))
  exact mul_pos (delta_pos _ (cube.comp (hg.2.2.2.1 0))) (delta_pos _ (cube.comp (hg.2.2.1 0)))

theorem minor_pos_real {g : Grid ℝ} (hg : SortedRootGrid g) : 0 < minor g := by
  obtain ⟨z,hz,v⟩ := grid_evaluation hg
  rw [v]
  exact mul_pos (mul_pos (by norm_num) (sixGaps_pos hg))
    (Real.rpow_pos_of_pos ((pow_pos (hg.2.1 0 0) 6).trans hz.1) _)

/-- Strict two-sided archimedean estimate with the same coefficient at the two ends. -/
theorem magnitude_real {g : Grid ℝ} (hg : SortedRootGrid g) :
    243*(g 0 0)^16*minor g < 5*sixGaps g ∧ 5*sixGaps g < 243*(g 2 2)^16*minor g := by
  obtain ⟨z,hz,v⟩ := grid_evaluation hg
  have inv16 (w : ℝ) (hw : 0 < w) : (w^6)^(-(8:ℝ)/3) = (w^16)⁻¹ := by
    rw [← Real.rpow_natCast_mul hw.le, show ((6:ℕ):ℝ)*(-(8:ℝ)/3) = -16 by norm_num,
      Real.rpow_neg hw.le]
    norm_num
  have low := Real.rpow_lt_rpow_of_neg (pow_pos (hg.2.1 0 0) 6) hz.1 (show (-(8:ℝ)/3)<0 by norm_num)
  have high := Real.rpow_lt_rpow_of_neg ((pow_pos (hg.2.1 0 0) 6).trans hz.1) hz.2
    (show (-(8:ℝ)/3)<0 by norm_num)
  rw [inv16 _ (hg.2.1 0 0)] at low
  rw [inv16 _ (hg.2.1 2 2)] at high
  have c := mul_pos (show (0:ℝ)<5/243 by norm_num) (sixGaps_pos hg)
  have a : minor g < (5/243*sixGaps g)/(g 0 0)^16 := by
    rw [v,div_eq_mul_inv]; exact mul_lt_mul_of_pos_left low c
  have b : (5/243*sixGaps g)/(g 2 2)^16 < minor g := by
    rw [v,div_eq_mul_inv]; exact mul_lt_mul_of_pos_left high c
  have ls := (lt_div_iff₀ (pow_pos (hg.2.1 0 0) 16)).mp a
  have rs := (div_lt_iff₀ (pow_pos (hg.2.1 2 2) 16)).mp b
  constructor <;> linarith only [ls,rs]

private lemma sorted_cast {g : Grid ℤ} (hg : SortedRootGrid g) :
    SortedRootGrid (fun i j => (g i j : ℝ)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i k j l e
    apply hg.1
    change (g i j : ℝ) = g k l at e
    exact_mod_cast e
  · intro i j; dsimp only; exact_mod_cast hg.2.1 i j
  · intro i j k h; dsimp only; exact_mod_cast hg.2.2.1 i h
  · intro j i k h; dsimp only; exact_mod_cast hg.2.2.2.1 j h
  · intro i j; dsimp only; exact_mod_cast hg.2.2.2.2 i j

/-- Integral minor. No primitivity or lower bound on the height is required. -/
theorem minor_pos_int {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < minor g := by
  let f : Grid ℝ := fun i j => g i j
  have hf : SortedRootGrid f := sorted_cast hg
  have h := minor_pos_real hf
  unfold minor m at h ⊢
  dsimp only [f] at h
  exact_mod_cast h

theorem mixed_product_lt {g : Grid ℤ} (hg : SortedRootGrid g) :
    m g 0 1 * m g 1 0 < m g 0 0 * m g 1 1 := sub_pos.mp (minor_pos_int hg)

/-- The gap product is the existing six-factor integer invariant. -/
theorem magnitude_int {g : Grid ℤ} (hg : SortedRootGrid g) :
    243*(g 0 0)^16*minor g < 5*SixGaps.gapProduct g ∧
    5*SixGaps.gapProduct g < 243*(g 2 2)^16*minor g := by
  have eq : SixGaps.gapProduct g = sixGaps g := by
    simp only [SixGaps.gapProduct, SixGaps.gap, SixGaps.transpose, Fin.prod_univ_three,
      indexPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sixGaps,delta]
    ring
  rw [eq]
  have h := magnitude_real (sorted_cast hg)
  unfold minor m sixGaps delta at h ⊢
  dsimp only at h
  exact_mod_cast h

#print axioms evaluation
#print axioms normalized_evaluation
#print axioms grid_evaluation
#print axioms magnitude_real
#print axioms magnitude_int
#print axioms minor_pos_real
#print axioms minor_pos_int
#print axioms mixed_product_lt

end OMA.SemiMagicCubes.WholeSquareMixedMinor
