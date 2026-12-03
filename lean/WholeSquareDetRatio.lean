import WholeSquareDetRatioConfluent

/-! The exact interior mean value for the determinant/mixed-minor pencil. -/
namespace OMA.SemiMagicCubes.WholeSquareDetRatio

open ResearchClaims RootDeterminantUpper WholeSquareMixedMinor Set

/-- The coefficient of a common translation is the mixed minor. -/
theorem determinant_translate (g : Grid ℝ) (t : ℝ) :
    (Matrix.of fun i j => g i j+t).det = (Matrix.of g).det+t*minor g := by
  simp only [Matrix.det_fin_three,Matrix.of_apply,minor,m,
    show (0 : Fin 2).castSucc=0 from rfl,show (1 : Fin 2).castSucc=1 from rfl,
    show (0 : Fin 2).succ=1 from rfl,show (1 : Fin 2).succ=2 from rfl]
  ring

/-- A zero of the translated determinant is detected at a single fully
confluent argument in the interior of the rectangle of nodes. -/
theorem shifted_zero_evaluation {A B : Fin 3 → ℝ} (ha : StrictMono A) (hb : StrictMono B)
    (start : 0 < A 0+B 0) {shift : ℝ}
    (zero : (Matrix.of fun i j => Φ 0 (A i+B j)-shift).det=0) :
    ∃ s ∈ Ioo (A 0+B 0) (A 2+B 2), 5*shift=9*Φ 0 s := by
  have a01 := ha (by decide : (0 : Fin 3) < 1)
  have a12 := ha (by decide : (1 : Fin 3) < 2)
  have b01 := hb (by decide : (0 : Fin 3) < 1)
  have b12 := hb (by decide : (1 : Fin 3) < 2)
  have pa (i : Fin 3) (y : ℝ) (hy : y ∈ Icc (B 0) (B 2)) : 0 < A i+y :=
    start.trans_le (add_le_add (ha.monotone (Fin.zero_le _)) hy.1)
  let F (n : ℕ) (y : ℝ) := Φ n (A 0+y)
  let U (n : ℕ) (y : ℝ) := Φ n (A 1+y)-Φ n (A 0+y)
  let V (n : ℕ) (y : ℝ) := Φ n (A 2+y)-Φ n (A 1+y)
  have df (i : Fin 3) (n : ℕ) (y : ℝ) (hy : y ∈ Icc (B 0) (B 2)) :
      HasDerivAt (fun y => Φ n (A i+y)) (Φ (n+1) (A i+y)) y :=
    (hasDerivAt_Φ n (pa i y hy)).comp_const_add (A i) y
  have dF (n : ℕ) (y : ℝ) (hy : y ∈ Icc (B 0) (B 2)) :
      HasDerivAt (F n) (F (n+1) y) y := df 0 n y hy
  have dU (n : ℕ) (y : ℝ) (hy : y ∈ Icc (B 0) (B 2)) :
      HasDerivAt (U n) (U (n+1) y) y := (df 1 n y hy).sub (df 0 n y hy)
  have dV (n : ℕ) (y : ℝ) (hy : y ∈ Icc (B 0) (B 2)) :
      HasDerivAt (V n) (V (n+1) y) y := (df 2 n y hy).sub (df 1 n y hy)
  have init : det3 (F 0 (B 0)-shift) (F 0 (B 1)-shift) (F 0 (B 2)-shift)
      (U 0 (B 0)) (U 0 (B 1)) (U 0 (B 2)) (V 0 (B 0)) (V 0 (B 1)) (V 0 (B 2))=0 := by
    rw [Matrix.det_fin_three] at zero
    simp only [Matrix.of_apply] at zero
    dsimp [F,U,V,det3]
    linear_combination zero
  have nonzero (y : ℝ) (hy : y ∈ Icc (B 0) (B 2)) :
      U 0 y ≠ 0 ∧ U 0 y*V 1 y-U 1 y*V 0 y ≠ 0 :=
    adjacent_comparison (pa 0 y hy) (by linarith only [a01]) (by linarith only [a12])
  obtain ⟨y,hy,yzero⟩ := confluence (h := fun y => F 0 y-shift) (u := U 0) (v := V 0)
    b01 b12 (fun y hy => (dF 0 y hy).sub_const shift) (dU 0) (dV 0) (dF 1) (dU 1) (dV 1) nonzero init
  have pos (x : ℝ) (hx : x ∈ Icc (A 0) (A 2)) : 0 < x+y :=
    start.trans_le (add_le_add hx.1 hy.1.le)
  let Q (n : ℕ) (x : ℝ) := Φ n (x+y)
  have dQ (n : ℕ) (x : ℝ) (hx : x ∈ Icc (A 0) (A 2)) :
      HasDerivAt (Q n) (Q (n+1) x) x := (hasDerivAt_Φ n (pos x hx)).comp_add_const x y
  have swapped : det3 (Q 0 (A 0)-shift) (Q 0 (A 1)-shift) (Q 0 (A 2)-shift)
      (Q 1 (A 0)) (Q 1 (A 1)) (Q 1 (A 2)) (Q 2 (A 0)) (Q 2 (A 1)) (Q 2 (A 2))=0 := by
    rw [← det3_transpose]
    dsimp [Q,det3]
    dsimp [F,U,V,det3] at yzero
    linear_combination yzero
  have comparison (x : ℝ) (hx : x ∈ Icc (A 0) (A 2)) :
      Q 1 x ≠ 0 ∧ Q 1 x*Q 3 x-Q 2 x*Q 2 x ≠ 0 := by
    simpa only [Q,pow_two] using derivative_comparison (pos x hx)
  obtain ⟨x,hx,xzero⟩ := confluence (h := fun x => Q 0 x-shift) (u := Q 1) (v := Q 2) a01 a12
    (fun x hx => (dQ 0 x hx).sub_const shift) (dQ 1) (dQ 2) (dQ 1) (dQ 2) (dQ 3) comparison swapped
  have s0 := pos x (Ioo_subset_Icc_self hx)
  dsimp [Q] at xzero
  rw [confluent_pencil s0] at xzero
  have val := (div_eq_zero_iff.mp xzero).resolve_right (pow_ne_zero _ (root_pos s0).ne')
  refine ⟨x+y,⟨add_lt_add hx.1 hy.1,add_lt_add hx.2 hy.2⟩,?_⟩
  linarith only [val]

/-- There is an interior cube argument giving the exact ratio. -/
theorem grid_ratio_evaluation {g : Grid ℝ} (hg : SortedRootGrid g) :
    ∃ s ∈ Ioo ((g 0 0)^3) ((g 2 2)^3),
      5*(Matrix.of g).det=9*Φ 0 s*minor g := by
  let A (i : Fin 3) := g i 0^3
  let B (j : Fin 3) := g 0 j^3-g 0 0^3
  have cube := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3))
  have ha : StrictMono A := fun _ _ h => cube (hg.2.2.2.1 0 h)
  have hb : StrictMono B := fun _ _ h => sub_lt_sub_right (cube (hg.2.2.1 0 h)) _
  have coord (i j : Fin 3) : A i+B j=g i j^3 := by
    dsimp [A,B]
    linarith only [hg.2.2.2.2 i j]
  have first : 0 < A 0+B 0 := by rw [coord]; exact pow_pos (hg.2.1 0 0) 3
  let shift := (Matrix.of g).det/minor g
  have inv : shift*minor g=(Matrix.of g).det := div_mul_cancel₀ _ (minor_pos_real hg).ne'
  have fun_eq : (fun i j => Φ 0 (A i+B j)-shift) = fun i j => g i j+(-shift) := by
    funext i j
    rw [coord,cube_root_eq (hg.2.1 i j),sub_eq_add_neg]
  have zero : (Matrix.of fun i j => Φ 0 (A i+B j)-shift).det=0 := by
    rw [fun_eq,determinant_translate]
    linear_combination -inv
  obtain ⟨s,hs,val⟩ := shifted_zero_evaluation ha hb first zero
  rw [coord,coord] at hs
  refine ⟨s,hs,?_⟩
  linear_combination minor g*val-5*inv

/-- The two strict endpoint constants hold for all sorted positive real
additive cube grids, without integrality or any restrictions on the gaps. -/
theorem grid_ratio_bounds {g : Grid ℝ} (hg : SortedRootGrid g) :
    9*g 0 0*minor g < 5*(Matrix.of g).det ∧
    5*(Matrix.of g).det < 9*g 2 2*minor g := by
  obtain ⟨s,hs,eq⟩ := grid_ratio_evaluation hg
  have a := hg.2.1 0 0
  have Z := hg.2.1 2 2
  have lo := root_strict (pow_pos a 3) hs.1
  have hi := root_strict ((pow_pos a 3).trans hs.1) hs.2
  rw [cube_root_eq a] at lo
  rw [cube_root_eq Z] at hi
  rw [eq]
  exact ⟨mul_lt_mul_of_pos_right (by linarith only [lo]) (minor_pos_real hg),
    mul_lt_mul_of_pos_right (by linarith only [hi]) (minor_pos_real hg)⟩

/-- The archimedean interval for the linear combination used with congruences. -/
theorem pencil_bounds {g : Grid ℝ} (hg : SortedRootGrid g) (r : ℝ) :
    9*(g 0 0-r)*minor g < 5*(Matrix.of g).det-9*r*minor g ∧
    5*(Matrix.of g).det-9*r*minor g < 9*(g 2 2-r)*minor g := by
  obtain ⟨lo,hi⟩ := grid_ratio_bounds hg
  constructor <;> nlinarith only [lo,hi]

#print axioms determinant_translate
#print axioms shifted_zero_evaluation
#print axioms grid_ratio_evaluation
#print axioms grid_ratio_bounds
#print axioms pencil_bounds

end OMA.SemiMagicCubes.WholeSquareDetRatio
