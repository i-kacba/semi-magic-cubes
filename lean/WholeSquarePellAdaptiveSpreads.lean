import WholeSquareCubicMixedHeight
import WholeSquareRootStepProduct
import WholeSquareSimultaneousPellClose

/-! Common step content ties the four adjacent normalized spreads to the
mixed minor. The two outer strips are available for the approximation gate. -/
namespace OMA.SemiMagicCubes.WholeSquarePellAdaptiveSpreads

open ResearchClaims PrimitiveRoots WholeSquareMixedMinor WholeSquareRootStepProduct

def step (g : Grid ℤ) (j l i : Fin 3) : ℤ := g i l - g i j

def spread (g : Grid ℤ) (j l : Fin 3) : ℤ := step g j l 0 - step g j l 2

def content (g : Grid ℤ) (j l : Fin 3) : ℤ :=
  Int.gcd (step g j l 0) (Int.gcd (step g j l 1) (step g j l 2) : ℤ)

def normalizedSpread (g : Grid ℤ) (j l : Fin 3) : ℤ := spread g j l / content g j l

def transpose (g : Grid ℤ) : Grid ℤ := fun i j => g j i

def common (d₀ d₁ e₀ e₁ : ℤ) : ℤ := Int.gcd (Int.gcd d₀ d₁ : ℤ) (Int.gcd e₀ e₁ : ℤ)

def adjacentProduct (g : Grid ℤ) : ℤ :=
  normalizedSpread g 0 1 * normalizedSpread g 1 2 *
    normalizedSpread (transpose g) 0 1 * normalizedSpread (transpose g) 1 2

theorem content_pos {g : Grid ℤ} (hg : SortedRootGrid g) {j l : Fin 3} (jl : j < l) :
    0 < content g j l := by
  have p := sub_pos.mpr (hg.2.2.1 0 jl)
  unfold content
  exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (show (step g j l 0) ≠ 0 from p.ne')

theorem content_dvd_step (g : Grid ℤ) (j l i : Fin 3) : content g j l ∣ step g j l i := by
  fin_cases i
  · exact Int.gcd_dvd_left _ _
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)

theorem normalize (g : Grid ℤ) (j l : Fin 3) :
    spread g j l = content g j l * normalizedSpread g j l := by
  exact (Int.mul_ediv_cancel' (dvd_sub (content_dvd_step g j l 0) (content_dvd_step g j l 2))).symm

theorem normalized_pos {g : Grid ℤ} (hg : SortedRootGrid g) {j l : Fin 3} (jl : j < l) :
    0 < normalizedSpread g j l := by
  have h := WholeSquareParallelNoSpan.parallel_strict hg (show (0 : Fin 3) < 2 by decide) jl
  have pos : 0 < spread g j l := sub_pos.mpr h
  rw [normalize] at pos
  exact pos_of_mul_pos_right pos (content_pos hg jl).le

private theorem gcd_scaled {D k a b : ℤ} (ha : D ∣ k*a) (hb : D ∣ k*b) :
    D ∣ k * (Int.gcd a b : ℤ) := by
  rw [Int.gcd_eq_gcd_ab, show k*(a*Int.gcdA a b+b*Int.gcdB a b) =
    (k*a)*Int.gcdA a b+(k*b)*Int.gcdB a b by ring]
  exact dvd_add (ha.mul_right _) (hb.mul_right _)

private theorem common_dvd_left (d₀ d₁ e₀ e₁ : ℤ) :
    common d₀ d₁ e₀ e₁ ∣ d₀ ∧ common d₀ d₁ e₀ e₁ ∣ d₁ :=
  ⟨(Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _),
    (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _)⟩

private theorem common_dvd_right (d₀ d₁ e₀ e₁ : ℤ) :
    common d₀ d₁ e₀ e₁ ∣ e₀ ∧ common d₀ d₁ e₀ e₁ ∣ e₁ :=
  ⟨(Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _),
    (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)⟩

/-- Two paths from one horizontal content to the remaining three
contents, with the three intermediate quotients retained. -/
private theorem content_cap {a b c d x y z B C D : ℤ}
    (bp : 0 < b) (cp : 0 < c) (dp : 0 < d) (hp : 0 < common a b c d)
    (xp : 0 < x) (yp : 0 < y) (zp : 0 < z)
    (ax : a ∣ x) (az : a ∣ z) (by' : b ∣ y) (cx : c ∣ x) (cy : c ∣ y) (dz : d ∣ z)
    (xcap : x ≤ c*C) (ycap : y ≤ b*B) (zcap : z ≤ d*D) :
    a ≤ (B*C*D) * common a b c d := by
  obtain ⟨u,hu⟩ := cx
  obtain ⟨v,hv⟩ := by'
  obtain ⟨w,hw⟩ := dz
  obtain ⟨t,ht⟩ := cy
  have up : 0 < u := pos_of_mul_pos_right (hu ▸ xp) cp.le
  have vp : 0 < v := pos_of_mul_pos_right (hv ▸ yp) bp.le
  have wp : 0 < w := pos_of_mul_pos_right (hw ▸ zp) dp.le
  have uc : u ≤ C := le_of_mul_le_mul_left (show c*u ≤ c*C from hu ▸ xcap) cp
  have vc : v ≤ B := le_of_mul_le_mul_left (show b*v ≤ b*B from hv ▸ ycap) bp
  have wc : w ≤ D := le_of_mul_le_mul_left (show d*w ≤ d*D from hw ▸ zcap) dp
  let k := v*u*w
  have ac : a ∣ k*c := by
    rw [show k*c=x*(v*w) by dsimp [k]; rw [hu]; ring]
    exact ax.mul_right _
  have ad : a ∣ k*d := by
    rw [show k*d=z*(v*u) by dsimp [k]; rw [hw]; ring]
    exact az.mul_right _
  have ab : a ∣ k*b := by
    have eq : k*b=x*(t*w) := calc
      _ = (b*v)*(u*w) := by dsimp [k]; ring
      _ = (c*t)*(u*w) := by rw [← hv,ht]
      _ = (c*u)*(t*w) := by ring
      _ = _ := by rw [← hu]
    rw [eq]
    exact ax.mul_right _
  have aa : a ∣ k*a := (dvd_refl a).mul_left _
  have bound : k ≤ B*C*D := by
    dsimp [k]
    exact mul_le_mul (mul_le_mul vc uc up.le (vp.le.trans vc)) wc wp.le
      (mul_nonneg (vp.le.trans vc) (up.le.trans uc))
  exact (Int.le_of_dvd (mul_pos (by dsimp [k]; positivity) hp)
    (gcd_scaled (gcd_scaled aa ab) (gcd_scaled ac ad))).trans
      (mul_le_mul_of_nonneg_right bound hp.le)

private theorem cells_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 2) :
    0 < m g i j :=
  (show (0 : ℤ) < 6 by decide).trans_le
    (SpreadHeight.rectangle_mixed_at_least_six hg i.castSucc_lt_succ j.castSucc_lt_succ)

private theorem spread_cells (g : Grid ℤ) :
    spread g 0 1 = m g 0 0 + m g 1 0 ∧
    spread g 1 2 = m g 0 1 + m g 1 1 ∧
    spread (transpose g) 0 1 = m g 0 0 + m g 0 1 ∧
    spread (transpose g) 1 2 = m g 1 0 + m g 1 1 := by
  simp only [spread,step,transpose,m,show (0 : Fin 2).castSucc=0 from rfl,
    show (1 : Fin 2).castSucc=1 from rfl,show (0 : Fin 2).succ=1 from rfl,
    show (1 : Fin 2).succ=2 from rfl]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

private theorem horiz_dvd (g : Grid ℤ) (j i : Fin 2) :
    content g j.castSucc j.succ ∣ m g i j := by
  rw [show m g i j = step g j.castSucc j.succ i.castSucc - step g j.castSucc j.succ i.succ by
    unfold m step; ring]
  exact dvd_sub (content_dvd_step g j.castSucc j.succ i.castSucc)
    (content_dvd_step g j.castSucc j.succ i.succ)

private theorem vert_dvd (g : Grid ℤ) (i j : Fin 2) :
    content (transpose g) i.castSucc i.succ ∣ m g i j := by
  rw [show m g i j = m (transpose g) j i by unfold m transpose; ring]
  exact horiz_dvd (transpose g) i j

private theorem row_dvd (g : Grid ℤ) {h : ℤ} (h₀ : h ∣ content g 0 1) (h₁ : h ∣ content g 1 2) :
    RowSteps g h := by
  intro i j l
  have a := h₀.trans (content_dvd_step g 0 1 i)
  have b := h₁.trans (content_dvd_step g 1 2 i)
  have v (t : Fin 3) : h ∣ g i t-g i 0 := by
    fin_cases t
    · simp
    · exact a
    · change h ∣ g i 2-g i 0
      rw [show g i 2-g i 0=step g 0 1 i+step g 1 2 i by unfold step; ring]
      exact dvd_add a b
  rw [show g i l-g i j=(g i l-g i 0)-(g i j-g i 0) by ring]
  exact dvd_sub (v l) (v j)

/-- The four normalized adjacent spreads control the raw outside spread
by way of a single common divisor of all root increments. -/
theorem joint_content {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    ∃ h : ℤ, 0 < h ∧ 2*h ≤ adjacentProduct g ∧
      WholeSquareMixedHeight.outer g ≤ 2*adjacentProduct g*h ∧
      h^4 ∣ minor g := by
  let t := transpose g
  let a := content g 0 1
  let b := content g 1 2
  let c := content t 0 1
  let d := content t 1 2
  let A := normalizedSpread g 0 1
  let B := normalizedSpread g 1 2
  let C := normalizedSpread t 0 1
  let D := normalizedSpread t 1 2
  let h := common a b c d
  let P := adjacentProduct g
  have ht := AxialSearch.transpose_grid hg
  have ap : 0 < a := content_pos hg (by decide)
  have bp : 0 < b := content_pos hg (by decide)
  have cp : 0 < c := content_pos ht (by decide)
  have dp : 0 < d := content_pos ht (by decide)
  have Ap : 0 < A := normalized_pos hg (by decide)
  have Bp : 0 < B := normalized_pos hg (by decide)
  have hp : 0 < h := by
    have q := Int.gcd_pos_of_ne_zero_left b ap.ne'
    change 0 < (Int.gcd (Int.gcd a b : ℤ) (Int.gcd c d : ℤ) : ℤ)
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (Int.gcd c d : ℤ)
      (Int.natCast_ne_zero.mpr q.ne')
  obtain ⟨s₀,s₁,t₀,t₁⟩ := spread_cells g
  have sa : m g 0 0 + m g 1 0 = a*A := s₀.symm.trans (normalize g 0 1)
  have sb : m g 0 1 + m g 1 1 = b*B := s₁.symm.trans (normalize g 1 2)
  have sc : m g 0 0 + m g 0 1 = c*C := t₀.symm.trans (normalize t 0 1)
  have sd : m g 1 0 + m g 1 1 = d*D := t₁.symm.trans (normalize t 1 2)
  have p00 := cells_pos hg 0 0
  have p01 := cells_pos hg 0 1
  have p10 := cells_pos hg 1 0
  have p11 := cells_pos hg 1 1
  have aCap : a ≤ (B*C*D)*h :=
    content_cap bp cp dp hp p00 p01 p10 (horiz_dvd g 0 0) (horiz_dvd g 0 1)
      (horiz_dvd g 1 0) (vert_dvd g 0 0) (vert_dvd g 0 1) (vert_dvd g 1 0)
      (by omega) (by omega) (by omega)
  have hc : common b a c d = h := by dsimp [h,common]; rw [Int.gcd_comm b a]
  have bCap : b ≤ (A*C*D)*h := by
    rw [← hc]
    exact content_cap ap cp dp (hc ▸ hp) p01 p00 p11 (horiz_dvd g 1 0) (horiz_dvd g 1 1)
      (horiz_dvd g 0 0) (vert_dvd g 0 1) (vert_dvd g 0 0) (vert_dvd g 1 1)
      (by omega) (by omega) (by omega)
  have aProd : a*A ≤ P*h := calc
    _ ≤ ((B*C*D)*h)*A := mul_le_mul_of_nonneg_right aCap Ap.le
    _ = _ := by dsimp only [P,adjacentProduct,A,B,C,D,t]; ring
  have bProd : b*B ≤ P*h := calc
    _ ≤ ((A*C*D)*h)*B := mul_le_mul_of_nonneg_right bCap Bp.le
    _ = _ := by dsimp only [P,adjacentProduct,A,B,C,D,t]; ring
  have row : RowSteps g h := row_dvd g (common_dvd_left a b c d).1 (common_dvd_left a b c d).2
  have col : ColSteps g h := row_dvd t (common_dvd_right a b c d).1 (common_dvd_right a b c d).2
  have cell (i j : Fin 2) : h^2 ∣ m g i j := by
    rw [pow_two]
    exact grid_product hg prim row col i.castSucc i.succ j.castSucc j.succ
  have lo : 2*h^2 ≤ a*A := by
    linarith only [Int.le_of_dvd p00 (cell 0 0), Int.le_of_dvd p10 (cell 1 0), sa]
  have hP : 2*h ≤ P := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [lo,aProd]
  have sum : WholeSquareMixedHeight.outer g = a*A+b*B := by
    rw [← sa,← sb]
    change g 0 2+g 2 0-g 0 0-g 2 2=m g 0 0+m g 1 0+(m g 0 1+m g 1 1)
    simp only [m,show (0 : Fin 2).castSucc=0 from rfl,
      show (1 : Fin 2).castSucc=1 from rfl,show (0 : Fin 2).succ=1 from rfl,
      show (1 : Fin 2).succ=2 from rfl]
    ring
  refine ⟨h,hp,hP,by rw [sum]; linarith only [aProd,bProd],?_⟩
  rw [show h^4=h^2*h^2 by ring,minor]
  exact dvd_sub (mul_dvd_mul (cell 0 0) (cell 1 1)) (mul_dvd_mul (cell 0 1) (cell 1 0))

theorem normalized_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    3*g 2 2 < 2920*(adjacentProduct g)^4 := by
  obtain ⟨h,hp,hP,Sh,dvd⟩ := joint_content hg prim
  let P := adjacentProduct g
  let Z := g 2 2
  let S := WholeSquareMixedHeight.outer g
  have sp : 0 < S := (show (0 : ℤ) < 24 by decide).trans_le (SpreadHeight.outer_mixed_at_least_24 hg)
  have pp : 0 < P := (by positivity : 0 < 2*h).trans_le hP
  have zp : 0 < Z := hg.2.1 2 2
  have minorFloor := Int.le_of_dvd (minor_pos_int hg) dvd
  have sq : (6*Z*h^2)^2 < (1460*S^3)^2 := calc
    _ = (36*Z^2)*h^4 := by ring
    _ ≤ (36*Z^2)*minor g := mul_le_mul_of_nonneg_left minorFloor (by positivity)
    _ < _ := by
      have z := WholeSquareCubicMixedHeight.weighted hg
      nlinarith only [z]
  have lin : 6*Z*h^2 < 1460*S^3 := by
    by_contra! no
    exact sq.not_ge (pow_le_pow_left₀ (by positivity) no 2)
  have it : 6*Z*h^2 < (11680*P^3*h)*h^2 := calc
    _ < 1460*S^3 := lin
    _ ≤ 1460*(2*P*h)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le Sh 3) (by decide)
    _ = _ := by ring
  have six : 6*Z < 11680*P^3*h := (mul_lt_mul_iff_left₀ (pow_pos hp 2)).mp it
  have cap := mul_le_mul_of_nonneg_left hP (show 0 ≤ 5840*P^3 by positivity)
  change 3*Z < 2920*P^4
  nlinarith only [six,cap]

theorem normalized_spread_scale {g : Grid ℤ} (hg : SortedRootGrid g) {d : ℤ}
    (dp : 0 < d) {j l : Fin 3} (jl : j < l) :
    normalizedSpread (fun i k => d*g i k) j l = normalizedSpread g j l := by
  let f : Grid ℤ := fun i k => d*g i k
  have ss (i : Fin 3) : step f j l i = d*step g j l i := by unfold step f; ring
  have sf : spread f j l = d*spread g j l := by simp only [spread,ss,mul_sub]
  have cf : content f j l = d*content g j l := by
    simp only [content,ss,Int.gcd_mul_left,Nat.cast_mul,← Int.eq_natAbs_of_nonneg dp.le]
  have x := normalize f j l
  rw [sf,cf,normalize g j l] at x
  refine (mul_left_cancel₀ (mul_pos dp (content_pos hg jl)).ne' ?_).symm
  simpa only [mul_assoc] using x

theorem height_after_primitive_scaling {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ (d : ℤ) (u : Grid ℤ), 0 < d ∧ SortedRootGrid u ∧ Primitive u ∧
      (∀ i j, g i j = d*u i j) ∧ 3*g 2 2 < 2920*d*(adjacentProduct g)^4 := by
  obtain ⟨d,u,dp,hu,pu,scale⟩ := primitive_factor hg
  have same : adjacentProduct g = adjacentProduct u := by
    have shape : g = fun i j => d*u i j := funext (fun i => funext (scale i))
    rw [shape]
    unfold adjacentProduct
    have ht : SortedRootGrid (transpose u) := AxialSearch.transpose_grid hu
    change normalizedSpread (fun i j => d*u i j) 0 1 *
      normalizedSpread (fun i j => d*u i j) 1 2 *
      normalizedSpread (fun i j => d*(transpose u) i j) 0 1 *
      normalizedSpread (fun i j => d*(transpose u) i j) 1 2 = _
    rw [normalized_spread_scale hu dp (show (0:Fin 3)<1 by decide),
      normalized_spread_scale hu dp (show (1:Fin 3)<2 by decide),
      normalized_spread_scale (g := transpose u) ht dp (show (0:Fin 3)<1 by decide),
      normalized_spread_scale (g := transpose u) ht dp (show (1:Fin 3)<2 by decide)]
  refine ⟨d,u,dp,hu,pu,scale,?_⟩
  rw [same,scale 2 2]
  nlinarith only [mul_lt_mul_of_pos_left (normalized_height hu pu) dp]

#print axioms content_pos
#print axioms content_dvd_step
#print axioms normalize
#print axioms normalized_pos
#print axioms joint_content
#print axioms normalized_height
#print axioms normalized_spread_scale
#print axioms height_after_primitive_scaling

end OMA.SemiMagicCubes.WholeSquarePellAdaptiveSpreads
