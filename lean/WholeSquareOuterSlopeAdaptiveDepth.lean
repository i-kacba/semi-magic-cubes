import WholeSquareOuterSlopeAllCharts

/-! Exact denominator and norm balances for changing either axis of a full frame. -/
namespace OMA.SemiMagicCubes.WholeSquareOuterSlopeAdaptiveDepth

open ResearchClaims WholeSquareOuterSlopeDenominators WholeSquareOuterSlopeCharts
open WholeSquareOuterSlopeSignedGrid
open scoped BigOperators

abbrev I := Fin 3

def rowDen (g : Grid ℤ) (r j : I) : ℕ :=
  (slope (g r (chartAxis j 0)) (g r j) (g r (chartAxis j 2))).den

def H (g : Grid ℤ) (i j : I) : ℕ := hDen g (chartAxis i) (chartAxis j)
def V (g : Grid ℤ) (i j : I) : ℕ := vDen g (chartAxis i) (chartAxis j)
def N (g : Grid ℤ) (i j : I) : ℕ := (H g i j).lcm (V g i j)

def stepContent (x : I → ℤ) : ℕ := Int.gcd (x 1-x 0) (x 2-x 1)
def rowSpan (g : Grid ℤ) (r j : I) : ℤ := g r (chartAxis j 2)-g r (chartAxis j 0)
def cubeSpan (g : Grid ℤ) (j : I) : ℕ :=
  (g 0 (chartAxis j 2)^3-g 0 (chartAxis j 0)^3).natAbs

def norm (g : Grid ℤ) (r j : I) : ℕ :=
  (WholeSquareOuterSlopeCertificate.quad (g r (chartAxis j 0)) (rowSpan g r j)).natAbs

def loss (g : Grid ℤ) (r j : I) : ℕ := stepContent (g r)*norm g r j

def horizontalLoss (g : Grid ℤ) (i j : I) : ℕ :=
  (loss g (chartAxis i 0) j).gcd (loss g (chartAxis i 2) j)

private theorem ordered (j : I) : chartAxis j 0 < chartAxis j 2 := by fin_cases j <;> decide +kernel

theorem H_eq (g : Grid ℤ) (i j : I) :
    H g i j = (rowDen g (chartAxis i 0) j).lcm (rowDen g (chartAxis i 2) j) := by
  simp only [H,hDen,hSlope,rowDen,chartAxis_omit]

theorem V_eq (g : Grid ℤ) (i j : I) : V g i j=H (WholeSquareOuterSlopeSignedBound.transpose g) j i := rfl

theorem N_pos (g : Grid ℤ) (i j : I) : 0<N g i j :=
  Nat.lcm_pos (hDen_pos ..) (vDen_pos ..)

private theorem reordered_content (x : I → ℤ) (e : Axis) :
    Int.gcd (x (e 2)-x (e 0)) (x (e 1)-x (e 0)) = stepContent x := by
  let d := Int.gcd (x (e 2)-x (e 0)) (x (e 1)-x (e 0))
  let D := stepContent x
  have marks (k : I) : (d:ℤ)∣x (e k)-x (e 0) := by
    fin_cases k
    · simp
    · exact Int.gcd_dvd_right _ _
    · exact Int.gcd_dvd_left _ _
  have sub (a b : I) : (d:ℤ)∣x a-x b := by
    rw [show x a-x b=(x a-x (e 0))-(x b-x (e 0)) by ring]
    exact dvd_sub (by simpa using marks (e.symm a)) (by simpa using marks (e.symm b))
  have a : ∀ i : I, (D:ℤ)∣x i-x 0 := by
    intro i
    fin_cases i
    · simp
    · exact Int.gcd_dvd_left _ _
    · change (D:ℤ)∣x 2-x 0
      rw [show x 2-x 0=(x 2-x 1)+(x 1-x 0) by ring]
      exact dvd_add (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
  have bd (i j : I) : (D:ℤ)∣x i-x j := by
    rw [show x i-x j=(x i-x 0)-(x j-x 0) by ring]
    exact dvd_sub (a i) (a j)
  exact Nat.dvd_antisymm
    (Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd (sub 1 0) (sub 2 1)))
    (Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd (bd _ _) (bd _ _)))

theorem row_den_mul {g : Grid ℤ} (hg : SortedRootGrid g) (r j : I) :
    rowDen g r j*stepContent (g r)=(rowSpan g r j).natAbs := by
  let e := chartAxis j
  have n : g r (e 2)≠g r (e 0) := ((hg.2.2.1 r) (ordered j)).ne'
  have eq : rowDen g r j=(rowSpan g r j).natAbs / stepContent (g r) := by
    unfold rowDen WholeSquareOuterSlopeDenominators.slope
    rw [← Int.cast_sub,← Int.cast_sub,←Rat.divInt_eq_div,Rat.den_divInt]
    have k : g r j = g r (e 1) := by simp [e,chartAxis_omit]
    rw [k]
    simp [e,rowSpan,sub_ne_zero.mpr n,reordered_content]
  rw [eq]
  exact Nat.div_mul_cancel (Int.natCast_dvd.mp (by
    rw [←reordered_content (g r) e]
    exact Int.gcd_dvd_left _ _))

/-- The selected ordinary span loses the same line content whichever
one of its three points is placed in the middle. -/
theorem row_den_depth {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) (r j : I) :
    (rowDen g r j).factorization p =
      (rowSpan g r j).natAbs.factorization p-(stepContent (g r)).factorization p := by
  have d : stepContent (g r)≠0 := Nat.gcd_ne_zero_left
    (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr ((hg.2.2.1 r) (by decide : (0:I)<1)).ne'))
  have h := congrArg (fun u : ℕ => u.factorization p) (row_den_mul hg r j)
  have rn : rowDen g r j ≠ 0 := (Rat.den_pos _).ne'
  rw [Nat.factorization_mul rn d,Finsupp.add_apply] at h
  omega

theorem row_norm_balance {g : Grid ℤ} (hg : SortedRootGrid g) (r j : I) :
    rowDen g r j * loss g r j=cubeSpan g j := by
  unfold loss
  rw [← mul_assoc,row_den_mul hg r j]
  have e := AxialSearch.rectangle hg r 0 (chartAxis j 2) (chartAxis j 0)
  rw [show cubeSpan g j=(g r (chartAxis j 2)^3-g r (chartAxis j 0)^3).natAbs from
    congrArg Int.natAbs (by linarith only [e])]
  rw [norm,←Int.natAbs_mul]
  congr 1
  unfold rowSpan WholeSquareOuterSlopeCertificate.quad
  ring

private theorem lcm_mul_gcd_same {a b k l X : ℕ} (X0 : X≠0)
    (u : a*k=X) (v : b*l=X) :
    a.lcm b * k.gcd l=X := by
  have an := left_ne_zero_of_mul (u ▸ X0)
  have bn := left_ne_zero_of_mul (v ▸ X0)
  have kn := right_ne_zero_of_mul (u ▸ X0)
  have ln := right_ne_zero_of_mul (v ▸ X0)
  apply Nat.factorization_inj (mul_ne_zero (Nat.lcm_ne_zero an bn) (Nat.gcd_ne_zero_left kn)) X0
  ext p
  have A := congrArg (fun n : ℕ => n.factorization p) u
  have B := congrArg (fun n : ℕ => n.factorization p) v
  rw [Nat.factorization_mul an kn,Finsupp.add_apply] at A
  rw [Nat.factorization_mul bn ln,Finsupp.add_apply] at B
  rw [Nat.factorization_mul (Nat.lcm_ne_zero an bn) (Nat.gcd_ne_zero_left kn),Finsupp.add_apply,
    Nat.factorization_lcm an bn,Nat.factorization_gcd kn ln,Finsupp.sup_apply,Finsupp.inf_apply]
  omega

private theorem cubeSpan_ne {g : Grid ℤ} (hg : SortedRootGrid g) (j : I) : cubeSpan g j≠0 := by
  have f := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  exact Int.natAbs_ne_zero.mpr (sub_pos.mpr (f ((hg.2.2.1 0) (ordered j)))).ne'

theorem horizontal_balance {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    H g i j * horizontalLoss g i j=cubeSpan g j := by
  rw [H_eq,horizontalLoss]
  exact lcm_mul_gcd_same (cubeSpan_ne hg j)
    (row_norm_balance hg _ _) (row_norm_balance hg _ _)

def raw (g : Grid ℤ) (i j : I) : ℕ :=
  (cubeSpan g j).lcm (cubeSpan (WholeSquareOuterSlopeSignedBound.transpose g) i)

def credit (g : Grid ℤ) (i j : I) : ℕ :=
  (raw g i j/cubeSpan g j*horizontalLoss g i j).gcd
    (raw g i j/cubeSpan (WholeSquareOuterSlopeSignedBound.transpose g) i*horizontalLoss (WholeSquareOuterSlopeSignedBound.transpose g) j i)

/-- The horizontal and vertical norm reductions combine by a gcd on
the common cube-span lcm, including a different omitted line on each axis. -/
theorem frame_balance {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    N g i j*credit g i j=raw g i j := by
  let t := WholeSquareOuterSlopeSignedBound.transpose g
  let R := raw g i j
  have R0 : R≠0 := Nat.lcm_ne_zero (cubeSpan_ne hg _) (cubeSpan_ne (AxialSearch.transpose_grid hg) _)
  have d₁ : cubeSpan g j ∣ R := Nat.dvd_lcm_left _ _
  have d₂ : cubeSpan t i ∣ R := Nat.dvd_lcm_right _ _
  have balance₂ : H t j i*horizontalLoss t j i=cubeSpan t i :=
    horizontal_balance (AxialSearch.transpose_grid hg) j i
  have f₁ : H g i j*(R/cubeSpan g j*horizontalLoss g i j)=R := by
    calc
      _ = (R/cubeSpan g j)*(H g i j*horizontalLoss g i j) := by ring
      _ = _ := by rw [horizontal_balance hg, Nat.div_mul_cancel d₁]
  have f₂ : H t j i*(R/cubeSpan t i*horizontalLoss t j i)=R := by
    calc
      _ = (R/cubeSpan t i)*(H t j i*horizontalLoss t j i) := by ring
      _ = _ := by rw [balance₂,Nat.div_mul_cancel d₂]
  exact lcm_mul_gcd_same R0 f₁ f₂

theorem frame_depth {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) (i j : I) :
    (N g i j).factorization p=(raw g i j).factorization p-(credit g i j).factorization p := by
  have r : raw g i j≠0 :=
    Nat.lcm_ne_zero (cubeSpan_ne hg _) (cubeSpan_ne (AxialSearch.transpose_grid hg) _)
  have c := right_ne_zero_of_mul ((frame_balance hg i j) ▸ r)
  have h := congrArg (fun n : ℕ => n.factorization p) (frame_balance hg i j)
  rw [Nat.factorization_mul (N_pos g i j).ne' c,Finsupp.add_apply] at h
  omega

/-- This product uses one frame at a time before multiplying. It does not
replace the minimum over frames by independent choices at each prime. -/
theorem menu_balance {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∏ i : I, ∏ j : I, N g i j)*(∏ i : I, ∏ j : I, credit g i j)=
      ∏ i : I, ∏ j : I, raw g i j := by
  simp_rw [←Finset.prod_mul_distrib,frame_balance hg]

theorem horizontal_depth (g : Grid ℤ) (p : ℕ) (i j : I) :
    (H g i j).factorization p =
      max ((rowDen g (chartAxis i 0) j).factorization p)
        ((rowDen g (chartAxis i 2) j).factorization p) := by
  have d (r : I) : rowDen g r j≠0 := (Rat.den_pos _).ne'
  rw [H_eq,Nat.factorization_lcm (d _) (d _),Finsupp.sup_apply]

theorem joined_depth (g : Grid ℤ) (p : ℕ) (i j : I) :
    (N g i j).factorization p=max ((H g i j).factorization p) ((V g i j).factorization p) := by
  have h : H g i j≠0 := (hDen_pos ..).ne'
  have v : V g i j≠0 := (vDen_pos ..).ne'
  rw [N,Nat.factorization_lcm h v,Finsupp.sup_apply]

def allRowDepth (g : Grid ℤ) (p : ℕ) (j : I) : ℕ :=
  max ((rowDen g 0 j).factorization p)
    (max ((rowDen g 1 j).factorization p) ((rowDen g 2 j).factorization p))

/-- At fixed column choice and prime, at most one row choice can reduce
the full horizontal pool. That row must carry its unique maximum. -/
theorem row_drop_unique (g : Grid ℤ) (p : ℕ) (i k j : I)
    (a : (H g i j).factorization p < allRowDepth g p j)
    (b : (H g k j).factorization p < allRowDepth g p j) : i=k := by
  rw [horizontal_depth] at a b
  unfold allRowDepth at a b
  have a₀ : chartAxis 0 0=1 := by decide +kernel
  have b₀ : chartAxis 0 2=2 := by decide +kernel
  have a₁ : chartAxis 1 0=0 := by decide +kernel
  have b₁ : chartAxis 1 2=2 := by decide +kernel
  have a₂ : chartAxis 2 0=0 := by decide +kernel
  have b₂ : chartAxis 2 2=1 := by decide +kernel
  have three : ∀ r : I, r=0 ∨ r=1 ∨ r=2 := by decide +kernel
  rcases three i with rfl|rfl|rfl <;> rcases three k with rfl|rfl|rfl
  all_goals
    first
    | rfl
    | simp only [a₀,b₀,a₁,b₁,a₂,b₂] at a b
      omega

/-- A proposed power estimate for this frame is exactly an estimate of
its raw cube lcm against its joined norm credit. -/
theorem frame_power_iff {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) (b C : ℕ) :
    (N g i j)^b≤C ↔ (raw g i j)^b≤C*(credit g i j)^b := by
  have r : raw g i j≠0 :=
    Nat.lcm_ne_zero (cubeSpan_ne hg _) (cubeSpan_ne (AxialSearch.transpose_grid hg) _)
  have c := right_ne_zero_of_mul ((frame_balance hg i j) ▸ r)
  rw [←frame_balance hg i j,mul_pow]
  exact ⟨fun h => Nat.mul_le_mul_right _ h,
    fun h => Nat.le_of_mul_le_mul_right h (pow_pos (Nat.pos_of_ne_zero c) _)⟩

#print axioms row_den_mul
#print axioms row_den_depth
#print axioms row_norm_balance
#print axioms horizontal_balance
#print axioms frame_balance
#print axioms frame_depth
#print axioms menu_balance
#print axioms horizontal_depth
#print axioms joined_depth
#print axioms row_drop_unique
#print axioms frame_power_iff

end OMA.SemiMagicCubes.WholeSquareOuterSlopeAdaptiveDepth
