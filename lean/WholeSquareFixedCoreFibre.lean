import WholeSquareProfileContentInverse
import RowUnitFiniteness

/-! The two reciprocal-content cubics and their exact coupling on a fixed core. -/
namespace OMA.SemiMagicCubes.WholeSquareFixedCoreFibre

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareMixedCubicBand (lo hi ratio)
open WholeSquarePhysicalScale (crossGcd rowScale colScale cell_factors)
open WholeSquareProfileContentInverse (profileBudget core_dvd_profileBudget)

abbrev I := Fin 3

def additive (A : Grid ℚ) : Prop := ∀ i j, A i j + A 0 0 = A i 0 + A 0 j
def scaled (M : Grid ℚ) (x y : I → ℚ) : Grid ℚ := fun i j => M i j/(x i*y j)
def coupled (M : Grid ℚ) (x y : I → ℚ) : Prop :=
  ∀ i j, (M 0 0*x i-M i 0)*y j = M 0 j*x i-M i j

theorem scaled_additive_iff (M : Grid ℚ) (x y : I → ℚ) (x0 : x 0 = 1) (y0 : y 0 = 1)
    (xn : ∀ i, x i ≠ 0) (yn : ∀ j, y j ≠ 0) :
    additive (scaled M x y) ↔ coupled M x y := by
  constructor
  · intro h i j
    have eq := h i j
    simp only [scaled,x0,y0,mul_one,one_mul,div_one] at eq
    field_simp [xn i,yn j] at eq
    linear_combination eq
  · intro h i j
    have eq := h i j
    simp only [scaled,x0,y0,mul_one,one_mul,div_one]
    field_simp [xn i,yn j]
    linear_combination eq

def poleDen (M : Grid ℚ) (t : ℚ) : ℚ := M 0 0*t-M 1 0
def colValue (M : Grid ℚ) (t : ℚ) (j : I) : ℚ := (M 0 j*t-M 1 j)/poleDen M t

private theorem poleDen_ne {M : Grid ℚ} {x y : I → ℚ} (h : coupled M x y)
    (minor : M 0 0*M 1 1 ≠ M 0 1*M 1 0) : poleDen M (x 1) ≠ 0 := by
  intro z
  have eq := h 1 1
  change poleDen M (x 1)*y 1 = _ at eq
  rw [z,zero_mul] at eq
  unfold poleDen at z
  apply minor
  linear_combination M 0 1*z+M 0 0*eq

/-- The diagonal cubic on each side has a common line parameter. The
left condition determines the right point's cubed coordinates by one
fractional linear map. The remaining rectangles then hold identically. -/
theorem coupling_iff {M : Grid ℚ} {x y : I → ℚ} {a b : ℚ} (x0 : x 0 = 1)
    (minor : M 0 0*M 1 1 ≠ M 0 1*M 1 0)
    (row : ∀ j, M 2 j = a*M 0 j+b*M 1 j) :
    coupled M x y ↔ poleDen M (x 1) ≠ 0 ∧ x 2 = a+b*x 1 ∧ ∀ j, y j = colValue M (x 1) j := by
  constructor
  · intro h
    have nd := poleDen_ne h minor
    have ky (j : I) : y j = colValue M (x 1) j :=
      (eq_div_iff nd).mpr (by simpa only [poleDen,mul_comm (y j)] using h 1 j)
    have cd : (M 0 0*y 1-M 0 1)*poleDen M (x 1) = M 0 1*M 1 0-M 0 0*M 1 1 := by
      unfold poleDen
      linear_combination M 0 0*h 1 1
    have cn : M 0 0*y 1-M 0 1 ≠ 0 := by
      intro z
      rw [z,zero_mul] at cd
      exact minor (by linear_combination cd)
    have aux : (M 0 0*(a+b*x 1)-M 2 0)*y 1 = M 0 1*(a+b*x 1)-M 2 1 := by
      rw [row 0,row 1]
      linear_combination b*h 1 1
    have diff : (M 0 0*y 1-M 0 1)*(x 2-(a+b*x 1)) = 0 := by
      linear_combination h 2 1-aux
    exact ⟨nd,sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left cn),ky⟩
  · rintro ⟨nd,h2,hy⟩ i j
    have eq : (M 0 0*x 1-M 1 0)*y j = M 0 j*x 1-M 1 j := by
      rw [hy j,colValue]
      exact by rw [← poleDen,mul_comm,div_mul_cancel₀ _ nd]
    fin_cases i
    · simp [x0]
    · exact eq
    · change (M 0 0*x 2-M 2 0)*y j = M 0 j*x 2-M 2 j
      rw [h2,row 0,row j]
      linear_combination b*eq

theorem branch_order {M : Grid ℚ} {a b : ℚ} (positive : ∀ i j, 0 < M i j)
    (an : a < 0) (bp : 0 < b) (row : ∀ j, M 2 j = a*M 0 j+b*M 1 j)
    (d₁ : M 0 0*M 1 1 < M 0 1*M 1 0) (d₂ : M 0 1*M 1 2 < M 0 2*M 1 1) :
    0 < -a/b ∧ -a/b < M 1 2/M 0 2 ∧ M 1 2/M 0 2 < M 1 1/M 0 1 ∧
      M 1 1/M 0 1 < M 1 0/M 0 0 := by
  refine ⟨div_pos (neg_pos.mpr an) bp,?_,?_,?_⟩
  · rw [div_lt_div_iff₀ bp (positive 0 2)]
    have e := row 2
    linarith only [e,positive 2 2,neg_mul a (M 0 2)]
  · rw [div_lt_div_iff₀ (positive 0 2) (positive 0 1),mul_comm (M 1 2),mul_comm (M 1 1)]
    exact d₂
  · rw [div_lt_div_iff₀ (positive 0 1) (positive 0 0),mul_comm (M 1 1),mul_comm (M 1 0)]
    exact d₁

def coreMatrix (g : Grid ℤ) : Grid ℕ := crossGcd g
def cubeMatrix (c : Grid ℕ) : Grid ℚ := fun i j => (c i j:ℚ)^3
def coreProfile (c : Grid ℕ) : Grid ℚ := fun i j =>
  (c (lo i) (lo j):ℚ)*c (hi i) (hi j)/((c (lo i) (hi j):ℚ)*c (hi i) (lo j))

private theorem physical_factor {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    (g i j:ℚ) = (rowScale g i:ℚ)*(colScale g j:ℚ)*crossGcd g i j := by
  have e : ((g i j).natAbs:ℤ) = ((rowScale g i*colScale g j*crossGcd g i j:ℕ):ℤ) := by
    exact_mod_cast cell_factors hg.1 hg.2 i j
  rw [Int.natAbs_of_nonneg (hg.1.2.1 i j).le] at e
  exact_mod_cast e

private theorem factor_pos {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    0 < rowScale g i ∧ 0 < colScale g j ∧ 0 < crossGcd g i j := by
  have pos := Int.natAbs_pos.mpr (hg.1.2.1 i j).ne'
  rw [cell_factors hg.1 hg.2 i j] at pos
  simp only [Nat.pos_iff_ne_zero,mul_ne_zero_iff] at pos ⊢
  exact ⟨pos.1.1,pos.1.2,pos.2⟩

theorem profile_eq_core {g : Grid ℤ} (hg : g∈candidates) :
    (fun i j => ratio g i j) = coreProfile (coreMatrix g) := by
  funext i j
  change (g (lo i) (lo j):ℚ)*g (hi i) (hi j)/((g (lo i) (hi j):ℚ)*g (hi i) (lo j)) =
    (crossGcd g (lo i) (lo j):ℚ)*crossGcd g (hi i) (hi j)/
      ((crossGcd g (lo i) (hi j):ℚ)*crossGcd g (hi i) (lo j))
  rw [physical_factor hg (lo i) (lo j),physical_factor hg (hi i) (hi j),
    physical_factor hg (lo i) (hi j),physical_factor hg (hi i) (lo j)]
  have d (k : I) : (rowScale g k:ℚ) ≠ 0 := by exact_mod_cast (factor_pos hg k 0).1.ne'
  have e (k : I) : (colScale g k:ℚ) ≠ 0 := by exact_mod_cast (factor_pos hg 0 k).2.1.ne'
  have c (k l : I) : (crossGcd g k l:ℚ) ≠ 0 := by exact_mod_cast (factor_pos hg k l).2.2.ne'
  field_simp [d,e,c]

theorem core_minor {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    let M := cubeMatrix (coreMatrix g)
    M (lo i) (lo j)*M (hi i) (hi j) < M (lo i) (hi j)*M (hi i) (lo j) := by
  have q := WholeSquareMixedCubicBand.ratio_range hg i j
  rw [show ratio g i j = coreProfile (coreMatrix g) i j from congrFun (congrFun (profile_eq_core hg) i) j] at q
  have cp (i j : I) : 0 < (coreMatrix g i j:ℚ) := by exact_mod_cast (factor_pos hg i j).2.2
  have n := (div_lt_iff₀ (mul_pos (cp _ _) (cp _ _))).mp q.2
  rw [one_mul] at n
  dsimp only [cubeMatrix]
  rw [← mul_pow,← mul_pow]
  exact (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) n

def rowCoordinates (g : Grid ℤ) (i : I) := ((rowScale g 0:ℚ)/rowScale g i)^3
def colCoordinates (g : Grid ℤ) (j : I) := ((colScale g 0:ℚ)/colScale g j)^3

private theorem row_ne {g : Grid ℤ} (hg : g∈candidates) (i : I) : (rowScale g i:ℚ) ≠ 0 := by
  exact_mod_cast (factor_pos hg i 0).1.ne'

private theorem col_ne {g : Grid ℤ} (hg : g∈candidates) (j : I) : (colScale g j:ℚ) ≠ 0 := by
  exact_mod_cast (factor_pos hg 0 j).2.1.ne'

private theorem core_cube_value {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    cubeMatrix (coreMatrix g) i j = (g i j:ℚ)^3/((rowScale g i:ℚ)*colScale g j)^3 := by
  apply (eq_div_iff (pow_ne_zero _ (mul_ne_zero (row_ne hg i) (col_ne hg j)))).mpr
  rw [physical_factor hg i j, cubeMatrix, coreMatrix]
  ring

def originScale (g : Grid ℤ) : ℤ := (rowScale g 0:ℤ)*colScale g 0

private theorem origin_pos {g : Grid ℤ} (hg : g∈candidates) : 0 < originScale g := by
  unfold originScale
  exact_mod_cast mul_pos (factor_pos hg 0 0).1 (factor_pos hg 0 0).2.1

private theorem origin_nz {g : Grid ℤ} (hg : g∈candidates) : (originScale g:ℚ) ≠ 0 := by
  exact_mod_cast (origin_pos hg).ne'

private theorem scaled_grid {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    scaled (cubeMatrix (coreMatrix g)) (rowCoordinates g) (colCoordinates g) i j*
      (originScale g:ℚ)^3 = (g i j:ℚ)^3 := by
  simp only [scaled,core_cube_value hg,originScale,Int.cast_mul,Int.cast_natCast,rowCoordinates,colCoordinates]
  field_simp [row_ne hg i,row_ne hg 0,col_ne hg j,col_ne hg 0]

theorem core_coupled {g : Grid ℤ} (hg : g∈candidates) :
    coupled (cubeMatrix (coreMatrix g)) (rowCoordinates g) (colCoordinates g) := by
  let x := rowCoordinates g
  let y := colCoordinates g
  let M := cubeMatrix (coreMatrix g)
  have add : additive (scaled M x y) := by
    intro i j
    apply mul_right_cancel₀ (pow_ne_zero 3 (origin_nz hg))
    rw [add_mul,add_mul,scaled_grid hg,scaled_grid hg,scaled_grid hg,scaled_grid hg]
    exact_mod_cast hg.1.2.2.2.2 i j
  apply (scaled_additive_iff M x y ?_ ?_ ?_ ?_).mp add
  · simp [x,rowCoordinates,row_ne hg]
  · simp [y,colCoordinates,col_ne hg]
  · intro i
    exact pow_ne_zero _ (div_ne_zero (row_ne hg 0) (row_ne hg i))
  · intro j
    exact pow_ne_zero _ (div_ne_zero (col_ne hg 0) (col_ne hg j))

private theorem core_minor01 {g : Grid ℤ} (hg : g∈candidates) :
    let M := cubeMatrix (coreMatrix g)
    M 0 0*M 1 1 < M 0 1*M 1 0 := by
  simpa [lo,hi] using core_minor hg 2 2

private theorem core_minor02 {g : Grid ℤ} (hg : g∈candidates) :
    let M := cubeMatrix (coreMatrix g)
    M 0 0*M 2 1 < M 0 1*M 2 0 := by
  simpa [lo,hi] using core_minor hg 1 2

private theorem core_minor12 {g : Grid ℤ} (hg : g∈candidates) :
    let M := cubeMatrix (coreMatrix g)
    M 1 0*M 2 1 < M 1 1*M 2 0 := by
  simpa [lo,hi] using core_minor hg 0 2

/-- The nonzero minor and the signed relation on the third row certify
rank two and give a left kernel with no zero coefficient. -/
theorem core_row_relation {g : Grid ℤ} (hg : g∈candidates) :
    let M := cubeMatrix (coreMatrix g)
    ∃ a b : ℚ, a < 0 ∧ 0 < b ∧ ∀ j, M 2 j = a*M 0 j+b*M 1 j := by
  let M := cubeMatrix (coreMatrix g)
  let x := rowCoordinates g
  let y := colCoordinates g
  have h : coupled M x y := core_coupled hg
  have d₁ : M 0 0*M 1 1 < M 0 1*M 1 0 := core_minor01 hg
  have d₂ : M 0 0*M 2 1 < M 0 1*M 2 0 := core_minor02 hg
  have d₃ : M 1 0*M 2 1 < M 1 1*M 2 0 := core_minor12 hg
  have nd := poleDen_ne h d₁.ne
  let b := (M 0 0*x 2-M 2 0)/poleDen M (x 1)
  let a := x 2-b*x 1
  have cancel : b*poleDen M (x 1) = M 0 0*x 2-M 2 0 := div_mul_cancel₀ _ nd
  have eq (j : I) : M 2 j = a*M 0 j+b*M 1 j := by
    unfold a poleDen at *
    linear_combination h 2 j-b*h 1 j+y j*cancel
  have be : b*(M 0 1*M 1 0-M 0 0*M 1 1) = M 0 1*M 2 0-M 0 0*M 2 1 := by
    rw [eq 0,eq 1]
    ring
  have ae : (-a)*(M 0 1*M 1 0-M 0 0*M 1 1) = M 1 1*M 2 0-M 1 0*M 2 1 := by
    rw [eq 0,eq 1]
    ring
  have dp := sub_pos.mpr d₁
  have bpos : 0 < b*(M 0 1*M 1 0-M 0 0*M 1 1) := by rw [be]; exact sub_pos.mpr d₂
  have apos : 0 < (-a)*(M 0 1*M 1 0-M 0 0*M 1 1) := by rw [ae]; exact sub_pos.mpr d₃
  have bp : 0 < b := pos_of_mul_pos_left bpos dp.le
  have ap : 0 < -a := pos_of_mul_pos_left apos dp.le
  exact ⟨a,b,neg_pos.mp ap,bp,eq⟩

theorem core_cubic_parameter {g : Grid ℤ} (hg : g∈candidates) :
    let M := cubeMatrix (coreMatrix g)
    let x := rowCoordinates g
    let y := colCoordinates g
    ∃ a b : ℚ, a < 0 ∧ 0 < b ∧ (∀ j, M 2 j = a*M 0 j+b*M 1 j) ∧
      poleDen M (x 1) ≠ 0 ∧ x 2 = a+b*x 1 ∧ (∀ j, y j = colValue M (x 1) j) ∧
      (0 < -a/b ∧ -a/b < M 1 2/M 0 2 ∧ M 1 2/M 0 2 < M 1 1/M 0 1 ∧ M 1 1/M 0 1 < M 1 0/M 0 0) := by
  obtain ⟨a,b,an,bp,row⟩ := core_row_relation hg
  let M := cubeMatrix (coreMatrix g)
  have x0 : rowCoordinates g 0 = 1 := by simp [rowCoordinates,row_ne hg]
  have d₁ : M 0 0*M 1 1 < M 0 1*M 1 0 := core_minor01 hg
  have d₂ : M 0 1*M 1 2 < M 0 2*M 1 1 := by simpa [M,lo,hi] using core_minor hg 2 0
  obtain ⟨d,h,c⟩ := (coupling_iff x0 d₁.ne row).mp (core_coupled hg)
  have p (i j : I) : 0 < M i j := pow_pos (by exact_mod_cast (factor_pos hg i j).2.2) _
  exact ⟨a,b,an,bp,row,d,h,c,branch_order p an bp row d₁ d₂⟩

/-- The ordered real chamber occupies the interval between the positive
row zero and the smaller of the two column zeroes. -/
theorem core_parameter_chamber {g : Grid ℤ} (hg : g∈candidates) {a b : ℚ} (bp : 0 < b)
    (row : ∀ j, cubeMatrix (coreMatrix g) 2 j = a*cubeMatrix (coreMatrix g) 0 j+b*cubeMatrix (coreMatrix g) 1 j) :
    -a/b < rowCoordinates g 1 ∧
      rowCoordinates g 1 < cubeMatrix (coreMatrix g) 1 2 / cubeMatrix (coreMatrix g) 0 2 := by
  let M := cubeMatrix (coreMatrix g)
  let x := rowCoordinates g
  let y := colCoordinates g
  have d₁ : M 0 0*M 1 1 < M 0 1*M 1 0 := core_minor01 hg
  have x0 : x 0 = 1 := by simp [x,rowCoordinates,row_ne hg]
  have y0 : y 0 = 1 := by simp [y,colCoordinates,col_ne hg]
  have xp (i : I) : 0 < x i := pow_pos (div_pos
    (by exact_mod_cast (factor_pos hg 0 0).1) (by exact_mod_cast (factor_pos hg i 0).1)) _
  have yp (j : I) : 0 < y j := pow_pos (div_pos
    (by exact_mod_cast (factor_pos hg 0 0).2.1) (by exact_mod_cast (factor_pos hg 0 j).2.1)) _
  have h : coupled M x y := core_coupled hg
  obtain ⟨_,row2,_⟩ := (coupling_iff x0 d₁.ne row).mp h
  change -a/b < x 1 ∧ x 1 < M 1 2/M 0 2
  constructor
  · have x2pos := xp 2
    rw [row2] at x2pos
    rw [div_lt_iff₀ bp]
    linarith only [x2pos]
  · have s0 := scaled_grid hg 0 0
    have s1 := scaled_grid hg 1 0
    change scaled M x y 0 0*(originScale g:ℚ)^3 = _ at s0
    change scaled M x y 1 0*(originScale g:ℚ)^3 = _ at s1
    simp only [scaled,x0,y0,mul_one,div_one] at s0 s1
    have sp : 0 < (originScale g:ℚ)^3 := pow_pos (by exact_mod_cast origin_pos hg) _
    have gx : (g 0 0:ℚ) < g 1 0 := by exact_mod_cast hg.1.2.2.2.1 0 (by decide : (0:I)<1)
    have ms : M 0 0 < M 1 0/x 1 := by
      apply (mul_lt_mul_iff_right₀ sp).mp
      rw [mul_comm _ (M 0 0),mul_comm _ (M 1 0/x 1),s0,s1]
      exact (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) gx
    have dn : M 0 0*x 1-M 1 0 < 0 := sub_neg.mpr ((lt_div_iff₀ (xp 1)).mp ms)
    have ny : M 0 2*x 1-M 1 2 < 0 := by
      rw [← h 1 2]
      exact mul_neg_of_neg_of_pos dn (yp 2)
    have p : 0 < M 0 2 := pow_pos (by exact_mod_cast (factor_pos hg 0 2).2.2) _
    apply (lt_div_iff₀ p).mpr
    have ny' := sub_neg.mp ny
    simpa only [mul_comm (x 1)] using ny'

private theorem core_transposed (g : Grid ℤ) (i j : I) :
    coreMatrix (WholeSquareMixedCubicBand.transpose g) i j = coreMatrix g j i := by
  unfold coreMatrix crossGcd
  exact Nat.gcd_comm _ _

/-- The right kernel yields the second reciprocal-cube equation, with
nonzero coefficients in both equations. -/
theorem core_column_relation {g : Grid ℤ} (hg : g∈candidates) :
    let M := cubeMatrix (coreMatrix g)
    ∃ a b : ℚ, a < 0 ∧ 0 < b ∧ (∀ i, M i 2 = a*M i 0+b*M i 1) ∧
      colCoordinates g 2 = a+b*colCoordinates g 1 := by
  obtain ⟨a,b,an,bp,row,_,coord,_,_⟩ := core_cubic_parameter (WholeSquareSixShiftShared.transposed hg)
  exact ⟨a,b,an,bp,fun i => by simpa only [cubeMatrix,core_transposed] using row i,coord⟩

/-- At fixed cores one rational pole coordinate determines a positive
primitive grid. The common integer scale is recovered by primitivity. -/
theorem parameter_determines_grid {g h : Grid ℤ} (hg : g∈candidates) (hh : h∈candidates)
    (same : coreMatrix g = coreMatrix h) (t : rowCoordinates g 1 = rowCoordinates h 1) : g = h := by
  let M := cubeMatrix (coreMatrix g)
  obtain ⟨a,b,_,_,row,_,hg2,hgy,_⟩ := core_cubic_parameter hg
  have d₁ : M 0 0*M 1 1 < M 0 1*M 1 0 := core_minor01 hg
  have hx0 : rowCoordinates h 0 = 1 := by simp [rowCoordinates,row_ne hh]
  have c : coupled M (rowCoordinates h) (colCoordinates h) := by
    change coupled (cubeMatrix (coreMatrix g)) (rowCoordinates h) (colCoordinates h)
    rw [same]
    exact core_coupled hh
  obtain ⟨_,hh2,hhy⟩ := (coupling_iff hx0 d₁.ne row).mp c
  have x : rowCoordinates g = rowCoordinates h := by
    funext i
    fin_cases i
    · simp [rowCoordinates, row_ne hg, row_ne hh]
    · exact t
    · change rowCoordinates g 2 = rowCoordinates h 2
      rw [hg2,hh2,t]
  have y : colCoordinates g = colCoordinates h := by
    funext j
    rw [hgy j,hhy j,t]
  refine RowUnitFiniteness.eq_of_proportional hg.2 hh.2 (origin_pos hg) (origin_pos hh) (fun i j => ?_)
  have sg := scaled_grid hg i j
  have sh := scaled_grid hh i j
  rw [←same,←x,←y] at sh
  have eq : ((originScale h:ℚ)*(g i j:ℚ))^3 = ((originScale g:ℚ)*(h i j:ℚ))^3 := by
    rw [mul_pow,mul_pow,←sg,←sh]
    ring
  exact_mod_cast (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective eq

def tableBudget (q : Grid ℚ) : ℕ :=
  Finset.univ.lcm fun k : I×I => (q k.1 k.2).num.natAbs * (q k.1 k.2).den

def gridProfile (g : Grid ℤ) : Grid ℚ := fun i j => ratio g i j

private theorem grid_budget (g : Grid ℤ) : tableBudget (gridProfile g) = profileBudget g := rfl

/-- An explicitly finite box of cores suffices to transfer any supplied
algorithm for the fixed-core height bound to the fixed-profile bound. -/
def boundFromCore (cap : Grid ℕ → ℕ) (q : Grid ℚ) : ℕ :=
  (Finset.univ : Finset (I → I → Fin (tableBudget q+1))).sup
    (fun c => cap (fun i j => (c i j).val))

def CoreHeightBound (cap : Grid ℕ → ℕ) : Prop :=
  ∀ g∈candidates, (g 2 2).natAbs ≤ cap (coreMatrix g)

def ProfileHeightBound (cap : Grid ℚ → ℕ) : Prop :=
  ∀ g∈candidates, (g 2 2).natAbs ≤ cap (gridProfile g)

theorem core_bound_to_profile {cap : Grid ℕ → ℕ} (H : CoreHeightBound cap) :
    ProfileHeightBound (boundFromCore cap) := by
  intro g hg
  have budget (i j : I) : coreMatrix g i j ∣ tableBudget (gridProfile g) := by
    rw [grid_budget]
    exact core_dvd_profileBudget hg i j
  have pos : 0 < tableBudget (gridProfile g) := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    rintro ⟨i,j⟩ _
    have np : 0 < (ratio g i j).num.natAbs :=
      Int.natAbs_pos.mpr (Rat.num_pos.mpr (WholeSquareMixedCubicBand.ratio_range hg i j).1).ne'
    exact (mul_pos np (ratio g i j).den_pos).ne'
  let c (i j : I) : Fin (tableBudget (gridProfile g)+1) :=
    ⟨coreMatrix g i j, Nat.lt_succ_of_le (Nat.le_of_dvd pos (budget i j))⟩
  exact (H g hg).trans (Finset.le_sup (f := fun z => cap (fun i j => (z i j).val)) (Finset.mem_univ c))

theorem profile_bound_to_core {cap : Grid ℚ → ℕ} (H : ProfileHeightBound cap) :
    CoreHeightBound (fun c => cap (coreProfile c)) := by
  intro g hg
  have eq : gridProfile g = coreProfile (coreMatrix g) := profile_eq_core hg
  change (g 2 2).natAbs ≤ cap (coreProfile (coreMatrix g))
  rw [←eq]
  exact H g hg

/-- Inside a fixed profile, testing equality of cores only requires the
prime depths at divisors of its computed budget. -/
theorem core_eq_iff_supported_depths {g h : Grid ℤ} (hg : g∈candidates) (hh : h∈candidates)
    (same : gridProfile g = gridProfile h) :
    coreMatrix g = coreMatrix h ↔
      ∀ p : ℕ, p.Prime → p ∣ tableBudget (gridProfile g) → ∀ i j,
        (coreMatrix g i j).factorization p = (coreMatrix h i j).factorization p := by
  constructor
  · intro eq p hp pd i j
    rw [eq]
  · intro depth
    funext i j
    have dg : coreMatrix g i j ∣ tableBudget (gridProfile g) := by rw [grid_budget]; exact core_dvd_profileBudget hg i j
    have dh : coreMatrix h i j ∣ tableBudget (gridProfile g) := by rw [same,grid_budget]; exact core_dvd_profileBudget hh i j
    have gp : coreMatrix g i j ≠ 0 := (factor_pos hg i j).2.2.ne'
    have hp : coreMatrix h i j ≠ 0 := (factor_pos hh i j).2.2.ne'
    have all (p : ℕ) (pp : p.Prime) : (coreMatrix g i j).factorization p = (coreMatrix h i j).factorization p := by
      by_cases good : p ∣ tableBudget (gridProfile g)
      · exact depth p pp good i j
      · rw [Nat.factorization_eq_zero_of_not_dvd (fun h => good (h.trans dg)),
          Nat.factorization_eq_zero_of_not_dvd (fun h => good (h.trans dh))]
    exact Nat.dvd_antisymm
      ((Nat.factorization_prime_le_iff_dvd gp hp).mp (fun p pp => (all p pp).le))
      ((Nat.factorization_prime_le_iff_dvd hp gp).mp (fun p pp => (all p pp).ge))

#print axioms core_bound_to_profile
#print axioms profile_bound_to_core
#print axioms core_eq_iff_supported_depths
#print axioms scaled_additive_iff
#print axioms core_coupled
#print axioms core_column_relation
#print axioms parameter_determines_grid
#print axioms core_row_relation
#print axioms core_cubic_parameter
#print axioms core_parameter_chamber
#print axioms coupling_iff
#print axioms branch_order
#print axioms profile_eq_core
#print axioms core_minor

end OMA.SemiMagicCubes.WholeSquareFixedCoreFibre
