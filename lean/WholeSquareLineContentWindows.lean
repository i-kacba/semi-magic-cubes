import WholeSquareAdaptiveLineRadical
import WholeSquareXiaoEightGap

/-! Exact contents and paired start windows at the nine physical crossings. -/
namespace OMA.SemiMagicCubes.WholeSquareLineContentWindows

open ResearchClaims PrimitiveRoots WholeSquareArrangementCross WholeSquarePhysicalScale
open WholeSquareRunge (leftCol rightCol)
open scoped BigOperators
abbrev I := Fin 3

private theorem dvd_content {w : I → ℕ} {d : ℕ} :
    d ∣ lineContent w ↔ ∀ i, d ∣ w i := by
  rw [lineContent, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro h
    exact ⟨h 0,h 1,h 2⟩

private theorem dvd_root {d : ℕ} {x : ℤ} : d ∣ x.natAbs ↔ (d:ℤ) ∣ x :=
  Int.natCast_dvd_natCast.symm.trans Int.dvd_natAbs

/-- The common root content is detected at every cross, to all prime powers. -/
theorem crossing_gcd {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    Nat.gcd (rowScale g i) (colScale g j) = lineContent (rowScale g) := by
  have every {d : ℕ} (a : d ∣ rowScale g i) (b : d ∣ colScale g j) :
      ∀ k l, d ∣ (g k l).natAbs := by
    intro k l
    have ar (l : I) : (d:ℤ) ∣ g i l := dvd_root.mp ((dvd_content.mp a) l)
    have bc (k : I) : (d:ℤ) ∣ g k j := dvd_root.mp ((dvd_content.mp b) k)
    apply dvd_root.mpr
    apply (Int.pow_dvd_pow_iff (by decide : (3:ℕ) ≠ 0)).mp
    rw [show g k l^3 = g k j^3+g i l^3-g i j^3 by
      linarith only [AxialSearch.rectangle hg i k j l]]
    exact dvd_sub (dvd_add (pow_dvd_pow_of_dvd (bc k) 3) (pow_dvd_pow_of_dvd (ar l) 3))
      (pow_dvd_pow_of_dvd (ar j) 3)
  apply Nat.dvd_antisymm
  · exact dvd_content.mpr (fun k => dvd_content.mpr (every (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..) k))
  · have all := dvd_content.mp (dvd_refl (lineContent (rowScale g)))
    exact Nat.dvd_gcd (all i) (dvd_content.mpr (fun k => (dvd_content.mp (all k)) j))

theorem common_axis_gcd (g : Grid ℤ) :
    lineContent (rowScale g) = lineContent (colScale g) := by
  apply Nat.dvd_antisymm
  · exact dvd_content.mpr (fun j => dvd_content.mpr (fun i =>
      dvd_content.mp (dvd_content.mp (dvd_refl (lineContent (rowScale g))) i) j))
  · exact dvd_content.mpr (fun i => dvd_content.mpr (fun j =>
      dvd_content.mp (dvd_content.mp (dvd_refl (lineContent (colScale g))) j) i))

/-- The scale of a comparison row cancels uniformly at every column. -/
theorem same_axis_gcd {g : Grid ℤ} (hg : SortedRootGrid g) (i k j : I) :
    Nat.gcd (rowScale g i) (g k j).natAbs = Nat.gcd (rowScale g i) (rowScale g k) := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left ..) (dvd_content.mpr ?_)
    let d := Nat.gcd (rowScale g i) (g k j).natAbs
    have ar (l : I) : (d:ℤ) ∣ g i l := dvd_root.mp
      ((dvd_content.mp (Nat.gcd_dvd_left (rowScale g i) (g k j).natAbs)) l)
    have b : (d:ℤ) ∣ g k j := dvd_root.mp (Nat.gcd_dvd_right ..)
    intro l
    apply dvd_root.mpr
    apply (Int.pow_dvd_pow_iff (by decide : (3:ℕ) ≠ 0)).mp
    rw [show g k l^3=g k j^3+g i l^3-g i j^3 by
      linarith only [AxialSearch.rectangle hg i k j l]]
    exact dvd_sub (dvd_add (pow_dvd_pow_of_dvd b 3) (pow_dvd_pow_of_dvd (ar l) 3))
      (pow_dvd_pow_of_dvd (ar j) 3)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..)
      ((Nat.gcd_dvd_right ..).trans ((dvd_content.mp (dvd_refl (rowScale g k))) j))

theorem row_eq_content {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    g i j = (rowScale g i:ℤ)*rowRoot g i j := (WholeSquareAdaptiveLineRadical.rowLine hg i).eq j

theorem col_eq_content {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    g i j = (colScale g j:ℤ)*colRoot g i j :=
  row_eq_content (AxialSearch.transpose_grid hg) j i

theorem row_start_den {g : Grid ℤ} (hg : SortedRootGrid g) (i k j : I) :
    ((g k j:ℚ)/(rowScale g i:ℚ)).den =
      rowScale g i / Nat.gcd (rowScale g i) (rowScale g k) := by
  have dp : (0:ℤ) < (rowScale g i:ℤ) := (WholeSquareAdaptiveLineRadical.rowLine hg i).pos
  rw [← Int.cast_natCast, ← Rat.divInt_eq_div, Rat.den_divInt, if_neg dp.ne']
  change rowScale g i / Nat.gcd (rowScale g i) (g k j).natAbs = _
  rw [same_axis_gcd hg]

/-- At the shared base, the two rational root starts multiply to a
positive integer. Each content cancels against the perpendicular start. -/
theorem crossed_start {g : Grid ℤ} (hg : SortedRootGrid g) (i j k l : I) :
    ((g k j:ℚ)/(rowScale g i:ℚ))*((g i l:ℚ)/(colScale g j:ℚ)) =
      (rowRoot g i l:ℚ)*colRoot g k j := by
  have dp : (0:ℤ) < (rowScale g i:ℤ) := (WholeSquareAdaptiveLineRadical.rowLine hg i).pos
  have ep : (0:ℤ) < (colScale g j:ℤ) :=
    (WholeSquareAdaptiveLineRadical.rowLine (AxialSearch.transpose_grid hg) j).pos
  have d0 : (rowScale g i:ℚ) ≠ 0 := by exact_mod_cast dp.ne'
  have e0 : (colScale g j:ℚ) ≠ 0 := by exact_mod_cast ep.ne'
  rw [col_eq_content hg k j,row_eq_content hg i l]
  push_cast
  field_simp

/-- The maximum takes both shifted starts on each axis into account. -/
def windowProduct (g : Grid ℤ) (i j : I) :=
  rowRoot g i (rightCol j)*colRoot g (rightCol i) j

theorem window_positive {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    0 < windowProduct g i j := by
  unfold windowProduct
  apply Nat.mul_pos
  · by_contra! h
    have a : rowRoot g i (rightCol j)=0 := by omega
    have e := row_eq_content hg i (rightCol j)
    simp [a] at e
    exact (hg.2.1 i (rightCol j)).ne' e
  · by_contra! h
    have a : colRoot g (rightCol i) j=0 := by omega
    have e := col_eq_content hg (rightCol i) j
    simp [a] at e
    exact (hg.2.1 (rightCol i) j).ne' e

/-- Two physical roots bound the largest root by applying the integral
cube-gap inequality on one axis and then on the other. -/
theorem two_column_cells {g : Grid ℤ} (hg : SortedRootGrid g) {a b : I} (ab : a < b) (j : I) :
    g 2 2^4 < (g b j)^9 := by
  let V := (g b j)^3-(g a j)^3
  have gap := AxialSearch.square_lt_cube_gap (hg.2.1 a 2) (hg.2.2.2.1 2 ab)
  have rect := AxialSearch.rectangle hg a b j 2
  have H : g b 2^2 < V := by
    dsimp [V]
    linarith only [gap,rect]
  have next := AxialSearch.square_lt_cube_gap (hg.2.1 2 0)
    (hg.2.2.1 2 (by decide : (0:I)<2))
  have rect' := AxialSearch.rectangle hg b 2 0 2
  have L : g 2 2^2 < g b 2^3 := by
    nlinarith only [next,rect',pow_pos (hg.2.1 b 0) 3]
  have R := pow_lt_pow_left₀ L (sq_nonneg _) (by decide : 2 ≠ 0)
  have S := pow_lt_pow_left₀ H (sq_nonneg _) (by decide : 3 ≠ 0)
  have B : V < g b j^3 := by dsimp [V]; linarith only [pow_pos (hg.2.1 a j) 3]
  have C := pow_lt_pow_left₀ B ((sq_nonneg (g b 2)).trans H.le) (by decide : 3 ≠ 0)
  have R' : g 2 2^4 < g b 2^6 := by simpa only [← pow_mul] using R
  have S' : g b 2^6 < V^3 := by simpa only [← pow_mul] using S
  have C' : V^3 < g b j^9 := by simpa only [← pow_mul] using C
  exact R'.trans (S'.trans C')

theorem two_row_cells {g : Grid ℤ} (hg : SortedRootGrid g) {a b : I} (ab : a < b) (i : I) :
    g 2 2^4 < (g i b)^9 :=
  two_column_cells (AxialSearch.transpose_grid hg) ab i

/-- A positive fourth corner forces at least one of the larger physical
starts to have cube at most twice the cube of the crossed product. -/
theorem one_small_arm {D E a b : ℤ} (dp : 0 < D) (ep : 0 < E)
    (ap : 0 < a) (bp : 0 < b) (rect : (D*E)^3 < (D*a)^3+(E*b)^3) :
    (D*a)^3 ≤ 2*(a*b)^3 ∨ (E*b)^3 ≤ 2*(a*b)^3 := by
  by_contra! h
  simp only [mul_pow] at rect h
  have hv : 2*b^3 < D^3 :=
    (mul_lt_mul_iff_right₀ (pow_pos ap 3)).mp (by linarith only [h.1])
  have hw : 2*a^3 < E^3 :=
    (mul_lt_mul_iff_right₀ (pow_pos bp 3)).mp (by linarith only [h.2])
  have p := mul_lt_mul_of_pos_left hv (pow_pos ep 3)
  have q := mul_lt_mul_of_pos_left hw (pow_pos dp 3)
  linarith only [rect,p,q]

/-- The small-arm estimate applies to any choice of one start per axis. -/
theorem physical_small_arm {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j k l : I) :
    let M := (rowRoot g i l:ℤ)*colRoot g k j
    g i l^3 ≤ 2*M^3 ∨ g k j^3 ≤ 2*M^3 := by
  let a := (rowRoot g i l:ℤ)
  let b := (colRoot g k j:ℤ)
  let D := (rowScale g i:ℤ)
  let E := (colScale g j:ℤ)
  have dp : 0 < D := (WholeSquareAdaptiveLineRadical.rowLine hg i).pos
  have ep : 0 < E := (WholeSquareAdaptiveLineRadical.rowLine (AxialSearch.transpose_grid hg) j).pos
  have u : g i l=D*a := row_eq_content hg i l
  have v : g k j=E*b := col_eq_content hg k j
  have ap : 0 < a := pos_of_mul_pos_right (u ▸ hg.2.1 i l) dp.le
  have bp : 0 < b := pos_of_mul_pos_right (v ▸ hg.2.1 k j) ep.le
  have factor : D*E ≤ g i j := by
    have eq := cell_factors hg prim i j
    have eq' := congrArg (fun n : ℕ => (n:ℤ)) eq
    rw [Int.natAbs_of_nonneg (hg.2.1 i j).le] at eq'
    push_cast at eq'
    have h : (0:ℤ)<crossGcd g i j := by
      by_contra! hn
      have z : (crossGcd g i j:ℤ)=0 := by omega
      rw [z,mul_zero] at eq'
      exact (hg.2.1 i j).ne' eq'
    linarith only [eq',mul_le_mul_of_nonneg_left (show 1≤(crossGcd g i j:ℤ) by omega)
      (mul_nonneg dp.le ep.le)]
  have rectangle := AxialSearch.rectangle hg i k j l
  have lt : (D*E)^3 < (D*a)^3+(E*b)^3 := by
    rw [← u, ← v]
    linarith only [rectangle,pow_le_pow_left₀ (mul_nonneg dp.le ep.le) factor 3,
      pow_pos (hg.2.1 k l) 3]
  dsimp only
  rw [u,v]
  exact one_small_arm dp ep ap bp lt

/-- An effective cutoff for any of the nine frames, including a frame
whose mark is the last line in both orders. -/
theorem window_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (i j : I) :
    g 2 2^4 < 8*(windowProduct g i j:ℤ)^9 := by
  have ord (r : I) : leftCol r < rightCol r := by fin_cases r <;> decide
  have finish {x : ℤ} (xp : 0 < x) (h : g 2 2^4<x^9)
      (w : x^3≤2*(windowProduct g i j:ℤ)^3) :
      g 2 2^4<8*(windowProduct g i j:ℤ)^9 := by
    have e := pow_le_pow_left₀ (pow_nonneg xp.le 3) w 3
    rw [mul_pow] at e
    norm_num only [← pow_mul] at e
    exact h.trans_le e
  have a := physical_small_arm hg prim i j (rightCol i) (rightCol j)
  simp only [windowProduct, Nat.cast_mul] at finish ⊢
  rcases a with h | h
  · exact finish (hg.2.1 i (rightCol j)) (two_row_cells hg (ord j) i) h
  · exact finish (hg.2.1 (rightCol i) j) (two_column_cells hg (ord i) j) h

/-- An explicit finite family of binomial cubic equations. An effective
Thue bound gives a suitable value of U for fixed B. -/
def BinomialBound (B U : ℤ) : Prop :=
  ∀ x a b y e : ℤ, 0<x → x≤B → 0<a → a<b → b≤B → 0<y → 0<e →
    y^3-x^3=e^3*(b^3-a^3) → e≤U

private theorem small_row_start {g : Grid ℤ} (hg : SortedRootGrid g)
    {i j k l : I} (ik : i≠k) (jl : j≠l) {B U : ℤ}
    (binomial : BinomialBound B U) (xcap : g i l ≤ B) (bcap : (colRoot g k j:ℤ) ≤ B) :
    g 2 2^4 < (max B (U*B))^9 := by
  have finish {x : ℤ} (xp : 0 < x) (cap : x ≤ max B (U*B)) (h : g 2 2^4 < x^9) :
      g 2 2^4 < (max B (U*B))^9 :=
    h.trans_le (pow_le_pow_left₀ xp.le cap 9)
  rcases lt_or_gt_of_ne jl with hj | hj
  · exact finish (hg.2.1 i l) (xcap.trans (le_max_left ..)) (two_row_cells hg hj i)
  rcases lt_or_gt_of_ne ik with hi | hi
  · let e := (colScale g j:ℤ)
    let a := (colRoot g i j:ℤ)
    let b := (colRoot g k j:ℤ)
    have ep : 0<e := (WholeSquareAdaptiveLineRadical.rowLine (AxialSearch.transpose_grid hg) j).pos
    have A : g i j=e*a := col_eq_content hg i j
    have B' : g k j=e*b := col_eq_content hg k j
    have ap : 0<a := pos_of_mul_pos_right (A ▸ hg.2.1 i j) ep.le
    have ab : a<b := by
      apply (mul_lt_mul_iff_right₀ ep).mp
      simpa only [mul_comm a e,mul_comm b e,←A,←B'] using hg.2.2.2.1 j hi
    have eq : g k l^3-g i l^3=e^3*(b^3-a^3) := by
      have h := AxialSearch.rectangle hg i k j l
      rw [A,B',mul_pow,mul_pow] at h
      linear_combination h
    have eu := binomial (g i l) a b (g k l) e (hg.2.1 i l) xcap ap ab bcap
      (hg.2.1 k l) ep eq
    have ycap : g k j ≤ U*B := by
      rw [B']
      exact mul_le_mul eu bcap (ap.trans ab).le (ep.le.trans eu)
    exact finish (hg.2.1 k j) (ycap.trans (le_max_right ..)) (two_column_cells hg hi j)
  · exact finish (hg.2.1 i l) (xcap.trans (le_max_left ..)) (two_column_cells hg hi l)

/-- A bound on a single chosen product also suffices with the explicit
binomial Thue input, even when both chosen starts are the smaller ones. -/
theorem single_start_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {i j k l : I} (ik : i≠k) (jl : j≠l) {B U : ℤ} (Bp : 0<B)
    (binomial : BinomialBound (2*B) U)
    (cap : (rowRoot g i l:ℤ)*colRoot g k j≤B) :
    g 2 2^4 < (max (2*B) (U*(2*B)))^9 := by
  let a := (rowRoot g i l:ℤ)
  let b := (colRoot g k j:ℤ)
  change a*b≤B at cap
  have dp : (0:ℤ)<rowScale g i := (WholeSquareAdaptiveLineRadical.rowLine hg i).pos
  have ep : (0:ℤ)<colScale g j :=
    (WholeSquareAdaptiveLineRadical.rowLine (AxialSearch.transpose_grid hg) j).pos
  have ap : 0<a := pos_of_mul_pos_right ((row_eq_content hg i l) ▸ hg.2.1 i l) dp.le
  have bp : 0<b := pos_of_mul_pos_right ((col_eq_content hg k j) ▸ hg.2.1 k j) ep.le
  have aB : a≤2*B := by
    have h := mul_le_mul_of_nonneg_left (show 1≤b by omega) ap.le
    rw [mul_one] at h
    linarith only [h,cap,Bp]
  have bB : b≤2*B := by
    have h := mul_le_mul_of_nonneg_right (show 1≤a by omega) bp.le
    rw [one_mul] at h
    linarith only [h,cap,Bp]
  have arm {x : ℤ} (h : x^3≤2*(a*b)^3) : x≤2*B := by
    have h' := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg ap.le bp.le) cap 3) (by norm_num : (0:ℤ)≤2)
    apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).le_iff_le.mp
    nlinarith only [h,h',pow_nonneg Bp.le 3]
  rcases physical_small_arm hg prim i j k l with h | h
  · exact small_row_start hg ik jl binomial (arm h) bB
  · exact small_row_start (AxialSearch.transpose_grid hg) jl ik binomial (arm h) aB

theorem row_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (i : I) :
    (∏ j, (g i j).natAbs) =
      (rowScale g i)^3*(∏ j, colScale g j)*(∏ j, crossGcd g i j) := by
  simp only [Fin.prod_univ_three, cell_factors hg prim]
  ring

theorem col_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (j : I) :
    (∏ i, (g i j).natAbs) =
      (colScale g j)^3*(∏ i, rowScale g i)*(∏ i, crossGcd g i j) := by
  simp only [Fin.prod_univ_three, cell_factors hg prim]
  ring

theorem all_window_products (g : Grid ℤ) :
    (∏ i : I, ∏ j : I, windowProduct g i j) =
      (∏ i : I, rowRoot g i 1*(rowRoot g i 2)^2)*
      (∏ j : I, colRoot g 1 j*(colRoot g 2 j)^2) := by
  simp only [Fin.prod_univ_three, windowProduct, show rightCol 0=2 by decide,
    show rightCol 1=2 by decide,show rightCol 2=1 by decide]
  ring


theorem line_cube_divides_gap {g : Grid ℤ} (hg : SortedRootGrid g) (i k j l : I) :
    (rowScale g i:ℤ)^3 ∣ g k j^3-g k l^3 := by
  have E := AxialSearch.rectangle hg i k j l
  rw [show g k j^3-g k l^3=g i j^3-g i l^3 by linarith only [E]]
  exact dvd_sub (pow_dvd_pow_of_dvd (dvd_root.mp ((dvd_content.mp (dvd_refl _)) j)) 3)
    (pow_dvd_pow_of_dvd (dvd_root.mp ((dvd_content.mp (dvd_refl _)) l)) 3)

theorem lcm_cube_divides_gap {g : Grid ℤ} (hg : SortedRootGrid g) (k j l : I) :
    (Finset.univ.lcm fun i : I => (rowScale g i)^3) ∣ (g k j^3-g k l^3).natAbs := by
  apply Finset.lcm_dvd
  intro i _
  exact dvd_root.mpr (by exact_mod_cast line_cube_divides_gap hg i k j l)

theorem crossing_lcm_dvd {g : Grid ℤ} (i j : I) :
    Nat.lcm (rowScale g i) (colScale g j) ∣ (g i j).natAbs :=
  Nat.lcm_dvd ((dvd_content.mp (dvd_refl (rowScale g i))) j)
    ((dvd_content.mp (dvd_refl (colScale g j))) i)

theorem first_four_windows {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {i j : I} (hi : i ≠ 2) (hj : j ≠ 2) :
    (g 2 2).natAbs*crossGcd g i j ≤ windowProduct g i j := by
  have endpoint (r : I) (hr : r ≠ 2) : rightCol r=2 := by
    fin_cases r <;> first | rfl | exact False.elim (hr rfl)
  simpa only [windowProduct,endpoint i hi,endpoint j hj] using crossed_height hg prim i j

/-- If the product of the other positive factors with the fourth
power of the missing root is rational, the root itself is rational. -/
theorem fourth_recovers_root {T A F : ℚ} {z : ℝ} (t : z^3=(T:ℝ))
    (tn : T ≠ 0) (an : A ≠ 0) (e : (A:ℝ)*z^4=(F:ℝ)) :
    z = ((F/(A*T):ℚ):ℝ) := by
  have a0 : (A:ℝ) ≠ 0 := by exact_mod_cast an
  have t0 : (T:ℝ) ≠ 0 := by exact_mod_cast tn
  push_cast
  apply (eq_div_iff (mul_ne_zero a0 t0)).mpr
  rw [← t,← e]
  ring


/-- Completing either affected line product is equivalent to filling its
missing cell, since the two known roots have nonzero rational product. -/
theorem ninth_iff_line_product {T A : ℚ} (an : A ≠ 0) :
    (∃ p : ℚ, T*A^3=p^3) ↔ ∃ z : ℚ, T=z^3 := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p/A,?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ an)]
    exact h
  · rintro ⟨z,rfl⟩
    exact ⟨z*A,(mul_pow z A 3).symm⟩

open WholeSquareMovingUnits (rawRoot)
open WholeSquareXiaoEightGap (knownRoots)
open WholeSquarePivotDenominatorEscape (ellipse)
open WholeSquareFibreHeightControl (coefficients coordinates)

private def pairCharge (i j : Fin 8) : ℤ :=
  let a := (coefficients i).1
  let b := (coefficients i).2.1
  let c := (coefficients i).2.2
  let z := (coefficients j).1
  let u := z*b-a*(coefficients j).2.1
  let v := z*c-a*(coefficients j).2.2
  a*v^2-b*u*v+c*u^2

private theorem pair_divisibility {n d : ℤ} {i j : Fin 8}
    (hi : d ∣ rawRoot n i) (hj : d ∣ rawRoot n j) : d ∣ pairCharge i j := by
  let a := (coefficients i).1
  let b := (coefficients i).2.1
  let c := (coefficients i).2.2
  let z := (coefficients j).1
  let u := z*b-a*(coefficients j).2.1
  let v := z*c-a*(coefficients j).2.2
  have L : z*rawRoot n i-a*rawRoot n j=u*n+v := by
    rw [coordinates i,coordinates j]
    dsimp only [u,v,a,b,c,z]
    ring
  have ld := dvd_sub (dvd_mul_of_dvd_right hi z) (dvd_mul_of_dvd_right hj a)
  rw [L] at ld
  have h := dvd_sub (dvd_mul_of_dvd_right hi (u^2))
    (dvd_mul_of_dvd_right ld (a*(u*n-v)+b*u))
  have eq : u^2*rawRoot n i-(a*(u*n-v)+b*u)*(u*n+v)=pairCharge i j := by
    rw [coordinates i]
    change _ = a*v^2-b*u*v+c*u^2
    dsimp only [a,b,c]
    ring
  rwa [eq] at h

private def rowCharge (i : I) := (![pairCharge 0 3,pairCharge 2 1,pairCharge 6 7] : I → ℤ) i
private def colCharge (j : I) := (![pairCharge 0 2,pairCharge 3 1,pairCharge 4 5] : I → ℤ) j

private theorem charges : ∀ i, (0 < |rowCharge i| ∧ |rowCharge i| ≤ (10:ℤ)^40) ∧
    (0 < |colCharge i| ∧ |colCharge i| ≤ (10:ℤ)^40) := by decide +kernel

/-- The selected pairs are the first two known cells on each physical line.
Their gcd controls every compatible content of that line. -/
theorem ellipse_contents_bounded {n : ℤ} (D E : I → ℤ)
    (hr : ∀ i, D i ∣ knownRoots n i 0 ∧ D i ∣ knownRoots n i 1)
    (hc : ∀ j, E j ∣ knownRoots n 0 j ∧ E j ∣ knownRoots n 1 j) :
    (∀ i, D i ≤ (10:ℤ)^40) ∧ (∀ j, E j ≤ (10:ℤ)^40) := by
  have dr (i : I) : D i ∣ rowCharge i := by
    have d := hr i
    fin_cases i
    · exact pair_divisibility d.1 d.2
    · exact pair_divisibility d.1 d.2
    · exact pair_divisibility d.1 d.2
  have dc (j : I) : E j ∣ colCharge j := by
    have d := hc j
    fin_cases j
    · exact pair_divisibility d.1 d.2
    · exact pair_divisibility d.1 d.2
    · exact pair_divisibility d.1 d.2
  exact ⟨fun i => (Int.le_of_dvd (charges i).1.1
      (by simpa only [dvd_abs] using dr i)).trans (charges i).1.2,
    fun j => (Int.le_of_dvd (charges j).2.1
      (by simpa only [dvd_abs] using dc j)).trans (charges j).2.2⟩

theorem ellipse_values_lower {n : ℤ} (hn : 100 ≤ n) (i j : I) :
    n^6 ≤ ellipse n i j := by
  let t := n-100
  have ht : 0 ≤ t := by dsimp [t]; omega
  have h : n=t+100 := by dsimp [t]; omega
  rw [h]
  fin_cases i <;> fin_cases j <;> simp [ellipse,rawRoot] <;> apply sub_nonneg.mp <;>
    ring_nf <;> positivity

/-- One eight-cube perimeter makes every product of two normalized cube
readings arbitrarily large, for every compatible choice of contents. -/
theorem eight_window_escape (B : ℤ) :
    ∃ n : ℤ, 100 ≤ n ∧ ¬ (∃ z : ℚ, (ellipse n 2 2:ℚ)=z^3) ∧
      ∀ D E : I → ℤ, (∀ i, 0<D i) → (∀ j, 0<E j) →
        (∀ i, D i ∣ knownRoots n i 0 ∧ D i ∣ knownRoots n i 1) →
        (∀ j, E j ∣ knownRoots n 0 j ∧ E j ∣ knownRoots n 1 j) →
        ∀ i j k l x y, B*(D i*E j)^3 < ellipse n k l*ellipse n x y := by
  let K := (10:ℤ)^40
  let M := max B 0*(K*K)^3
  have kp : 0 < K := by positivity
  have b0 : 0 ≤ max B 0 := le_max_right _ _
  have m0 : 0 ≤ M := mul_nonneg b0 (pow_nonneg (mul_nonneg kp.le kp.le) 3)
  let n := 31*(M+100)-1
  have hn : 100≤n := by dsimp only [n]; omega
  have mn : M<n := by dsimp only [n]; omega
  have mod : n ≡ -1 [ZMOD 31] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(M+100), by dsimp only [n]; ring⟩
  refine ⟨n,hn,WholeSquarePivotDenominatorEscape.ninth_non_rational mod,?_⟩
  intro D E dp ep hr hc i j k l x y
  obtain ⟨dh,eh⟩ := ellipse_contents_bounded D E hr hc
  have arm := mul_le_mul (dh i) (eh j) (ep j).le kp.le
  have powarm := pow_le_pow_left₀ (mul_nonneg (dp i).le (ep j).le) arm 3
  have bound : B*(D i*E j)^3 ≤ M :=
    (mul_le_mul_of_nonneg_right (le_max_left B 0) (pow_nonneg (mul_nonneg (dp i).le (ep j).le) 3)).trans
      (mul_le_mul_of_nonneg_left powarm b0)
  have n0 : 0 ≤ n := by omega
  have n1 : 1 ≤ n := by omega
  have np : n ≤ n^6 := by
    calc
      n = n*1 := by ring
      _ ≤ n*n^5 := mul_le_mul_of_nonneg_left (one_le_pow₀ n1) n0
      _ = n^6 := by ring
  have p := np.trans (ellipse_values_lower hn k l)
  have q : 1 ≤ ellipse n x y := n1.trans (np.trans (ellipse_values_lower hn x y))
  have prod : n ≤ ellipse n k l*ellipse n x y := by
    simpa only [mul_one] using mul_le_mul p q (by norm_num : (0:ℤ) ≤ 1) (n0.trans p)
  exact bound.trans_lt (mn.trans_le prod)

#print axioms crossing_gcd
#print axioms common_axis_gcd
#print axioms same_axis_gcd
#print axioms row_eq_content
#print axioms col_eq_content
#print axioms row_start_den
#print axioms crossed_start
#print axioms window_positive
#print axioms two_column_cells
#print axioms two_row_cells
#print axioms one_small_arm
#print axioms physical_small_arm
#print axioms window_cutoff
#print axioms single_start_cutoff
#print axioms row_product
#print axioms col_product
#print axioms all_window_products
#print axioms line_cube_divides_gap
#print axioms lcm_cube_divides_gap
#print axioms crossing_lcm_dvd
#print axioms first_four_windows
#print axioms fourth_recovers_root
#print axioms ninth_iff_line_product
#print axioms ellipse_contents_bounded
#print axioms ellipse_values_lower
#print axioms eight_window_escape

end OMA.SemiMagicCubes.WholeSquareLineContentWindows
