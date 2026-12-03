import WholeSquareXiaoOuterCofactor

/-! A quantitative eight-rational-root test of the cubic gap budget. -/
namespace OMA.SemiMagicCubes.WholeSquareXiaoEightGap

open ResearchClaims WholeSquareXiaoOuterCofactor
open WholeSquareMovingUnits (rawRoot)
open WholeSquareFibreHeightControl (coefficients coordinates)
open WholeSquarePivotDenominatorEscape (ellipse)
open scoped BigOperators

abbrev I := Fin 3

def knownRoots (n : ℤ) : Grid ℤ :=
  ![![rawRoot n 0,rawRoot n 3,rawRoot n 4],
    ![rawRoot n 2,rawRoot n 1,rawRoot n 5],
    ![rawRoot n 6,rawRoot n 7,0]]

/-- Integer line factors on the eight known cells. The missing cell is
represented by zero and imposes no extra divisibility constraint. -/
structure Scaling (n : ℤ) where
  u : I → ℤ
  v : I → ℤ
  up : ∀ i, 0<u i
  vp : ∀ j, 0<v j
  dvd : ∀ i j, u (j-i)*v (j+i)∣knownRoots n i j

def Scaling.P {n : ℤ} (X : Scaling n) := (∏ i, X.u i)*(∏ j, X.v j)

private theorem Scaling.P_pos {n : ℤ} (X : Scaling n) : 0<X.P :=
  mul_pos (Finset.prod_pos fun i _ => X.up i) (Finset.prod_pos fun j _ => X.vp j)

private def pairCharge (i j : Fin 8) : ℤ :=
  let a := (coefficients i).1
  let b := (coefficients i).2.1
  let c := (coefficients i).2.2
  let d := (coefficients j).1
  let e := (coefficients j).2.1
  let f := (coefficients j).2.2
  let u := d*b-a*e
  let v := d*c-a*f
  a*v^2-b*u*v+c*u^2

/-- A common divisor of two evaluations is bounded using a constant
quadratic elimination identity. -/
private theorem pair_dvd {n k : ℤ} {i j : Fin 8} (h : k∣rawRoot n i) (h' : k∣rawRoot n j) :
    k∣pairCharge i j := by
  let a := (coefficients i).1
  let b := (coefficients i).2.1
  let c := (coefficients i).2.2
  let d := (coefficients j).1
  let e := (coefficients j).2.1
  let f := (coefficients j).2.2
  let u := d*b-a*e
  let v := d*c-a*f
  have lin : d*rawRoot n i-a*rawRoot n j=u*n+v := by
    rw [coordinates i,coordinates j]
    dsimp only [u,v,a,b,c,d,e,f]
    ring
  have fd := dvd_sub (dvd_mul_of_dvd_right h d) (dvd_mul_of_dvd_right h' a)
  rw [lin] at fd
  have dd := dvd_sub (dvd_mul_of_dvd_right h (u^2)) (dvd_mul_of_dvd_right fd (a*(u*n-v)+b*u))
  have eq : u^2*rawRoot n i-(a*(u*n-v)+b*u)*(u*n+v)=pairCharge i j := by
    rw [coordinates i]
    change _ = a*v^2-b*u*v+c*u^2
    dsimp only [a,b,c]
    ring
  rwa [eq] at dd

private def rowCharge (i : I) := (![pairCharge 0 1,pairCharge 3 6,pairCharge 2 7] : I → ℤ) i
private def colCharge (j : I) := (![pairCharge 0 5,pairCharge 3 2,pairCharge 1 6] : I → ℤ) j

private theorem charges : ∀ i, (0 < |rowCharge i| ∧ |rowCharge i|≤(10:ℤ)^40) ∧
    (0 < |colCharge i| ∧ |colCharge i|≤(10:ℤ)^40) := by decide +kernel

private theorem row_dvd {n : ℤ} (X : Scaling n) (i : I) : X.u i∣rowCharge i := by
  have hd (i j : I) := (dvd_mul_right (X.u (j-i)) (X.v (j+i))).trans (X.dvd i j)
  fin_cases i
  · exact pair_dvd (hd 0 0) (hd 1 1)
  · exact pair_dvd (hd 0 1) (hd 2 0)
  · exact pair_dvd (hd 1 0) (hd 2 1)

private theorem col_dvd {n : ℤ} (X : Scaling n) (j : I) : X.v j∣colCharge j := by
  have hd (i j : I) := (dvd_mul_left (X.v (j+i)) (X.u (j-i))).trans (X.dvd i j)
  fin_cases j
  · exact pair_dvd (hd 0 0) (hd 1 2)
  · exact pair_dvd (hd 0 1) (hd 1 0)
  · exact pair_dvd (hd 1 1) (hd 2 0)

/-- All six removed scales have uniform bounds even if both removals use
nontrivial content. -/
theorem scale_bound {n : ℤ} (X : Scaling n) : X.P≤((10:ℤ)^40)^6 := by
  let K := (10:ℤ)^40
  have kp : 0<K := by positivity
  have u (i : I) : X.u i≤K := (Int.le_of_dvd (charges i).1.1
    (by simpa only [dvd_abs] using row_dvd X i)).trans (charges i).1.2
  have v (j : I) : X.v j≤K := (Int.le_of_dvd (charges j).2.1
    (by simpa only [dvd_abs] using col_dvd X j)).trans (charges j).2.2
  have bound (f : I → ℤ) (fp : ∀ i, 0 ≤ f i) (fl : ∀ i, f i≤K) : (∏ i, f i)≤K^3 := calc
    _ ≤ ∏ _ : I, K := Finset.prod_le_prod (fun i _ => fp i) (fun i _ => fl i)
    _ = _ := by simp
  have du := bound X.u (fun i => (X.up i).le) u
  have dv := bound X.v (fun j => (X.vp j).le) v
  calc
    _ ≤ K^3*K^3 := mul_le_mul du dv (Finset.prod_nonneg fun j _ => (X.vp j).le) (pow_nonneg kp.le _)
    _ = _ := by dsimp only [K]; ring

theorem lineDifferences_large {n : ℤ} (hn : 100≤n) :
    n^6≤lineDifferences (knownRoots n) := by
  let t := n-100
  have ht : 0 ≤ t := by dsimp [t]; omega
  have h : n=t+100 := by dsimp [t]; omega
  rw [h]
  unfold lineDifferences
  apply le_min
  all_goals
    simp [knownRoots,rawRoot,Fin.prod_univ_three]
    apply sub_nonneg.mp
    ring_nf
    positivity

theorem largest_cube_upper {n : ℤ} (hn : 100≤n) : ellipse n 2 2≤(10:ℤ)^18*n^6 := by
  let t := n-100
  have ht : 0 ≤ t := by dsimp [t]; omega
  have h : n=t+100 := by dsimp [t]; omega
  rw [h]
  simp [ellipse,rawRoot]
  apply sub_nonneg.mp
  ring_nf
  positivity

def outerArms (n : ℤ) := max (rawRoot n 6*rawRoot n 7) (rawRoot n 4*rawRoot n 5)

/-- The extension of `T/Z` uses only the known arms and the common scale. -/
theorem outerArms_large {n : ℤ} (hn : 100≤n) : n^4≤outerArms n := by
  let t := n-100
  have ht : 0 ≤ t := by dsimp [t]; omega
  have h : n=t+100 := by dsimp [t]; omega
  unfold outerArms
  apply le_trans _ (le_max_left _ _)
  rw [h]
  simp [rawRoot]
  apply sub_nonneg.mp
  ring_nf
  positivity

def outerValueProduct (n : ℤ) : ℤ :=
  (ellipse n 2 1-ellipse n 2 0)*(ellipse n 2 2-ellipse n 2 0)*(ellipse n 2 2-ellipse n 2 1)*
  ((ellipse n 1 2-ellipse n 0 2)*(ellipse n 2 2-ellipse n 0 2)*(ellipse n 2 2-ellipse n 1 2))

/-- All six cube differences on the outer lines remain separated even
though the ninth cube value has no rational root on the chosen progression. -/
theorem outerValueProduct_large {n : ℤ} (hn : 100≤n) : n^36≤outerValueProduct n := by
  let t := n-100
  have ht : 0 ≤ t := by dsimp [t]; omega
  have h : n=t+100 := by dsimp [t]; omega
  have gaps :
      n^6≤ellipse n 2 1-ellipse n 2 0 ∧ n^6≤ellipse n 2 2-ellipse n 2 0 ∧
      n^6≤ellipse n 2 2-ellipse n 2 1 ∧ n^6≤ellipse n 1 2-ellipse n 0 2 ∧
      n^6≤ellipse n 2 2-ellipse n 0 2 ∧ n^6≤ellipse n 2 2-ellipse n 1 2 := by
    rw [h]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp [ellipse,rawRoot] <;> apply sub_nonneg.mp <;>
      ring_nf <;> positivity
  obtain ⟨a,b,c,d,e,f⟩ := gaps
  have pos : 0 ≤ n^6 := pow_nonneg (by omega) _
  have ab := mul_le_mul a b pos (pos.trans a)
  have de := mul_le_mul d e pos (pos.trans d)
  have abc := mul_le_mul ab c pos ((mul_nonneg pos pos).trans ab)
  have def' := mul_le_mul de f pos ((mul_nonneg pos pos).trans de)
  calc
    _ = (n^6*n^6*n^6)*(n^6*n^6*n^6) := by ring
    _ ≤ _ := mul_le_mul abc def' (by positivity) ((by positivity : 0 ≤ n^6*n^6*n^6).trans abc)

def commonSum (n : ℤ) := ellipse n 0 0 + ellipse n 1 1 + ellipse n 2 2

def scaleCredit {n : ℤ} (X : Scaling n) : ℤ := (Int.gcd (X.P^3) (commonSum n):ℤ)

/-- The cleared cubic cap fails on the eight-root family for every
choice of compatible positive integer line factors. -/
theorem eight_cubic_failure (C : ℤ) :
    ∃ n : ℤ, 100≤n ∧ ¬ (∃ z : ℚ, (ellipse n 2 2:ℚ)=z^3) ∧
      ∀ X : Scaling n,
        C*ellipse n 2 2*scaleCredit X < lineDifferences (knownRoots n)^3 ∧
        C*X.P < outerArms n := by
  let F := ((10:ℤ)^40)^6
  let M := (max C 0)*(10:ℤ)^18*F^3
  have mp : 0 ≤ M := by
    have h : 0 ≤ max C 0 := le_max_right _ _
    dsimp only [M,F]
    positivity
  let n := 31*(M+100)-1
  have hn : 100≤n := by dsimp only [n]; omega
  have lt : M<n := by dsimp only [n]; omega
  have mod : n ≡ -1 [ZMOD 31] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(M+100), by dsimp only [n]; ring⟩
  refine ⟨n,hn,WholeSquarePivotDenominatorEscape.ninth_non_rational mod,?_⟩
  intro X
  have wp : 0<ellipse n 2 2 := WholeSquarePivotDenominatorEscape.positive hn _ _
  have d0 : 0 ≤ scaleCredit X := by unfold scaleCredit; positivity
  have cp : 0 ≤ max C 0 := le_max_right _ _
  have d : scaleCredit X≤F^3 := by
    have h : scaleCredit X≤X.P^3 := Int.le_of_dvd (pow_pos X.P_pos 3) (Int.gcd_dvd_left _ _)
    exact h.trans (pow_le_pow_left₀ X.P_pos.le (scale_bound X) 3)
  have hp : M<n^12 := lt.trans_le (by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1≤n by omega) (by decide : 1≤12))
  have npos : 0<n := by omega
  have gg := pow_le_pow_left₀ (pow_nonneg npos.le 6) (lineDifferences_large hn) 3
  constructor
  · calc
      _ ≤ max C 0*ellipse n 2 2*scaleCredit X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) wp.le) d0
      _ ≤ (max C 0*((10:ℤ)^18*n^6))*F^3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (largest_cube_upper hn) cp) d d0 (by positivity)
      _ = M*n^6 := by dsimp only [M]; ring
      _ < n^12*n^6 := mul_lt_mul_of_pos_right hp (pow_pos npos 6)
      _ = (n^6)^3 := by ring
      _ ≤ _ := gg
  · have fp : 1≤F := by dsimp [F]; norm_num
    have bound : X.P≤(10:ℤ)^18*F^3 := by
      calc
        _ ≤ F := scale_bound X
        _ ≤ F^3 := by simpa only [pow_one] using pow_le_pow_right₀ fp (by decide : 1≤3)
        _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (by omega) 3) (by norm_num)
    have e : C*X.P≤M := by
      calc
        _ ≤ (max C 0)*X.P := mul_le_mul_of_nonneg_right (le_max_left _ _) X.P_pos.le
        _ ≤ (max C 0)*((10:ℤ)^18*F^3) := mul_le_mul_of_nonneg_left bound cp
        _ = _ := by dsimp only [M]; ring
    have n4 : n≤n^4 := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1≤n by omega) (by decide : 1≤4)
    exact e.trans_lt ((lt.trans_le n4).trans_le (outerArms_large hn))

#print axioms scale_bound
#print axioms lineDifferences_large
#print axioms largest_cube_upper
#print axioms outerArms_large
#print axioms outerValueProduct_large
#print axioms eight_cubic_failure

end OMA.SemiMagicCubes.WholeSquareXiaoEightGap
