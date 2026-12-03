import WholeSquareArrangementCross
import WholeSquareOneLineGlobalHeight

/-! Reconstruction of physical roots from full row and column normalizations. -/
namespace OMA.SemiMagicCubes.WholeSquarePhysicalScale

open ResearchClaims PrimitiveRoots WholeSquareArrangementCross
open WholeSquareSingleLineHeight WholeSquareOneLineHeight WholeSquareRunge

abbrev rowScale (g : Grid ℤ) (i : Fin 3) := lineContent (row g i)
abbrev colScale (g : Grid ℤ) (j : Fin 3) := lineContent (col g j)

def rowRoot (g : Grid ℤ) (i j : Fin 3) := row g i j / rowScale g i
def colRoot (g : Grid ℤ) (i j : Fin 3) := col g j i / colScale g j

abbrev rowHeight (g : Grid ℤ) (i : Fin 3) := rowRoot g i 2
abbrev colHeight (g : Grid ℤ) (j : Fin 3) := colRoot g 2 j

def crossGcd (g : Grid ℤ) (i j : Fin 3) := Nat.gcd (rowRoot g i j) (colRoot g i j)

private theorem divides (w : Fin 3 → ℕ) (j : Fin 3) : lineContent w ∣ w j := by
  unfold lineContent
  fin_cases j
  · exact Nat.gcd_dvd_left _ _
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)

private theorem divides_all {w : Fin 3 → ℕ} {d : ℕ} (dv : ∀ i, d∣w i) :
    d ∣ lineContent w := Nat.dvd_gcd (dv 0) (Nat.dvd_gcd (dv 1) (dv 2))

private theorem scale_pos {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∀ i, 0<rowScale g i) ∧ (∀ j, 0<colScale g j) :=
  ⟨fun i => Nat.pos_of_dvd_of_pos (divides (row g i) 0) (Int.natAbs_pos.mpr (hg.2.1 i 0).ne'),
    fun j => Nat.pos_of_dvd_of_pos (divides (col g j) 0) (Int.natAbs_pos.mpr (hg.2.1 0 j).ne')⟩

private theorem row_eq (g : Grid ℤ) (i j : Fin 3) : row g i j = rowScale g i * rowRoot g i j :=
  (Nat.mul_div_cancel' (divides (row g i) j)).symm

private theorem col_eq (g : Grid ℤ) (i j : Fin 3) : col g j i = colScale g j * colRoot g i j :=
  (Nat.mul_div_cancel' (divides (col g j) i)).symm

/-- All full contents, including common prime powers, are removed
by the two normalizations at a single cell. -/
theorem cell_reconstruction {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : Fin 3) :
    (g i j).natAbs = Nat.lcm (rowRoot g i j) (colRoot g i j) ∧
    rowRoot g i j = colScale g j * crossGcd g i j ∧
    colRoot g i j = rowScale g i * crossGcd g i j := by
  let d := rowScale g i
  let e := colScale g j
  have co : d.Coprime e := cross_contents_coprime hg prim i j
  obtain ⟨u,hu⟩ : d*e∣(g i j).natAbs :=
    co.mul_dvd_of_dvd_of_dvd (divides (row g i) j) (divides (col g j) i)
  have f : rowRoot g i j=e*u := by
    change (g i j).natAbs/d=e*u
    rw [hu,mul_assoc,Nat.mul_div_cancel_left _ ((scale_pos hg).1 i)]
  have k : colRoot g i j=d*u := by
    change (g i j).natAbs/e=d*u
    rw [hu,mul_comm d e,mul_assoc,Nat.mul_div_cancel_left _ ((scale_pos hg).2 j)]
  have core : crossGcd g i j=u := by
    unfold crossGcd
    rw [f,k,Nat.gcd_mul_right,co.symm.gcd_eq_one,one_mul]
  refine ⟨?_,by rw [core]; exact f,by rw [core]; exact k⟩
  rw [f,k,Nat.lcm_mul_right,co.symm.lcm_eq_mul,hu,mul_comm d e]

theorem height_eq_lcm {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    (g 2 2).natAbs = Nat.lcm (rowHeight g 2) (colHeight g 2) :=
  (cell_reconstruction hg prim 2 2).1

theorem cell_factors {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : Fin 3) : (g i j).natAbs = rowScale g i * colScale g j * crossGcd g i j := by
  change row g i j = _
  rw [row_eq g i j, (cell_reconstruction hg prim i j).2.1, mul_assoc]

/-- The common factor of a whole normalized column is exactly its
original column content. No row scale contributes to it. -/
theorem gcd_rows_at_column {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (j : Fin 3) : lineContent (fun i => rowRoot g i j) = colScale g j := by
  apply Nat.dvd_antisymm
  · apply divides_all
    intro i
    rw [show col g j i = row g i j by rfl,row_eq]
    exact (divides (fun k => rowRoot g k j) i).trans (dvd_mul_left _ _)
  · apply divides_all
    intro i
    rw [(cell_reconstruction hg prim i j).2.1]
    exact dvd_mul_right _ _

theorem gcd_columns_at_row {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i : Fin 3) : lineContent (fun j => colRoot g i j) = rowScale g i := by
  apply Nat.dvd_antisymm
  · apply divides_all
    intro j
    rw [show row g i j = col g j i by rfl,col_eq]
    exact (divides (fun k => colRoot g i k) j).trans (dvd_mul_left _ _)
  · apply divides_all
    intro j
    rw [(cell_reconstruction hg prim i j).2.2]
    exact dvd_mul_right _ _

theorem height_eq_opposite_content {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    (g 2 2).natAbs = rowHeight g 2 * lineContent (colHeight g) ∧
    (g 2 2).natAbs = colHeight g 2 * lineContent (rowHeight g) := by
  rw [gcd_columns_at_row hg prim 2, gcd_rows_at_column hg prim 2]
  exact ⟨(row_eq g 2 2).trans (mul_comm _ _), (col_eq g 2 2).trans (mul_comm _ _)⟩

/-- Only the least common multiple of the two outer endpoint multiples
is needed. Multiples for the other four lines give two further divisors. -/
theorem height_dvd_endpoint_budgets {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (A B : Fin 3 → ℕ) (ha : ∀ i, rowHeight g i∣A i) (hb : ∀ j, colHeight g j∣B j) :
    (g 2 2).natAbs ∣ Nat.lcm (A 2) (B 2) ∧
    (g 2 2).natAbs ∣ A 2 * lineContent B ∧
    (g 2 2).natAbs ∣ B 2 * lineContent A := by
  have dr : rowScale g 2 ∣ lineContent B := by
    rw [←gcd_columns_at_row hg prim]
    exact divides_all (fun j => (divides (fun k => colHeight g k) j).trans (hb j))
  have dc : colScale g 2 ∣ lineContent A := by
    rw [←gcd_rows_at_column hg prim]
    exact divides_all (fun i => (divides (fun k => rowHeight g k) i).trans (ha i))
  refine ⟨?_,?_,?_⟩
  · rw [height_eq_lcm hg prim]
    exact Nat.lcm_dvd ((ha 2).trans (Nat.dvd_lcm_left _ _))
      ((hb 2).trans (Nat.dvd_lcm_right _ _))
  · change row g 2 2 ∣ _
    rw [row_eq,mul_comm]
    exact Nat.mul_dvd_mul (ha 2) dr
  · change col g 2 2 ∣ _
    rw [col_eq,mul_comm]
    exact Nat.mul_dvd_mul (hb 2) dc

private theorem rectangle_product {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    g i j*g 2 2 ≤ g i 2*g 2 j := by
  have cb := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3))
  apply cb.le_iff_le.mp
  rw [mul_pow,mul_pow]
  have h := AxialSearch.rectangle hg i 2 j 2
  have eq : g i 2^3*g 2 j^3-g i j^3*g 2 2^3 =
      (g i 2^3-g i j^3)*(g 2 j^3-g i j^3) := by
    linear_combination -g i j^3*h
  have a : g i j^3 ≤ g i 2^3 := cb.monotone ((hg.2.2.1 i).monotone (Fin.le_last j))
  have b : g i j^3 ≤ g 2 j^3 := cb.monotone ((hg.2.2.2.1 j).monotone (Fin.le_last i))
  linarith only [eq,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

/-- A sharp crossed height bound with the full intersection gcd.
Either line can be chosen independently of its position. -/
theorem crossed_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : Fin 3) :
    (g 2 2).natAbs * crossGcd g i j ≤ rowHeight g i * colHeight g j := by
  let d := rowScale g i
  let e := colScale g j
  have h := rectangle_product hg i j
  have hn : (g i j).natAbs*(g 2 2).natAbs ≤ (g i 2).natAbs*(g 2 j).natAbs := by
    have hc : ((g i j).natAbs:ℤ)*((g 2 2).natAbs:ℤ) ≤
        ((g i 2).natAbs:ℤ)*((g 2 j).natAbs:ℤ) := by
      simpa only [Int.natAbs_of_nonneg (hg.2.1 _ _).le] using h
    exact_mod_cast hc
  change _ ≤ row g i 2 * col g j 2 at hn
  rw [cell_factors hg prim i j,row_eq g i 2,col_eq g 2 j] at hn
  apply Nat.le_of_mul_le_mul_left (c:=d*e) _ (Nat.mul_pos ((scale_pos hg).1 i) ((scale_pos hg).2 j))
  change ((d*e)*crossGcd g i j)*(g 2 2).natAbs ≤
      (d*rowHeight g i)*(e*colHeight g j) at hn
  calc
    _ = ((d*e)*crossGcd g i j)*(g 2 2).natAbs := by ring
    _ ≤ (d*rowHeight g i)*(e*colHeight g j) := hn
    _ = _ := by ring

/-- The residual gcds on the five far cells bound all four interior gcds. -/
theorem crossed_gcd_product {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : Fin 3) :
    crossGcd g i j * crossGcd g 2 2 ≤ crossGcd g i 2 * crossGcd g 2 j := by
  let d := rowScale g 2
  let e := colScale g 2
  have h := crossed_height hg prim i j
  change (g 2 2).natAbs * crossGcd g i j ≤ rowRoot g i 2 * colRoot g 2 j at h
  rw [cell_factors hg prim 2 2,
    (cell_reconstruction hg prim i 2).2.1,
    (cell_reconstruction hg prim 2 j).2.2] at h
  change ((d*e)*crossGcd g 2 2)*crossGcd g i j ≤
    (e*crossGcd g i 2)*(d*crossGcd g 2 j) at h
  apply Nat.le_of_mul_le_mul_left (c:=d*e) _ (Nat.mul_pos ((scale_pos hg).1 2) ((scale_pos hg).2 2))
  calc
    _ = ((d*e)*crossGcd g 2 2)*crossGcd g i j := by ring
    _ ≤ (e*crossGcd g i 2)*(d*crossGcd g 2 j) := h
    _ = _ := by ring

/-- Keeping the gcd of the two other reduced widths gives the cancellation
in the one-orientation bound without support restrictions. -/
theorem height_with_width_gcd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L M N : Line g) (far : L.r=2) (hm : M.r=leftCol L.r) (hn : N.r=rightCol L.r) :
    g 2 2 * (Nat.gcd (width g L.d M.r) (width g L.d N.r):ℤ) <
      L.a 2 * M.a 2 * N.a 2 := by
  let a := width g L.d M.r
  let b := width g L.d N.r
  have dl : L.d=(Nat.lcm a b:ℤ) := by
    dsimp [a,b]
    rw [hm,hn]
    exact scale_eq_lcm hg L prim
  have eq : g 2 2 = L.d*L.a 2 := by simpa only [far] using L.eq 2
  have la : 0<L.a 2 := pos_of_mul_pos_right (eq ▸ hg.2.1 2 2) L.pos.le
  have p := mul_lt_mul'' (width_lt_normalized_height hg L M)
    (width_lt_normalized_height hg L N) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have id : (Nat.lcm a b:ℤ)*(Nat.gcd a b:ℤ)=(a:ℤ)*(b:ℤ) := by
    exact_mod_cast (show Nat.lcm a b * Nat.gcd a b=a*b by rw [mul_comm (Nat.lcm a b),Nat.gcd_mul_lcm])
  have scaled : L.d * (Nat.gcd a b:ℤ) = (a:ℤ)*(b:ℤ) :=
    (congrArg (fun x : ℤ => x*(Nat.gcd a b:ℤ)) dl).trans id
  change g 2 2 * (Nat.gcd a b:ℤ) < L.a 2 * M.a 2 * N.a 2
  calc
    _ = L.a 2*(L.d*(Nat.gcd a b:ℤ)) := by rw [eq]; ring
    _ = L.a 2*((a:ℤ)*(b:ℤ)) := congrArg (fun x : ℤ => L.a 2 * x) scaled
    _ < L.a 2*(M.a 2*N.a 2) := mul_lt_mul_of_pos_left p la
    _ = _ := by ring

/-- Two ordered parallel lines with common physical cube differences
give the three rational cube classes used in the fixed-ratio cover. -/
theorem parallel_ratios {a b : Fin 3 → ℚ} {d e H : ℚ}
    (hd : 0<d) (hb : ∀ j, 0<b j) (inc : StrictMono b) (hH : 0<H)
    (shift : ∀ j, (e*b j)^3-(d*a j)^3=H) :
    let L := (e/d)^3
    let r := fun j => (a j/b j)^3
    StrictMono r ∧ (∀ j, 0 < L-r j) ∧
      ∀ j, (b 0/b j)^3=(L-r j)/(L-r 0) := by
  dsimp only
  have hd3 := pow_pos hd 3
  have hb3 (j : Fin 3) := pow_pos (hb j) 3
  have gap (j : Fin 3) : (e/d)^3-(a j/b j)^3 = H/(d^3*b j^3) := by
    rw [div_pow, div_pow]
    field_simp [hd.ne', (hb j).ne']
    simpa only [mul_pow] using shift j
  have pos (j : Fin 3) : 0 < (e/d)^3-(a j/b j)^3 := by
    rw [gap]
    exact div_pos hH (mul_pos hd3 (hb3 j))
  refine ⟨?_,pos,?_⟩
  · intro j k jk
    have hb' : b j^3 < b k^3 := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (inc jk)
    have h := div_lt_div_of_pos_left hH (mul_pos hd3 (hb3 j))
      (mul_lt_mul_of_pos_left hb' hd3)
    rw [←gap,←gap] at h
    linarith only [h]
  · intro j
    rw [gap j,gap 0,div_pow]
    field_simp [hd.ne', (hb j).ne', (hb 0).ne', hH.ne']

#print axioms cell_reconstruction
#print axioms cell_factors
#print axioms height_eq_lcm
#print axioms gcd_rows_at_column
#print axioms gcd_columns_at_row
#print axioms height_eq_opposite_content
#print axioms height_dvd_endpoint_budgets
#print axioms crossed_height
#print axioms crossed_gcd_product
#print axioms height_with_width_gcd
#print axioms parallel_ratios

end OMA.SemiMagicCubes.WholeSquarePhysicalScale
