import WholeSquareXiaoHeight
import WholeSquareTieIndependentParity

/-! Residue divisibility and height estimates on the crossed transversal
array, with the parity-twist branch factors on the aligned chart. -/
namespace OMA.SemiMagicCubes.WholeSquareTieResidualBudget

open ResearchClaims WholeSquareXiaoMatching WholeSquareXiaoHeight
open scoped BigOperators

private theorem three_prod {F : Type*} [CommMonoid F] (f : I→F) (i : I) :
    f i*(f (i+1)*f (i+2))=∏ k, f k := by
  rw [Fin.prod_univ_three]
  fin_cases i
  · change f 0*(f 1*f 2)=f 0*f 1*f 2
    ac_rfl
  · change f 1*(f 2*f 0)=f 0*f 1*f 2
    ac_rfl
  · change f 2*(f 0*f 1)=f 0*f 1*f 2
    ac_rfl

private theorem off_indices (i j k : I) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (j=i+1 ∧ k=i+2) ∨ (k=i+1 ∧ j=i+2) := by
  revert i j k
  decide +kernel

private theorem other_index (i k : I) (ne : i≠k) : k=i+1 ∨ k=i+2 := by
  revert i k
  decide +kernel

def rowTail (r : Grid ℤ) (i : I) := line r (i+1)*line r (i+2)
def colTail (r : Grid ℤ) (j : I) := column r (j+1)*column r (j+2)

end OMA.SemiMagicCubes.WholeSquareTieResidualBudget

namespace OMA.SemiMagicCubes.WholeSquareXiaoHeight.Data

open ResearchClaims WholeSquareXiaoMatching WholeSquareTieResidualBudget
open scoped BigOperators

variable (X : Data)

def flip : Data where
  root i j := X.root j i
  r i j := X.r j i
  u := X.v
  v := X.u
  S := X.S
  rpos i j := X.rpos j i
  up := X.vp
  vp := X.up
  sp := X.sp
  factor i j := by rw [X.factor]; ring
  rows := X.cols
  cols := X.rows
  primitive p hp h := X.primitive p hp (fun i j => h j i)

private theorem u_pos (i : I) : 0 < (X.u i : ℤ) := by exact_mod_cast X.up i
private theorem v_pos (j : I) : 0 < (X.v j : ℤ) := by exact_mod_cast X.vp j
private theorem line_pos (i : I) : 0<line X.r i := Finset.prod_pos fun _ _ => X.rpos _ _
private theorem row_tail_pos (i : I) : 0<rowTail X.r i := mul_pos (X.line_pos _) (X.line_pos _)
private theorem col_tail_pos (j : I) : 0<colTail X.r j := X.flip.row_tail_pos j
private theorem total_pos : 0<total X.r := Finset.prod_pos fun i _ => X.line_pos i

private theorem line_total (r : Grid ℤ) (i : I) : line r i*rowTail r i=total r :=
  three_prod (line r) i

private theorem col_total (r : Grid ℤ) (j : I) : column r j*colTail r j=total r := by
  unfold colTail total
  rw [three_prod (column r)]
  exact Finset.prod_comm

private theorem row_corner_dvd (i j : I) : X.r i j * rowTail X.r i ∣ total X.r := by
  rw [←line_total X.r i]
  exact mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) (dvd_refl _)

private theorem col_corner_dvd (i j : I) : X.r i j * colTail X.r j ∣ total X.r := by
  rw [←col_total X.r j]
  exact mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) (dvd_refl _)

theorem left_coprime {i j : I} (ne : i≠j) : (X.u i).Coprime (X.u j) := by
  by_contra hn
  obtain ⟨p,hp,hi,hj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact ne (X.unique_left hp hi hj)

theorem col_product_cube_dvd : (∏ j, X.v j)^3 ∣ X.S := by
  rw [←Finset.prod_pow]
  apply Fintype.prod_dvd_of_isRelPrime
  · intro j k ne
    exact Nat.coprime_iff_isRelPrime.mp ((X.flip.left_coprime ne).pow 3 3)
  · exact X.scale_dvd_right

theorem row_score_factor (i : I) :
    line X.root i = (X.u i:ℤ)^3 * line X.r i * (∏ j, (X.v j:ℤ)) := by
  simp only [line,Fin.prod_univ_three,X.factor]
  ring

theorem paired_tie_dvd {i k : I} (ne : i≠k) (tie : line X.root i=line X.root k) :
    (X.u i:ℤ)^3 ∣ line X.r k := by
  have v : (∏ j, (X.v j:ℤ)) ≠ 0 :=
    (Finset.prod_pos fun j _ => X.v_pos j).ne'
  rw [X.row_score_factor i,X.row_score_factor k] at tie
  have e := mul_right_cancel₀ v tie
  have c : IsCoprime ((X.u i:ℤ)^3) ((X.u k:ℤ)^3) :=
    (X.left_coprime ne).isCoprime.pow_left.pow_right
  apply c.dvd_of_dvd_mul_left
  rw [←e]
  exact dvd_mul_right _ _

private theorem paired_lines_dvd {i k : I} (ne : i≠k) :
    line X.r i*line X.r k ∣ total X.r := by
  have hk := other_index i k ne
  rw [←line_total X.r i]
  apply mul_dvd_mul_left
  rcases hk with rfl|rfl
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _

/-- The extra cube divisibility in the tied residual budget. -/
theorem tied_scale_cube_dvd_budget {i k : I} (ne : i≠k)
    (tie : line X.root i=line X.root k) :
    ((X.u i:ℤ)*X.u k)^3 ∣ total X.r := by
  rw [mul_pow,mul_comm]
  exact (mul_dvd_mul (X.paired_tie_dvd ne.symm tie.symm)
    (X.paired_tie_dvd ne tie)).trans (X.paired_lines_dvd ne)

private theorem tied_row_cap {a b : I} (ne : a≠b)
    (tie : line X.root a=line X.root b) (i : I) :
    (X.u i:ℤ)^3 ≤ (rowTail X.r i)^2 := by
  have tied_case (j k : I) (nj : j≠k) (eq : line X.root j=line X.root k) :
      (X.u j:ℤ)^3 ≤ (rowTail X.r j)^2 := by
    have d : line X.r k ∣ rowTail X.r j := by
      have hk := other_index j k nj
      rcases hk with rfl|rfl
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
    have le := Int.le_of_dvd (X.line_pos k) (X.paired_tie_dvd nj eq)
    have le' := Int.le_of_dvd (X.row_tail_pos j) d
    have one : (1:ℤ) ≤ rowTail X.r j := X.row_tail_pos j
    nlinarith only [le,le',mul_nonneg (X.row_tail_pos j).le (show 0≤rowTail X.r j-1 by omega)]
  by_cases ia : i=a
  · subst i
    exact tied_case a b ne tie
  by_cases ib : i=b
  · subst i
    exact tied_case b a ne.symm tie.symm
  have hr : line X.r a*line X.r b=rowTail X.r i := by
    rcases off_indices i a b ia ib ne with ⟨ha,hb⟩|⟨hb,ha⟩
    · simp [ha,hb,rowTail]
    · simp [ha,hb,rowTail,mul_comm]
  have hs : ((X.u a:ℤ)*X.u b)^3 ≤ rowTail X.r i := by
    apply Int.le_of_dvd (X.row_tail_pos i)
    rw [←hr,mul_pow,mul_comm]
    exact mul_dvd_mul (X.paired_tie_dvd ne.symm tie.symm) (X.paired_tie_dvd ne tie)
  have he : (X.u i:ℤ)^2 ≤ ((X.u a:ℤ)*X.u b)*rowTail X.r i := by
    have h := mul_le_mul (X.row_compare i a) (X.row_compare i b)
      (X.u_pos i).le (mul_pos (X.u_pos a) (X.line_pos a)).le
    rw [←hr]
    nlinarith only [h]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  have hp := pow_le_pow_left₀ (by positivity) he 3
  calc
    ((X.u i:ℤ)^3)^2 ≤ (((X.u a:ℤ)*X.u b)*rowTail X.r i)^3 := by
      simpa only [←pow_mul,show 3*2=2*3 by decide] using hp
    _ ≤ ((rowTail X.r i)^2)^2 := by
      rw [mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg (X.row_tail_pos i).le 3)]

private theorem col_scale_tail (i j : I) (cap : (X.S:ℤ)≤3*(X.root i j)^3) :
    ((X.v (j+1):ℤ)*X.v (j+2))^3≤3*((X.u i:ℤ)*X.r i j)^3 := by
  have e : (((∏ j, X.v j)^3:ℕ):ℤ) ∣ (X.S:ℤ) :=
    Int.natCast_dvd_natCast.mpr X.col_product_cube_dvd
  have h := (Int.le_of_dvd (by exact_mod_cast X.sp) e).trans cap
  push_cast at h
  rw [←three_prod (fun j => (X.v j:ℤ)) j,X.factor] at h
  apply le_of_mul_le_mul_right _ (pow_pos (X.v_pos j) 3)
  simp only [mul_pow] at h ⊢
  nlinarith only [h]

private theorem col_max_compare (j : I) :
    (X.v j:ℤ)^2 ≤ ((X.v (j+1):ℤ)*X.v (j+2))*colTail X.r j := by
  have h := mul_le_mul (X.col_compare j (j+1)) (X.col_compare j (j+2))
    (X.v_pos j).le (mul_pos (X.v_pos _) (X.flip.line_pos _)).le
  unfold colTail
  nlinarith only [h]

/-- Every tied crossed line gives the nine-exponent height inequality
at a maximal root. The determinant charge is unnecessary. -/
theorem tied_height {a b : I} (ne : a≠b) (tie : line X.root a=line X.root b)
    (i j : I) (cap : (X.S:ℤ)≤3*(X.root i j)^3) :
    (X.root i j)^6≤3*(total X.r)^9 := by
  let r := X.r i j
  let L := rowTail X.r i
  let R := colTail X.r j
  let B := total X.r
  let u : ℤ := X.u i
  let v : ℤ := X.v j
  let W : ℤ := (X.v (j+1):ℤ)*X.v (j+2)
  have rp : 0<r := X.rpos _ _
  have lp : 0<L := X.row_tail_pos _
  have rr : 0<R := X.col_tail_pos _
  have bp : 0<B := X.total_pos
  have up : 0<u := X.u_pos _
  have capU : u^3≤L^2 := X.tied_row_cap ne tie i
  have capL : r*L≤B := Int.le_of_dvd bp (X.row_corner_dvd i j)
  have capR : r*R≤B := Int.le_of_dvd bp (X.col_corner_dvd i j)
  have capV : v^2≤W*R := X.col_max_compare j
  have capW : W^3≤3*(u*r)^3 := X.col_scale_tail i j cap
  have V := pow_le_pow_left₀ (sq_nonneg v) capV 3
  have u9 : u^9≤L^6 := by
    simpa only [←pow_mul] using (pow_le_pow_left₀ (pow_nonneg up.le 3) capU 3)
  have cover : u^9*r^6≤B^6 := by
    calc
      _ ≤ L^6*r^6 := mul_le_mul_of_nonneg_right u9 (pow_nonneg rp.le 6)
      _ = (r*L)^6 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_pos rp lp).le capL 6
  have fact : X.root i j=u*r*v := X.factor i j
  rw [fact]
  calc
    _ = (u*r)^6*(v^2)^3 := by ring
    _ ≤ (u*r)^6*(W*R)^3 := mul_le_mul_of_nonneg_left V (by positivity)
    _ = (u*r)^6*R^3*W^3 := by ring
    _ ≤ (u*r)^6*R^3*(3*(u*r)^3) := mul_le_mul_of_nonneg_left capW (by positivity)
    _ = 3*(u^9*r^6)*(r*R)^3 := by ring
    _ ≤ 3*B^6*B^3 := mul_le_mul
      (mul_le_mul_of_nonneg_left cover (by norm_num))
      (pow_le_pow_left₀ (mul_pos rp rr).le capR 3) (by positivity) (by positivity)
    _ = _ := by ring

/-- The determinant factors by all removed transversal contents cubed. -/
theorem crossed_det_factor :
    (Matrix.of (fun i j => (X.root i j)^3)).det =
      ((∏ i, (X.u i:ℤ))*(∏ j, (X.v j:ℤ)))^3 *
        (Matrix.of (fun i j => (X.r i j)^3)).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, X.factor, Fin.prod_univ_three]
  ring

private theorem split_total : total X.flip.r=total X.r := Finset.prod_comm

/-- Separating the two divisibilities by the common sum also improves
the bound when neither parity has a tie. -/
theorem height_separate_scales (i j : I) (cap : (X.S:ℤ)≤3*(X.root i j)^3) :
    (X.root i j)^3≤9*(total X.r)^9 := by
  let r := X.r i j
  let L := rowTail X.r i
  let R := colTail X.r j
  let B := total X.r
  let u : ℤ := X.u i
  let v : ℤ := X.v j
  let V : ℤ := (X.v (j+1):ℤ)*X.v (j+2)
  let U : ℤ := (X.u (i+1):ℤ)*X.u (i+2)
  have rp : 0<r := X.rpos _ _
  have lp : 0<L := X.row_tail_pos _
  have rr : 0<R := X.col_tail_pos _
  have bp : 0<B := X.total_pos
  have up : 0<u := X.u_pos _
  have vp : 0<v := X.v_pos _
  have vu : v^2≤V*R := X.col_max_compare j
  have uv : u^2≤U*L := X.flip.col_max_compare i
  have cv : V^3≤3*(u*r)^3 := X.col_scale_tail i j cap
  have cu : U^3≤3*(v*r)^3 := X.flip.col_scale_tail j i cap
  have v6 : v^6≤3*(u*r)^3*R^3 := by
    calc
      _ = (v^2)^3 := by ring
      _ ≤ (V*R)^3 := pow_le_pow_left₀ (sq_nonneg v) vu 3
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right cv (pow_nonneg rr.le 3)
  have u6 : u^6≤3*(v*r)^3*L^3 := by
    calc
      _ = (u^2)^3 := by ring
      _ ≤ (U*L)^3 := pow_le_pow_left₀ (sq_nonneg u) uv 3
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right cu (pow_nonneg lp.le 3)
  have uv3 : u^3*v^3≤9*(r^2*L*R)^3 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<u^3*v^3)
    nlinarith only [mul_le_mul u6 v6 (by positivity) (by positivity)]
  have rd : r∣B :=
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)).trans
      (Finset.dvd_prod_of_mem (line X.r) (Finset.mem_univ i))
  have dvd := mul_dvd_mul (mul_dvd_mul (X.row_corner_dvd i j)
    (X.col_corner_dvd i j)) rd
  have le : r^3*L*R≤B^3 := by
    have e : r^3*L*R=(r*L*(r*R))*r := by ring
    rw [e]
    apply Int.le_of_dvd (pow_pos bp 3)
    simpa only [pow_succ, pow_zero, one_mul] using dvd
  have fact : X.root i j=u*r*v := X.factor i j
  rw [fact]
  calc
    _ = r^3*(u^3*v^3) := by ring
    _ ≤ r^3*(9*(r^2*L*R)^3) := mul_le_mul_of_nonneg_left uv3 (by positivity)
    _ = 9*(r^3*L*R)^3 := by ring
    _ ≤ 9*(B^3)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) le 3) (by norm_num)
    _ = _ := by ring

end OMA.SemiMagicCubes.WholeSquareXiaoHeight.Data

namespace OMA.SemiMagicCubes.WholeSquareTieResidualBudget

open ResearchClaims WholeSquareXiaoMatching WholeSquareXiaoHeight
open scoped BigOperators

open WholeSquarePrimitiveFiniteness (candidates)

private theorem grid_cap {g : Grid ℤ} (hg : g∈candidates) :
    ((gridData hg).S:ℤ)≤3*(g 2 2)^3 := by
  let X := gridData hg
  have each (i j : I) : X.root i j≤g 2 2 := by
    change cross g i j≤g 2 2
    unfold cross
    exact ((hg.1.2.2.1 _).monotone (by omega)).trans
      ((hg.1.2.2.2.1 2).monotone (by omega))
  change (X.S:ℤ)≤3*(g 2 2)^3
  rw [←X.rows 0,Fin.sum_univ_three]
  have cube := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone
  linarith only [cube (each 0 0),cube (each 0 1),cube (each 0 2)]

theorem grid_tied_height {g : Grid ℤ} (hg : g∈candidates)
    (tie : (∃ a b : I,a≠b ∧ line (cross g) a=line (cross g) b) ∨
      (∃ a b : I,a≠b ∧ column (cross g) a=column (cross g) b)) :
    (g 2 2)^6≤3*(budget g:ℤ)^9 := by
  let X := gridData hg
  have B : total X.r=(budget g:ℤ) := by simp only [total,budget,Nat.cast_prod,X,gridData]
  have eq : X.root 0 1=g 2 2 := rfl
  rcases tie with ⟨a,b,ne,h⟩|⟨a,b,ne,h⟩
  · have hh := Data.tied_height X ne h 0 1 (by rw [eq]; exact grid_cap hg)
    rwa [eq,B] at hh
  · have H := Data.tied_height (Data.flip X) ne h 1 0 (grid_cap hg)
    change (X.root 0 1)^6 ≤ 3*(total (Data.flip X).r)^9 at H
    rwa [Data.split_total,eq,B] at H

theorem grid_separate_height {g : Grid ℤ} (hg : g∈candidates) :
    (g 2 2)^3≤9*(budget g:ℤ)^9 := by
  let X := gridData hg
  have eq : X.root 0 1=g 2 2 := rfl
  have B : total X.r=(budget g:ℤ) := by simp only [total,budget,Nat.cast_prod,X,gridData]
  have H := Data.height_separate_scales X 0 1 (by rw [eq]; exact grid_cap hg)
  rwa [eq,B] at H

private theorem budget_cutoff {Z B C A : ℤ} {d m n : ℕ}
    (zp : 0<Z) (h : Z^d≤A*B^9) (margin : 9*m≤d*n)
    (bound : B^n≤C*Z^m) (ha : 0≤A) (hb : 0≤B) :
    Z^(d*n-9*m)≤A^n*C^9 := by
  have split : (d*n-9*m)+9*m=d*n := Nat.sub_add_cancel margin
  apply le_of_mul_le_mul_right _ (pow_pos zp (9*m))
  calc
    Z^(d*n-9*m)*Z^(9*m) = (Z^d)^n := by rw [←pow_add,split,pow_mul]
    _ ≤ (A*B^9)^n := pow_le_pow_left₀ (pow_nonneg zp.le d) h n
    _ = A^n*(B^n)^9 := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm 9 n]
    _ ≤ A^n*(C*Z^m)^9 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hb n) bound 9)
        (pow_nonneg ha n)
    _ = (A^n*C^9)*Z^(9*m) := by rw [mul_pow,←pow_mul,mul_comm 9 m,mul_assoc]

/-- Every residual growth exponent below two thirds gives an absolute
height bound on the tied layer. -/
theorem tied_power_cutoff {g : Grid ℤ} (hg : g∈candidates)
    (tie : (∃ a b : I,a≠b ∧ line (cross g) a=line (cross g) b) ∨
      (∃ a b : I,a≠b ∧ column (cross g) a=column (cross g) b))
    {C : ℤ} {m n : ℕ} (margin : 9*m≤6*n)
    (bound : (budget g:ℤ)^n≤C*g 2 2^m) :
    (g 2 2)^(6*n-9*m)≤3^n*C^9 :=
  budget_cutoff (hg.1.2.1 2 2) (grid_tied_height hg tie) margin bound (by decide)
    (by positivity)

/-- The same argument applies uniformly to every grid below exponent
one third. -/
theorem separate_power_cutoff {g : Grid ℤ} (hg : g∈candidates)
    {C : ℤ} {m n : ℕ} (margin : 9*m≤3*n)
    (bound : (budget g:ℤ)^n≤C*g 2 2^m) :
    (g 2 2)^(3*n-9*m)≤9^n*C^9 :=
  budget_cutoff (hg.1.2.1 2 2) (grid_separate_height hg) margin bound (by decide)
    (by positivity)

section Profiles

variable {F : Type} [Field F]

/-- The signed leading determinant in transversal coordinates. -/
theorem endpoint_determinant (s h H k K : F) :
    let a : Grid F := fun i j => s + (![0,h,H] : I→F) i + (![0,k,K] : I→F) j
    (Matrix.of (cross a)).det = (3*s+h+H+k+K)*
      ((h^2-h*H+H^2)-(k^2-k*K+K^2)) := by
  dsimp only
  simp [Matrix.det_fin_three,cross,WholeSquareTwistMenuDescent.commonRow,
    WholeSquareTwistMenuDescent.commonCol]
  ring

/-- After taking out the common score scale, the two even middle cubed
scores differ by the oriented slope difference and the two odd exterior
cubed scores differ by the slope product. -/
theorem aligned_score_differences (T U L : F) :
    (1-U*L)-(1-T*L)=(T-U)*L ∧
    (1-T*U*L)-(1-L)=(1-T*U)*L := by
  constructor <;> ring

/-- The three factors of the surviving parity twist, after clearing
the score radical. -/
theorem tied_parity_radical {T L R f : F} (hR : R=1-T*L) (hr : R≠0)
    (h : f*((T-1)/R-1)=T+(T-1)/R) :
    4*f*(f-1)*(T-2+T*L)^3 =
      4*(T+1)*(2*T-1-T^2*L)*(T-2+T*L)*R := by
  have e : f*(T-2+T*L)=2*T-1-T^2*L := by
    field_simp [hr] at h
    linear_combination h+(f+T)*hR
  have v : (f-1)*(T-2+T*L)=(T+1)*R := by
    linear_combination e-(T+1)*hR
  calc
    _ = 4*(f*(T-2+T*L))*((f-1)*(T-2+T*L))*(T-2+T*L) := by ring
    _ = _ := by rw [e,v]; ring

theorem parity_factor_balance (T L : F) :
    (2*T-1-T^2*L)+T*(T-2+T*L)=(T-1)*(T+1) := by ring

/-- The contact of the third parity factor leaves all three interior
radicands nonzero whenever the axial parameter avoids zero and one. -/
theorem parity_contact_values {T L : F} (h : T-2+T*L=0) (hn : T≠0) :
    1-L=2*(T-1)/T ∧ 1-T*L=T-1 ∧ 1-T^2*L=(T-1)^2 ∧
      2*T-1-T^2*L=(T-1)*(T+1) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply (eq_div_iff hn).2
    linear_combination -h
  · linear_combination -h
  · linear_combination -T*h
  · linear_combination -T*h

/-- At the same contact the two axis radicands in the second direction
vanish only on the indicated linear conditions. -/
theorem parity_contact_axis {T L X : F} (h : T-2+T*L=0)
    (hx : X≠0) :
    (1-L/X)*(T*X)=T*(X+1)-2 ∧ (1-T*(L/X))*X=X+T-2 := by
  have e : (L/X)*X=L := div_mul_cancel₀ _ hx
  constructor <;> linear_combination -h-T*e

theorem endpoint_profile_control :
    ((3+(-2:ℚ)+(-2)/3+(-3)/2+(-3)/4)*
      (((-2:ℚ)^2-(-2)*((-2)/3)+((-2)/3)^2)-
      (((-3:ℚ)/2)^2-((-3)/2)*((-3)/4)+((-3)/4)^2))) = (-4715:ℚ)/1728 := by
  norm_num

theorem residual_profile_control :
    ((3+(-3:ℚ)/2+(-6)/5+1/2+2)*
      ((((-3:ℚ)/2)^2-((-3)/2)*((-6)/5)+((-6)/5)^2)-
      ((1/2:ℚ)^2-(1/2)*2+2^2))) = (-476:ℚ)/125 := by
  norm_num

end Profiles

#print axioms Data.left_coprime
#print axioms Data.col_product_cube_dvd
#print axioms Data.row_score_factor
#print axioms Data.paired_tie_dvd
#print axioms Data.tied_scale_cube_dvd_budget
#print axioms Data.crossed_det_factor
#print axioms Data.tied_height
#print axioms Data.height_separate_scales
#print axioms grid_tied_height
#print axioms grid_separate_height
#print axioms tied_power_cutoff
#print axioms separate_power_cutoff
#print axioms endpoint_determinant
#print axioms aligned_score_differences
#print axioms tied_parity_radical
#print axioms parity_factor_balance
#print axioms parity_contact_values
#print axioms parity_contact_axis
#print axioms endpoint_profile_control
#print axioms residual_profile_control

end OMA.SemiMagicCubes.WholeSquareTieResidualBudget
