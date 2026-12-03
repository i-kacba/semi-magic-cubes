import SixGapProduct
import RootDeterminantPositive
import AxialGapSearch

/-! A scale-homogeneous determinant inequality using all six axial gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareUniformGap

open ResearchClaims
open scoped Matrix

private theorem diff_cube {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    (b-a)^3 < b^3-a^3 := by
  nlinarith only [mul_pos (mul_pos ha (lt_trans ha hab)) (sub_pos.mpr hab)]

/-- A root minor has strict sign, and its cube is bounded by the product of
the corresponding two cube gaps. -/
theorem minor {a b c d : ℤ} (ha : 0 < a) (hd : 0 < d) (ab : a < b) (ac : a < c)
    (rect : a^3+d^3=b^3+c^3) :
    0 < b*c-a*d ∧ (b*c-a*d)^3 < (b^3-a^3)*(c^3-a^3) := by
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have id : (b*c)^3-(a*d)^3=(b^3-a^3)*(c^3-a^3) := by
    linear_combination -a^3*rect
  have order : a*d < b*c := mono.lt_iff_lt.mp (sub_pos.mp (id ▸
    mul_pos (sub_pos.mpr (mono ab)) (sub_pos.mpr (mono ac))))
  exact ⟨sub_pos.mpr order,(diff_cube (mul_pos ha hd) order).trans_eq id⟩

/-- Subtract the middle row from the last. Only the middle cofactor contributes
positively. Its two gaps come from the first two rows and the outside columns. -/
theorem one_axis {g : Grid ℤ} (hg : SortedRootGrid g) :
    (Matrix.of g).det ^ 3 <
      SixGaps.gap g 0 * SixGaps.gap g 2 * SixGaps.gap (SixGaps.transpose g) 1 := by
  let m (j l : Fin 3) := g 0 l * g 1 j - g 0 j * g 1 l
  let t (j : Fin 3) := g 2 j-g 1 j
  have pos := hg.2.1
  have row := hg.2.2.1
  have col := hg.2.2.2.1
  have tp (j : Fin 3) : 0 < t j := sub_pos.mpr (col j (by decide : (1:Fin 3)<2))
  have mm {j l : Fin 3} (jl : j < l) : 0 < m j l ∧
      (m j l)^3 < ((g 0 l)^3-(g 0 j)^3)*((g 1 j)^3-(g 0 j)^3) := by
    exact minor (pos _ _) (pos _ _) (row _ jl) (col _ (by decide : (0:Fin 3)<1))
      (by linarith only [AxialSearch.rectangle hg 0 1 j l])
  have expansion : (Matrix.of g).det =
      t 1*m 0 2 - t 0*m 1 2 - t 2*m 0 1 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply,t,m]; ring
  have detlt : (Matrix.of g).det < t 1 * m 0 2 := by
    rw [expansion]
    linarith only [mul_pos (tp 0) (mm (by decide : (1:Fin 3)<2)).1,
      mul_pos (tp 2) (mm (by decide : (0:Fin 3)<1)).1]
  have td : (t 1)^3 < SixGaps.gap g 2 := by
    change (g 2 1 - g 1 1)^3 < g 2 0 ^ 3 - g 1 0 ^ 3
    linarith only [diff_cube (pos 1 1) (col 1 (by decide : (1:Fin 3)<2)),
      AxialSearch.rectangle hg 1 2 0 1]
  have md := (mm (by decide : (0:Fin 3)<2)).2
  have cmp := mul_lt_mul_of_pos_right td (pow_pos (mm (by decide : (0:Fin 3)<2)).1 3)
  have gapPos : 0 < SixGaps.gap g 2 := (pow_pos (tp 1) 3).trans td
  have cmp' := mul_lt_mul_of_pos_left md gapPos
  calc (Matrix.of g).det ^ 3 < (t 1 * m 0 2)^3 :=
         (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) detlt
       _ = (t 1)^3*(m 0 2)^3 := mul_pow _ _ _
       _ < _ := cmp
       _ < _ := cmp'
       _ = _ := by change _ = (g 1 0 ^ 3 - g 0 0 ^ 3) * _ * (g 0 2 ^ 3 - g 0 0 ^ 3); ring

theorem det_sixth_lt_product {g : Grid ℤ} (hg : SortedRootGrid g) :
    (Matrix.of g).det^6 < SixGaps.gapProduct g := by
  have v := one_axis hg
  have h := one_axis (AxialSearch.transpose_grid hg)
  change ((Matrix.of g)ᵀ).det^3 <
    SixGaps.gap (SixGaps.transpose g) 0 * SixGaps.gap (SixGaps.transpose g) 2 *
      SixGaps.gap g 1 at h
  rw [Matrix.det_transpose] at h
  have dp := pow_pos (RootDeterminant.det_pos_int hg) 3
  have bound := (mul_lt_mul_of_pos_right v dp).trans
    (mul_lt_mul_of_pos_left h (dp.trans v))
  calc (Matrix.of g).det ^ 6 = (Matrix.of g).det ^ 3 * (Matrix.of g).det ^ 3 := by ring
       _ < _ := bound
       _ = SixGaps.gapProduct g := by
         rw [SixGaps.gapProduct,Fin.prod_univ_three,Fin.prod_univ_three]
         ring

/-- For *any* positive divisor of the determinant which also divides the gap
product with quotient R, the entire residual must exceed the fifth root-power
threshold. This includes the prime-power credit product. -/
theorem residual_sixth {g : Grid ℤ} (hg : SortedRootGrid g) {m R : ℤ}
    (mp : 0 < m) (divisor : m ∣ (Matrix.of g).det) (factor : SixGaps.gapProduct g=m*R) :
    SixGaps.gapProduct g ^ 5 < R^6 := by
  have le := Int.le_of_dvd (RootDeterminant.det_pos_int hg) divisor
  have p := (pow_le_pow_left₀ mp.le le 6).trans_lt (det_sixth_lt_product hg)
  rw [factor] at p ⊢
  have fifth : m^5 < R := (mul_lt_mul_iff_right₀ mp).mp (by
    calc m*m^5 = m^6 := by ring
         _ < m*R := p)
  have rp := (pow_pos mp 5).trans fifth
  calc (m*R)^5 = m^5*R^5 := mul_pow _ _ _
       _ < R*R^5 := mul_lt_mul_of_pos_right fifth (pow_pos rp 5)
       _ = R^6 := by ring

/-- Any common lower bound H for the four adjacent gaps is a lower bound for
the six-gap minimum. The outside gaps on each axis are at least 2H. -/
theorem product_floor {g : Grid ℤ} {H : ℤ} (hp : 0 < H)
    (adj : ∀ s : Fin 3, s≠1 → H≤SixGaps.gap g s ∧ H≤SixGaps.gap (SixGaps.transpose g) s) :
    4*H^6 ≤ SixGaps.gapProduct g := by
  have axis (f : Grid ℤ) (lo : H≤SixGaps.gap f 0) (hi : H≤SixGaps.gap f 2) :
      2*H^3 ≤ ∏ s, SixGaps.gap f s := by
    have add : SixGaps.gap f 0 + SixGaps.gap f 2 = SixGaps.gap f 1 := by
      change (f 1 0^3-f 0 0^3)+(f 2 0^3-f 1 0^3)=f 2 0^3-f 0 0^3
      ring
    have span : 2*H≤SixGaps.gap f 1 := by linarith
    have p0 := hp.le.trans lo
    have p1 := (mul_pos (by decide : (0:ℤ)<2) hp).le.trans span
    rw [Fin.prod_univ_three]
    have b := mul_le_mul (mul_le_mul lo span (by positivity) p0) hi hp.le (mul_nonneg p0 p1)
    linarith only [b]
  have a := axis g (adj 0 (by decide)).1 (adj 2 (by decide)).1
  have b := axis _ (adj 0 (by decide)).2 (adj 2 (by decide)).2
  calc 4*H^6 = (2*H^3)*(2*H^3) := by ring
       _ ≤ _ := mul_le_mul a b (by positivity) (le_trans (by positivity) a)

theorem minimum_residual {g : Grid ℤ} (hg : SortedRootGrid g) {m R H : ℤ}
    (mp : 0 < m) (divisor : m ∣ (Matrix.of g).det) (factor : SixGaps.gapProduct g=m*R)
    (hp : 0 < H)
    (adj : ∀ s : Fin 3, s≠1 → H≤SixGaps.gap g s ∧ H≤SixGaps.gap (SixGaps.transpose g) s) :
    4^5*H^30 < R^6 := by
  have bound := pow_le_pow_left₀ (by positivity : 0≤4*H^6) (product_floor hp adj) 5
  calc 4^5*H^30 = (4*H^6)^5 := by ring
       _ ≤ _ := bound
       _ < _ := residual_sixth hg mp divisor factor

/-- An explicit example of the arithmetic input that would produce a numerical
upper bound: a fourth-power upper estimate with an absolute constant C. -/
theorem fourth_power_cap {g : Grid ℤ} (hg : SortedRootGrid g) {m R H C : ℤ}
    (mp : 0 < m) (divisor : m ∣ (Matrix.of g).det) (factor : SixGaps.gapProduct g=m*R)
    (hp : 0 < H)
    (adj : ∀ s : Fin 3, s≠1 → H≤SixGaps.gap g s ∧ H≤SixGaps.gap (SixGaps.transpose g) s)
    (cap : R≤C*H^4) : 3*H < C := by
  have rp : 0 < R := by
    have pos := (pow_pos (RootDeterminant.det_pos_int hg) 6).trans (det_sixth_lt_product hg)
    rw [factor] at pos
    exact pos_of_mul_pos_right pos mp.le
  have low := minimum_residual hg mp divisor factor hp adj
  have strong : 3*H^5 < R := by
    by_contra! h
    have upper := pow_le_pow_left₀ rp.le h 6
    have small : (3*H^5)^6 ≤ 4^5*H^30 := by
      calc (3*H^5)^6 = 729*H^30 := by ring
           _ ≤ 4^5*H^30 := mul_le_mul_of_nonneg_right (by decide) (by positivity)
    exact low.not_ge (upper.trans small)
  apply (mul_lt_mul_iff_left₀ (pow_pos hp 4)).mp
  calc (3*H)*H^4 = 3*H^5 := by ring
       _ < _ := strong.trans_le cap

/-- Numerator of Δ / det(g) in lowest terms. This uses all common prime powers,
including any that the explicit determinant credit may have missed. -/
def reducedNumerator (g : Grid ℤ) : ℤ :=
  SixGaps.gapProduct g / (Int.gcd (Matrix.of g).det (SixGaps.gapProduct g) : ℤ)

theorem reduced_numerator_bound {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ} (hp : 0 < H)
    (adj : ∀ s : Fin 3, s≠1 → H≤SixGaps.gap g s ∧ H≤SixGaps.gap (SixGaps.transpose g) s) :
    4^5*H^30 < (reducedNumerator g)^6 := by
  let m : ℤ := Int.gcd (Matrix.of g).det (SixGaps.gapProduct g)
  have mp : 0 < m := by
    dsimp [m]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left _ (RootDeterminant.det_pos_int hg).ne'
  apply minimum_residual hg mp (Int.gcd_dvd_left _ _) _ hp adj
  exact (mul_comm m (reducedNumerator g) |>.trans
    (Int.ediv_mul_cancel (Int.gcd_dvd_right _ _))).symm

/-- Three distinct positive integers ending at Z already have product of
their three cube gaps strictly larger than Z^6. -/
theorem three_root_product {a b Z : ℤ} (ha : 0 < a) (ab : a < b) (bz : b < Z) :
    Z^6 < (b^3-a^3)*(Z^3-a^3)*(Z^3-b^3) := by
  have bp : 0 < b := ha.trans ab
  have b2 : 2 ≤ b := by omega
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have g : 0 < Z^3-b^3 := sub_pos.mpr (mono bz)
  have a2 := AxialSearch.square_lt_cube_gap ha ab
  have a3 : Z^3-b^3 < Z^3-a^3 := by linarith only [mono ab]
  have bz1 : b+1 ≤ Z := by omega
  have lift := mul_le_mul_of_nonneg_left (mono.monotone bz1) (by omega : 0 ≤ b-1)
  have t : Z^3 < b*(Z^3-b^3) := by
    nlinarith only [lift,mul_nonneg (show 0≤b-2 by omega) (sq_nonneg (b+1)),sq_nonneg b,b2]
  calc Z^6 = (Z^3)^2 := by ring
       _ < (b*(Z^3-b^3))^2 := pow_lt_pow_left₀ t (pow_pos (bp.trans bz) 3).le (by decide)
       _ = b^2*((Z^3-b^3)*(Z^3-b^3)) := by ring
       _ < (b^3-a^3)*((Z^3-b^3)*(Z^3-b^3)) :=
         mul_lt_mul_of_pos_right a2 (mul_pos g g)
       _ < (b^3-a^3)*((Z^3-a^3)*(Z^3-b^3)) :=
         mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right a3 g) (sub_pos.mpr (mono ab))
       _ = _ := by ring

theorem height_twelfth {g : Grid ℤ} (hg : SortedRootGrid g) :
    (g 2 2)^12 < SixGaps.gapProduct g := by
  have axis {f : Grid ℤ} (hf : SortedRootGrid f) : (f 2 2)^6 < ∏ s, SixGaps.gap f s := by
    have eq (i j : Fin 3) : (f j 2)^3-(f i 2)^3 = (f j 0)^3-(f i 0)^3 := by
      linarith only [AxialSearch.rectangle hf i j 0 2]
    rw [Fin.prod_univ_three]
    change (f 2 2)^6 < ((f 1 0)^3-(f 0 0)^3)*((f 2 0)^3-(f 0 0)^3)*((f 2 0)^3-(f 1 0)^3)
    rw [← eq 0 1,← eq 0 2,← eq 1 2]
    exact three_root_product (hf.2.1 0 2) (hf.2.2.2.1 2 (by decide : (0:Fin 3)<1))
      (hf.2.2.2.1 2 (by decide : (1:Fin 3)<2))
  have v := axis hg
  have h := axis (AxialSearch.transpose_grid hg)
  have z := pow_pos (hg.2.1 2 2) 6
  calc (g 2 2)^12 = (g 2 2)^6*(g 2 2)^6 := by ring
       _ < _ := (mul_lt_mul_of_pos_right v z).trans (mul_lt_mul_of_pos_left h (z.trans v))

theorem height_tenth {g : Grid ℤ} (hg : SortedRootGrid g) {m R : ℤ} (mp : 0 < m)
    (divisor : m ∣ (Matrix.of g).det) (factor : SixGaps.gapProduct g=m*R) :
    (g 2 2)^10 < R := by
  have z := hg.2.1 2 2
  have a := pow_lt_pow_left₀ (height_twelfth hg) (pow_pos z 12).le (by decide : 5≠0)
  have b := a.trans (residual_sixth hg mp divisor factor)
  have pos := (pow_pos z 12).trans (height_twelfth hg)
  rw [factor] at pos
  have rp := pos_of_mul_pos_right pos mp.le
  by_contra! h
  have c := pow_le_pow_left₀ rp.le h 6
  exact b.not_ge (by simpa only [← pow_mul] using c)

/-- Fixed exponent and varying bases: coprime bases can share an arbitrarily
prescribed factor in their cubic differences from 1. -/
theorem varying_bases (n : ℕ) :
    Nat.Coprime (n+1) (2*n+1) ∧
      n ∣ (n+1)^3-1 ∧ n ∣ (2*n+1)^3-1 := by
  constructor
  · rw [Nat.coprime_iff_gcd_eq_one]
    have a := Nat.gcd_dvd_left (n+1) (2*n+1)
    have b := Nat.gcd_dvd_right (n+1) (2*n+1)
    have one := Nat.dvd_sub (dvd_mul_of_dvd_right a 2) b
    have eq : 2*(n+1)-(2*n+1)=1 := by omega
    rw [eq] at one
    exact Nat.dvd_one.mp one
  constructor
  · refine ⟨n^2+3*n+3,?_⟩
    apply Nat.sub_eq_of_eq_add
    ring
  · refine ⟨8*n^2+12*n+6,?_⟩
    apply Nat.sub_eq_of_eq_add
    ring

/-- A fixed epsilon=1/4 cannot be used when the S-unit group can change:
the larger cube is strictly below the fourth power of the gcd. -/
theorem moving_support (n : ℕ) (hn : 27 < n) :
    (2*n+1)^3 < (Nat.gcd ((n+1)^3-1) ((2*n+1)^3-1))^4 := by
  have f := varying_bases n
  have pos : 0 < (n+1)^3-1 := by
    have h := Nat.pow_lt_pow_left (by omega : 1 < n+1) (by decide : 3 ≠ 0)
    omega
  have g : n ≤ Nat.gcd ((n+1)^3-1) ((2*n+1)^3-1) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) (Nat.dvd_gcd f.2.1 f.2.2)
  calc (2*n+1)^3 ≤ (3*n)^3 := Nat.pow_le_pow_left (by omega) _
       _ = 27*n^3 := by ring
       _ < n*n^3 := Nat.mul_lt_mul_of_pos_right hn (pow_pos (by omega) 3)
       _ = n^4 := by ring
       _ ≤ _ := Nat.pow_le_pow_left g 4

#print axioms minor
#print axioms one_axis
#print axioms det_sixth_lt_product
#print axioms residual_sixth
#print axioms product_floor
#print axioms minimum_residual
#print axioms fourth_power_cap
#print axioms reduced_numerator_bound
#print axioms three_root_product
#print axioms height_twelfth
#print axioms height_tenth
#print axioms varying_bases
#print axioms moving_support
end OMA.SemiMagicCubes.WholeSquareUniformGap
