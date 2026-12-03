import WholeSquareIntegralTwistContent
import Mathlib.NumberTheory.Niven

/-! Controlled high-ratio families with positive algebraic roots. The exact
least integral-coordinate denominators grow although the six cores are fixed. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialDenominatorControl

open ResearchClaims (Grid SortedRootGrid)
open WholeSquareBiaxialDescent (Axis onStrip inPair)
open ThreeRationalTranslates (CubeFree)
open scoped BigOperators

def row (i : Fin 3) : ℤ := if i = 0 then 0 else if i = 1 then 42 else 102
def col (i : Fin 3) : ℤ := if i = 0 then 0 else if i = 1 then 70 else 196

@[local simp] private theorem two_ne_zero : (2:Fin 3) ≠ 0 := by decide
@[local simp] private theorem two_ne_one : (2:Fin 3) ≠ 1 := by decide

def value (u v : ℕ) (i j : Fin 3) : ℤ := 1 + row i*(u:ℤ)^3 + col j*(v:ℤ)^3

def core : Axis → ℕ := Sum.elim ![42,102,60] ![70,196,126]
def scale (u v : ℕ) : Axis → ℕ := Sum.elim (fun _ => u) (fun _ => v)

theorem core_cube_free (s : Axis) : 2 < core s ∧ CubeFree (core s) := by
  have table : ∀ s : Axis, 2 < core s ∧ ∀ p : Fin 7, 1 < p.val → ¬ p.val^3 ∣ core s := by
    decide +kernel
  refine ⟨(table s).1,?_⟩
  intro p hp dv
  have bound : core s ≤ 196 := by cases s with
    | inl i => fin_cases i <;> decide
    | inr i => fin_cases i <;> decide
  have le := (Nat.le_of_dvd ((by decide : 0 < 2).trans (table s).1) dv).trans bound
  have p7 : p < 7 := by
    by_contra! p7
    have := Nat.pow_le_pow_left p7 3
    omega
  exact (table s).2 ⟨p,p7⟩ hp dv

theorem exact_gaps (u v : ℕ) (s : Axis) :
    WholeSquareIntegralTwistContent.signed (value u v) s = (core s:ℤ)*(scale u v s:ℤ)^3 := by
  cases s with
  | inl i => fin_cases i <;> norm_num [WholeSquareIntegralTwistContent.signed,value,row,col,core,scale,indexPair] <;> ring
  | inr i => fin_cases i <;> norm_num [WholeSquareIntegralTwistContent.signed,value,row,col,core,scale,indexPair] <;> ring

private theorem row_ends (i : Fin 3) : 0 ≤ row i ∧ row i ≤ 102 := by fin_cases i <;> decide
private theorem col_ends (i : Fin 3) : 0 ≤ col i ∧ col i ≤ 196 := by fin_cases i <;> decide
private theorem rows_ordered : StrictMono row := by decide
private theorem cols_ordered : StrictMono col := by decide

private theorem value_pos (u v : ℕ) (i j : Fin 3) : 0 < value u v i j :=
  add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (by decide) (mul_nonneg (row_ends i).1 (by positivity)))
    (mul_nonneg (col_ends j).1 (by positivity))

private theorem values_rect (u v : ℕ) (i j : Fin 3) :
    value u v i j + value u v 0 0 = value u v i 0 + value u v 0 j := by unfold value; ring

private theorem separated : ∀ (i j k l : Fin 3), (i,j) ≠ (k,l) →
    row i + col j + 10 ≤ row k + col l ∨ row k + col l + 10 ≤ row i + col j := by decide +kernel

private theorem values_injective {u v : ℕ} (up : 0 < u) (uv : u ≤ v) (near : 100*v ≤ 101*u) :
    (value u v).Injective2 := by
  have U : (0:ℤ) < u := by exact_mod_cast up
  have uv' : (u:ℤ) ≤ v := by exact_mod_cast uv
  have close : (100:ℤ)*v ≤ 101*u := by exact_mod_cast near
  have w := pow_le_pow_left₀ (by positivity : 0 ≤ (100:ℤ)*v) close 3
  have dz : 0 ≤ (v:ℤ)^3-(u:ℤ)^3 := sub_nonneg.mpr (pow_le_pow_left₀ U.le uv' 3)
  have cap : 30*((v:ℤ)^3-(u:ℤ)^3) ≤ (u:ℤ)^3 := by
    nlinarith only [w,pow_nonneg U.le 3]
  have sep {i j k l : Fin 3} (s : row i+col j+10 ≤ row k+col l) :
      value u v i j < value u v k l := by
    have one := mul_nonneg (col_ends l).1 dz
    have two := mul_le_mul_of_nonneg_right (col_ends j).2 dz
    have three := mul_le_mul_of_nonneg_right s (pow_nonneg U.le 3)
    unfold value
    nlinarith only [one,two,three,cap,pow_pos U 3]
  intro i k j l e
  by_contra! neq
  have diff : (i,j) ≠ (k,l) := fun h => neq ((Prod.mk.inj h).1) ((Prod.mk.inj h).2)
  rcases separated i j k l diff with h|h
  · exact (sep h).ne e
  · exact (sep h).ne e.symm

noncomputable def root (u v : ℕ) (i j : Fin 3) : ℝ := ((value u v i j:ℤ):ℝ)^(1/3:ℝ)

theorem root_cube (u v : ℕ) (i j : Fin 3) : root u v i j ^ 3 = value u v i j := by
  have hp : (0:ℝ) ≤ (value u v i j:ℤ) := by exact_mod_cast (value_pos u v i j).le
  rw [root, ←Real.rpow_mul_natCast hp]
  norm_num

theorem control_grid {u v : ℕ} (up : 0 < u) (uv : u ≤ v) (near : 100*v ≤ 101*u) :
    SortedRootGrid (root u v) ∧ root u v 0 0 = 1 := by
  have cube := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3))
  have U : (0:ℤ) < u := by exact_mod_cast up
  have V : (0:ℤ) < v := by exact_mod_cast up.trans_le uv
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro i j k l e
    have eq := congrArg (fun x : ℝ => x^3) e
    simp only [root_cube] at eq
    exact values_injective up uv near (by exact_mod_cast eq)
  · intro i j
    exact cube.lt_iff_lt.mp (by rw [root_cube]; norm_num; exact_mod_cast value_pos u v i j)
  · intro i j k h
    apply cube.lt_iff_lt.mp
    rw [root_cube,root_cube]
    have w := mul_lt_mul_of_pos_right (cols_ordered h) (pow_pos V (3:ℕ))
    exact_mod_cast (show value u v i j < value u v i k by unfold value; linarith only [w])
  · intro j i k h
    apply cube.lt_iff_lt.mp
    rw [root_cube,root_cube]
    have w := mul_lt_mul_of_pos_right (rows_ordered h) (pow_pos U (3:ℕ))
    exact_mod_cast (show value u v i j < value u v k j by unfold value; linarith only [w])
  · intro i j
    simp only [root_cube]
    exact_mod_cast values_rect u v i j
  · apply cube.injective
    change (root u v 0 0)^3 = (1:ℝ)^3
    rw [root_cube]
    norm_num [value,row,col]

/-- Criterion for a positive integer to clear a scaled algebraic cube root. -/
theorem integral_scaled_iff {a : ℤ} {x : ℝ} {m t : ℕ} (mp : 0 < m) (cub : x^3=a) :
    IsIntegral ℤ ((t:ℝ)*x/m) ↔ (m:ℤ)^3 ∣ (t:ℤ)^3*a := by
  have mq : (m:ℚ) ≠ 0 := by positivity
  have eq : ((t:ℝ)*x/m)^3 = ((t:ℚ)^3*a/(m:ℚ)^3:ℚ) := by
    rw [div_pow,mul_pow,cub]
    push_cast
    rfl
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (IsIntegral.exists_int_iff_exists_rat (h.pow 3)).mp ⟨_,eq⟩
    have hq : (t:ℚ)^3*a/(m:ℚ)^3 = z := by exact_mod_cast eq.symm.trans hz
    have w := (div_eq_iff (pow_ne_zero _ mq)).mp hq
    exact ⟨z,by exact_mod_cast w.trans (mul_comm _ _)⟩
  · rintro ⟨z,hz⟩
    apply IsIntegral.of_pow (n:=3) (by decide)
    rw [eq,show (t:ℚ)^3*a/(m:ℚ)^3=z by
      apply (div_eq_iff (pow_ne_zero _ mq)).mpr
      exact_mod_cast hz.trans (mul_comm _ _)]
    simpa only [Rat.cast_intCast] using (isIntegral_intCast (R:=ℤ) (B:=ℝ) z)

/-- The measured strip denominator is the least positive rational integer
clearing the six algebraic coordinates. The anchor at the perpendicular
index zero realizes the full integer denominator. -/
theorem exact_clearing {u v : ℕ} (up : 0 < u) (vp : 0 < v) (s : Axis) (t : ℕ) :
    (∀ i j, onStrip s i j → IsIntegral ℤ ((t:ℝ)*root u v i j/scale u v s)) ↔ scale u v s ∣ t := by
  let m := scale u v s
  have mp : 0 < m := by cases s <;> assumption
  constructor
  · intro input
    have pull {c : ℤ} (h : (m:ℤ)^3 ∣ (t:ℤ)^3*(1+c*(m:ℤ)^3)) : m ∣ t := by
      have dc : (m:ℤ)^3 ∣ (t:ℤ)^3*(c*(m:ℤ)^3) := by
        rw [←mul_assoc]; exact dvd_mul_left _ _
      have D := dvd_sub h dc
      rw [show (t:ℤ)^3*(1+c*(m:ℤ)^3)-(t:ℤ)^3*(c*(m:ℤ)^3)=(t:ℤ)^3 by ring] at D
      exact_mod_cast (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n:=3) (by decide)).mp D
    cases s with
    | inl r =>
      have h := (integral_scaled_iff up (root_cube u v (indexPair r).1 0)).mp
        (input (indexPair r).1 0 (.inl rfl))
      apply pull (c:=row (indexPair r).1)
      simpa [m,scale,value,col] using h
    | inr r =>
      have h := (integral_scaled_iff vp (root_cube u v 0 (indexPair r).1)).mp
        (input 0 (indexPair r).1 (.inl rfl))
      apply pull (c:=col (indexPair r).1)
      simpa [m,scale,value,row] using h
  · intro mt i j _
    apply (integral_scaled_iff mp (root_cube u v i j)).mpr
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by exact_mod_cast mt) 3) _

def Q (u v : ℕ) : ℕ := ∏ s : Axis, scale u v s

theorem Q_eq (u v : ℕ) : Q u v=u^3*v^3 := by
  rw [Q,Fintype.prod_sum_type]
  simp [scale]

/-- Exact separating inequality for the six measured denominators in the
control. It rules out any sub-sixth-power upper cap for either family. -/
theorem separating_inequality {u v : ℕ} (up : 0 < u) (uv : u ≤ v) (near : 100*v ≤ 101*u) :
    root u v 2 2 ^ 6 < (8:ℝ)^6 * Q u v := by
  have U : (0:ℝ) < u := by exact_mod_cast up
  have W : (1:ℝ) ≤ u := by exact_mod_cast up
  have uv' : (u:ℝ) ≤ v := by exact_mod_cast uv
  have power := pow_le_pow_left₀ (show (0:ℝ) ≤ 100*v by positivity)
    (show (100:ℝ)*v ≤ 101*u by exact_mod_cast near) 3
  have u3 := pow_le_pow_left₀ (zero_le_one : (0:ℝ) ≤ 1) W 3
  have h : root u v 2 2 ^ 3 < (8*(u:ℝ))^3 := by
    rw [root_cube]
    norm_num [value,row,col]
    nlinarith only [power,u3]
  have zp : 0 < root u v 2 2 := (control_grid up uv near).1.2.1 2 2
  have hh := pow_lt_pow_left₀ h (pow_nonneg zp.le 3) (by decide : (2:ℕ) ≠ 0)
  rw [Q_eq]
  push_cast
  have lev := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ U.le uv' 3) (pow_nonneg U.le 3)
  calc
    root u v 2 2 ^ 6 = (root u v 2 2 ^ 3)^2 := by ring
    _ < ((8*(u:ℝ))^3)^2 := hh
    _ = (8:ℝ)^6*((u:ℝ)^3*(u:ℝ)^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lev (by positivity)

/-- The eight marked primes have depth one in their own value at (1,1)
and are absent from every other value and all six gap cores. -/
def privatePrime : Grid ℕ := ![![1,71,197],![43,113,239],![103,173,13]]
def period : ℕ := (71*197*43*113*239*103*173*13)^2

theorem private_data : ∀ i j : Fin 3, (i,j) ≠ (0,0) →
    (privatePrime i j).Prime ∧ 3 < privatePrime i j ∧ (privatePrime i j)^2 ∣ period ∧
      (privatePrime i j:ℤ) ∣ value 1 1 i j ∧ ¬ (privatePrime i j:ℤ)^2 ∣ value 1 1 i j ∧
      (∀ k l, (k,l) ≠ (i,j) → ¬ (privatePrime i j:ℤ) ∣ value 1 1 k l) ∧
      (∀ s : Axis, ¬ privatePrime i j ∣ core s) := by decide +kernel

/-- The same eight private valuations hold at all points of the two families. -/
theorem value_residue {u v : ℕ} (hu : (u:ℤ) ≡ 1 [ZMOD period])
    (hv : (v:ℤ) ≡ 1 [ZMOD period]) (i j : Fin 3) :
    value u v i j ≡ value 1 1 i j [ZMOD period] := by
  unfold value
  push_cast
  exact ((hu.pow 3).mul_left (row i) |>.add_left 1).add ((hv.pow 3).mul_left (col j))


/-- The private primes certify independence of the eight cell radicals over
any fixed field unramified at these primes. -/
theorem private_depths {u v : ℕ} (hu : (u:ℤ) ≡ 1 [ZMOD period])
    (hv : (v:ℤ) ≡ 1 [ZMOD period]) {i j : Fin 3} (nz : (i,j) ≠ (0,0)) :
    (privatePrime i j:ℤ) ∣ value u v i j ∧ ¬ (privatePrime i j:ℤ)^2 ∣ value u v i j ∧
      ∀ k l, (k,l) ≠ (i,j) → ¬ (privatePrime i j:ℤ) ∣ value u v k l := by
  obtain ⟨_,_,pL,hp,hn,rest,_⟩ := private_data i j nz
  let p := (privatePrime i j:ℤ)
  have t : p^2 ∣ (period:ℤ) := by
    dsimp [p]
    exact_mod_cast pL
  have t₁ := (dvd_pow_self p (by decide : 2 ≠ 0)).trans t
  have one (k l : Fin 3) := (value_residue hu hv k l).of_dvd t₁
  have two := (value_residue hu hv i j).of_dvd t
  exact ⟨(one i j).dvd_iff.mpr hp,fun h => hn (two.dvd_iff.mp h),
    fun k l ne h => rest k l ne ((one k l).dvd_iff.mp h)⟩

private def active (e : Axis × Fin 3) (ij : Fin 3 × Fin 3) : Prop :=
  ij ≠ (0,0) ∧ e.1.elim (fun s => inPair s ij.1 ∧ ij.2=e.2)
    (fun s => ij.1=e.2 ∧ inPair s ij.2)

private instance (e : Axis × Fin 3) (ij : Fin 3 × Fin 3) : Decidable (active e ij) := by
  rcases e with ⟨s,j⟩
  cases s with
  | inl r => exact inferInstanceAs (Decidable (ij ≠ (0,0) ∧ inPair r ij.1 ∧ ij.2=j))
  | inr r => exact inferInstanceAs (Decidable (ij ≠ (0,0) ∧ ij.1=j ∧ inPair r ij.2))

/-- Even after dropping the rational anchor, the eighteen sets of active
cell coordinates are nonempty and pairwise distinct. -/
theorem distinct_characters :
    (∀ e : Axis × Fin 3, ∃ ij : Fin 3 × Fin 3, active e ij) ∧
    ∀ e f : Axis × Fin 3, e ≠ f → ∃ ij : Fin 3 × Fin 3,
      (active e ij ∧ ¬ active f ij) ∨ (active f ij ∧ ¬ active e ij) := by decide +kernel

theorem rational_cube_missing {u v : ℕ} (hu : (u:ℤ) ≡ 1 [ZMOD period])
    (hv : (v:ℤ) ≡ 1 [ZMOD period]) : ¬ ∃ x : ℚ, x^3=value u v 1 0 := by
  obtain ⟨p,_,pp,div₀,non₀,_,_⟩ := private_data 1 0 (by decide)
  change Nat.Prime 43 at p
  change (43:ℕ)^2 ∣ period at pp
  change (43:ℤ) ∣ value 1 1 1 0 at div₀
  change ¬ (43:ℤ)^2 ∣ value 1 1 1 0 at non₀
  have at₂ := (value_residue hu hv 1 0).of_dvd (show (43:ℤ)^2 ∣ period by exact_mod_cast pp)
  have at₁ := at₂.of_dvd (dvd_pow_self _ (by decide : 2≠0))
  intro h
  obtain ⟨x,xe⟩ := h
  have xd := congrArg Rat.den xe
  have den : x.den = 1 := by simpa [Rat.den_pow] using xd
  have r := Rat.coe_int_num_of_den_eq_one den
  have e : x.num^3 = value u v 1 0 := by
    exact_mod_cast (show ((x.num:ℤ):ℚ)^3 = value u v 1 0 by rw [r,xe])
  have div : (43:ℤ) ∣ x.num^3 := e ▸ at₁.dvd_iff.mpr div₀
  have h43 := (Nat.prime_iff_prime_int.mp p).dvd_of_dvd_pow div
  have pow := (pow_dvd_pow _ (by decide : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd h43 3)
  exact non₀ (at₂.dvd_iff.mp (e ▸ pow))

def firstScale (n : ℕ) : ℕ := 1+period*(100+n)
def secondScale (spread : Bool) (n : ℕ) : ℕ := if spread then firstScale n + period else firstScale n

theorem family_parameters (spread : Bool) (n : ℕ) :
    0 < firstScale n ∧ firstScale n ≤ secondScale spread n ∧
    100 * secondScale spread n ≤ 101 * firstScale n ∧
    ((firstScale n:ℕ):ℤ) ≡ 1 [ZMOD period] ∧
    ((secondScale spread n:ℕ):ℤ) ≡ 1 [ZMOD period] := by
  have h : 100*period ≤ firstScale n := by unfold firstScale; nlinarith only [Nat.zero_le (period*n)]
  have m : ((firstScale n:ℕ):ℤ) ≡ 1 [ZMOD period] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(100+n:ℤ),?_⟩
    unfold firstScale
    push_cast
    ring
  cases spread <;> simp only [secondScale,Bool.false_eq_true,if_false,if_true]
  · exact ⟨by unfold firstScale; omega,le_rfl,by omega,m,m⟩
  · refine ⟨by unfold firstScale; omega,by omega,by omega,m,?_⟩
    exact (m.add_right (period:ℤ)).trans (Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩)

theorem spread_coprime (n : ℕ) : (firstScale n).Coprime (secondScale true n) := by
  change (firstScale n).Coprime (firstScale n + period)
  rw [add_comm _ period, Nat.coprime_add_self_right]
  exact (Nat.coprime_add_mul_left_left 1 period (100+n)).mpr (Nat.coprime_one_left _)

#print axioms core_cube_free
#print axioms exact_gaps
#print axioms root_cube
#print axioms control_grid
#print axioms integral_scaled_iff
#print axioms exact_clearing
#print axioms Q_eq
#print axioms separating_inequality
#print axioms private_data
#print axioms value_residue
#print axioms private_depths
#print axioms distinct_characters
#print axioms rational_cube_missing
#print axioms family_parameters
#print axioms spread_coprime

end OMA.SemiMagicCubes.WholeSquareAxialDenominatorControl
