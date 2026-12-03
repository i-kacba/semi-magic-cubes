import WholeSquareTwoShiftEffectivity
import ThreeRationalTranslates
import WholeSquareSexticDenominators

/-! Exact relation between a fixed primitive row fibre and the two-shift cutoff. -/
namespace OMA.SemiMagicCubes.WholeSquareFixedRowMordell

open ResearchClaims PrimitiveRoots WholeSquareSingleLineHeight WholeSquareTwoShiftEffectivity
open WholeSquareRunge (I leftCol rightCol)

def Fits (a : I → ℤ) (x : I → ℚ) : Prop :=
  (∀ j, 0 < x j) ∧ ∀ j, (x j)^3-(x 0)^3 = ((a j)^3-(a 0)^3 : ℤ)

def Above (a : I → ℤ) (x : I → ℚ) : Prop := Fits a x ∧ (a 0 : ℚ) < x 0

def TopCutoff (a : I → ℤ) (M : ℤ) : Prop :=
  ∀ (g : Grid ℤ) (L : Line g), SortedRootGrid g → Primitive g →
    L.r = 0 → L.a = a → g 2 2 ≤ M

private def table (a : I → ℤ) (u v : I → ℚ) : Grid ℚ :=
  ![fun j => (a j : ℚ), u, v]

/-- Every pair of distinct translated rows above the marked row gives the
complete rational table. Cross-row distinctness uses cubic progressions. -/
theorem table_sorted {a : I → ℤ} (ap : ∀ j, 0 < a j) (am : StrictMono a)
    {u v : I → ℚ} (hu : Above a u) (hv : Above a v) (uv : u 0 < v 0) :
    SortedRootGrid (table a u v) := by
  let r := table a u v
  let s (i : I) := (r i 0)^3
  let o (j : I) : ℚ := (a j : ℚ)^3-(a 0 : ℚ)^3
  let cube := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  have read (i j : I) : (r i j)^3 = s i + o j := by
    fin_cases i
    · change (a j : ℚ)^3=(a 0 : ℚ)^3+o j
      dsimp [o]; ring
    · have h := hu.1.2 j
      change (u j)^3=(u 0)^3+o j
      push_cast at h
      linear_combination h
    · have h := hv.1.2 j
      change (v j)^3=(v 0)^3+o j
      push_cast at h
      linear_combination h
  have sm : StrictMono s := Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    fin_cases i
    · exact cube hu.2
    · exact cube uv)
  have om : StrictMono o := by
    intro i j ij
    have h : (a i : ℚ)<a j := by exact_mod_cast am ij
    exact sub_lt_sub_right (cube h) _
  have pos (i j : I) : 0 < r i j := by
    fin_cases i
    · change (0 : ℚ) < a j
      exact_mod_cast ap j
    · exact hu.1.1 j
    · exact hv.1.1 j
  have cells := CubeProgressions.translated_cells_injective s o sm.injective om.injective
    (fun i j => ⟨r i j, read i j⟩)
    (fun i j => (read i j ▸ pow_pos (pos i j) 3).ne')
  refine ⟨?_,pos,?_,?_,?_⟩
  · intro i k j l e
    have h : s i+o j=s k+o l := by
      change r i j = r k l at e
      rw [← read i j, ← read k l, e]
    exact Prod.mk_inj.mp (@cells (i,j) (k,l) h)
  · intro i j l e
    exact cube.lt_iff_lt.mp (by rw [read,read]; exact add_lt_add_right (om e) _)
  · intro j i k e
    exact cube.lt_iff_lt.mp (by rw [read,read]; exact add_lt_add_left (sm e) _)
  · intro i j
    change (r i j)^3+(r 0 0)^3=(r i 0)^3+(r 0 j)^3
    simp only [read]
    ring

/-- A supplied cutoff for grids with the fixed top row bounds every third
start once one distinct positive translate above the seed has been supplied. -/
theorem fibre_width_of_grid_cutoff {a : I → ℤ} (ap : ∀ j, 0 < a j) (am : StrictMono a)
    (prim : Int.gcd (a 0) (Int.gcd (a 1) (a 2) : ℤ)=1)
    {M : ℕ} (cap : TopCutoff a M) {u : I → ℚ} (hu : Above a u)
    {v : I → ℚ} (hv : Above a v) : (v 0).den ≤ max (u 0).den M := by
  have pair {x y : I → ℚ} (hx : Above a x) (hy : Above a y) (xy : x 0 < y 0) :
      (x 0).den ≤ M ∧ (y 0).den ≤ M := by
    obtain ⟨g,L,hg,pg,row,aL,hroot⟩ :=
      reconstruct_marked (table_sorted ap am hx hy xy) 0 a (by intro j; rfl) prim
    have h : g 2 2 ≤ M := cap g L hg pg row aL
    have a1 : 1 ≤ L.a 2 := by rw [aL]; have := ap 2; omega
    have d : L.d ≤ M := by
      calc
        L.d = L.d*1 := by ring
        _ ≤ L.d*L.a 2 := mul_le_mul_of_nonneg_left a1 L.pos.le
        _ = g 0 2 := by rw [←L.eq, row]
        _ ≤ g 2 2 := (hg.2.2.2.1 2).monotone (by decide)
        _ ≤ M := h
    have rootBound (i : I) : (root g L.d i 0).den ≤ M := by
      have dv : ((root g L.d i 0).den : ℤ) ∣ L.d := by
        unfold root
        rw [← Rat.divInt_eq_div]
        exact Rat.den_dvd _ _
      exact_mod_cast (Int.le_of_dvd L.pos dv).trans d
    constructor
    · simpa [hroot, table] using rootBound 1
    · simpa [hroot, table] using rootBound 2
  rcases lt_trichotomy (u 0) (v 0) with e | e | e
  · exact (pair hu hv e).2.trans (le_max_right ..)
  · rw [←e]; exact le_max_left ..
  · exact (pair hv hu e).1.trans (le_max_right ..)

/-- An effective width for every point in the fixed fibre gives a bound
for the whole grid, using the least common denominator of both rows. -/
theorem grid_square_of_fibre_width {a : I → ℤ} {B : ℕ}
    (cap : ∀ x : I → ℚ, Above a x → (x 0).den ≤ B)
    {g : Grid ℤ} (L : Line g) (hg : SortedRootGrid g) (pg : Primitive g)
    (row : L.r = 0) (mark : L.a = a) :
    (g 2 2)^2 < (a 2^3-a 0^3)*(B:ℤ)^5 := by
  have dp : (0 : ℚ) < L.d := by exact_mod_cast L.pos
  have above (i : I) (hi : 0 < i) : Above a (root g L.d i) := by
    refine ⟨⟨fun j => div_pos (by exact_mod_cast hg.2.1 i j) dp, ?_⟩, ?_⟩
    · intro j
      rw [←mark]
      exact cubed_gap hg L i j
    · have e := normalized_at L 0
      rw [row,mark] at e
      rw [← e]
      exact div_lt_div_of_pos_right (by exact_mod_cast hg.2.2.2.1 0 hi) dp
  have first := cap _ (above 1 (by decide))
  have last := cap _ (above 2 (by decide))
  have lcm := scale_eq_lcm hg L pg
  rw [row] at lcm
  have dcap : L.d ≤ (B:ℤ)^2 := by
    rw [lcm]
    change ((Nat.lcm (width g L.d 1) (width g L.d 2) : ℕ) : ℤ) ≤ _
    have bound := Nat.le_of_dvd (Nat.mul_pos (root g L.d 1 0).den_pos (root g L.d 2 0).den_pos)
      (Nat.lcm_dvd_mul (width g L.d 1) (width g L.d 2))
    exact_mod_cast bound.trans (by simpa only [pow_two] using Nat.mul_le_mul first last)
  have last' : (width g L.d 2 : ℤ) ≤ B := by exact_mod_cast last
  have non : 0 ≤ a 2^3-a 0^3 := by
    have e := hg.2.2.1 L.r (by decide : (0:I)<2)
    rw [L.eq,L.eq,mark] at e
    have m := (mul_lt_mul_iff_right₀ L.pos).mp e
    exact sub_nonneg.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone m.le)
  have scale := mul_le_mul (pow_le_pow_left₀ L.pos.le dcap 2) last' (by positivity)
    (by positivity : 0 ≤ ((B:ℤ)^2)^2)
  have h := height_from_widths hg L
  rw [mark, mul_assoc] at h
  exact h.trans_le (by
    simpa only [← pow_mul, ← pow_succ] using mul_le_mul_of_nonneg_left scale non)

/-- Effective rational-point input for just one fixed genus-two quotient.
A bound on the abscissa denominator suffices for the whole grid. -/
def SexticWidthCap (a : I → ℤ) (B : ℕ) : Prop :=
  ∀ u v : ℚ, WholeSquareShiftCurve.Sextic
    ((a 1^3-a 0^3 : ℤ) : ℚ) ((a 2^3-a 0^3 : ℤ) : ℚ) u v → u.den ≤ B

theorem grid_square_of_sextic_width {a : I → ℤ} {B : ℕ} (cap : SexticWidthCap a B)
    {g : Grid ℤ} (L : Line g) (hg : SortedRootGrid g) (pg : Primitive g)
    (row : L.r = 0) (mark : L.a = a) :
    (g 2 2)^2 < (a 2^3-a 0^3)*(B:ℤ)^5 := by
  apply grid_square_of_fibre_width _ L hg pg row mark
  intro x hx
  let U := WholeSquareSexticDenominators.abscissa (x 0) (x 1) (x 2)
  have h := WholeSquareSexticDenominators.on_sextic (x 0) (x 1) (x 2) (hx.1.1 2).ne'
  dsimp only at h
  rw [hx.1.2 1, hx.1.2 2] at h
  have gcd := WholeSquareSexticDenominators.pair_gcd (hx.1.1 0).ne' (hx.1.1 1).ne'
    (hx.1.1 2).ne' (OneGapSiegel.common_den (hx.1.2 1)).1.symm
    (OneGapSiegel.common_den (hx.1.2 2)).1.symm
  rw [←gcd]
  exact (Nat.le_of_dvd U.den_pos (Nat.gcd_dvd_left _ _)).trans (cap _ _ h)

/-- The unrestricted denominators on a fixed fibre are its only
unbounded coordinate once one knows an effective denominator cap. -/
theorem last_numerator_bound {a : I → ℤ} {x : I → ℚ} (fit : Fits a x)
    (last : a 0 < a 2) :
    ((x 2).num)^2 < (a 2^3-a 0^3) * ((x 0).den : ℤ)^3 := by
  have h := fit.2 2
  obtain ⟨den, num⟩ := OneGapSiegel.common_den h
  have xlt : x 0 < x 2 := by
    apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).lt_iff_lt.mp
    have k := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) last
    have kz : (0:ℤ)<a 2^3-a 0^3 := sub_pos.mpr k
    have kq : (0:ℚ)<((a 2^3-a 0^3:ℤ):ℚ) := by exact_mod_cast kz
    linarith only [h,kq]
  have lt : (x 0).num < (x 2).num := by
    have e := mul_lt_mul_of_pos_right xlt (show (0:ℚ)<(x 0).den by exact_mod_cast (x 0).den_pos)
    rw [Rat.mul_den_eq_num,←den,Rat.mul_den_eq_num] at e
    exact_mod_cast e
  have pos : 0 < (x 0).num := Rat.num_pos.mpr (fit.1 0)
  have step : 1 ≤ (x 2).num-(x 0).num := by omega
  have q := mul_le_mul_of_nonneg_right step (sq_nonneg (x 2).num)
  have extra := mul_pos (sub_pos.mpr lt) (mul_pos pos (add_pos (pos.trans lt) pos))
  nlinarith only [num,q,extra]

/-- A compatible change of branch coordinates to the harmonic set
{0,1,-1,∞} would impose a forbidden arithmetic progression on the seed. -/
theorem nonharmonic_seed {a : I → ℤ} (ap : ∀ j, 0 < a j) (am : StrictMono a) :
    let H := (a 1 : ℚ)^3-(a 0 : ℚ)^3
    let K := (a 2 : ℚ)^3-(a 0 : ℚ)^3
    H/K ≠ (1/2 : ℚ) ∧ H/K ≠ 2 ∧ H/K ≠ -1 := by
  dsimp only
  let H := (a 1 : ℚ)^3-(a 0 : ℚ)^3
  let K := (a 2 : ℚ)^3-(a 0 : ℚ)^3
  have cb := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  have lo : (a 0 : ℚ) < a 1 := by exact_mod_cast am (by decide : (0:I)<1)
  have hi : (a 1 : ℚ) < a 2 := by exact_mod_cast am (by decide : (1:I)<2)
  have hp : 0 < H := sub_pos.mpr (cb lo)
  have hk : H < K := sub_lt_sub_right (cb hi) _
  have kp := hp.trans hk
  change H/K ≠ (1/2:ℚ) ∧ H/K ≠ 2 ∧ H/K ≠ -1
  refine ⟨?_,?_,?_⟩
  · intro half
    have he := (div_eq_iff kp.ne').mp half
    have prog : (a 0 : ℚ)^3+(a 2 : ℚ)^3=2*(a 1 : ℚ)^3 := by
      dsimp [H,K] at he
      linarith
    rcases CubeProgressions.rational_cube_progression.mp prog with e | e
    · exact lo.ne e.1
    · exact (show (0:ℚ)<a 1 by exact_mod_cast ap 1).ne' e.1
  · have e := (div_lt_iff₀ kp).mpr (show H < 1*K by simpa using hk)
    linarith
  · have e := div_pos hp kp
    linarith

/-- At the line y=z=1 the plane sextic meets a divisor contracted
to an icosahedral cusp by Fan–von Känel's map (8.3). -/
theorem ico_cusp_test {F : Type*} [Field F] {A B u : F}
    (b0 : B ≠ 1) (b1 : A+B ≠ 0) (curve : u^6+A*u^3+B=1) :
    let t₀ := ((1:F)-1)*(u+u-1)
    let t₁ := u+1-u^2-1
    let t₂ := u*(1-1-u)
    let t₃ := 1-u+u^2-1
    t₀ = 0 ∧ -t₁*t₂*t₃*(t₀+t₁+t₂+t₃) ≠ 0 := by
  have u0 : u ≠ 0 := by rintro rfl; apply b0; simpa using curve
  have u1 : u ≠ 1 := by
    rintro rfl
    apply b1
    linear_combination curve
  refine ⟨by ring, ?_⟩
  rw [show -(u+1-u^2-1)*(u*(1-1-u))*(1-u+u^2-1)*
    ((1-1)*(u+u-1)+(u+1-u^2-1)+u*(1-1-u)+(1-u+u^2-1))=u^6*(u-1)^2 by ring]
  exact mul_ne_zero (pow_ne_zero _ u0) (pow_ne_zero _ (sub_ne_zero.mpr u1))

private def cuboctahedron : Fin 12 → Fin 3 → ℤ :=
  ![![1,1,0], ![1,-1,0], ![-1,1,0], ![-1,-1,0],
    ![1,0,1], ![1,0,-1], ![-1,0,1], ![-1,0,-1],
    ![0,1,1], ![0,1,-1], ![0,-1,1], ![0,-1,-1]]

/-- After division by √2 the twelve vectors have unit length and
pairwise inner product at most 1/2. -/
theorem cuboctahedron_certificate :
    (∀ i, ∑ k : Fin 3, (cuboctahedron i k)^2 = 2) ∧
    (∀ i j, i ≠ j → ∑ k : Fin 3, cuboctahedron i k*cuboctahedron j k ≤ 1) := by
  decide +kernel

#print axioms table_sorted
#print axioms fibre_width_of_grid_cutoff
#print axioms grid_square_of_fibre_width
#print axioms grid_square_of_sextic_width
#print axioms last_numerator_bound
#print axioms nonharmonic_seed
#print axioms ico_cusp_test
#print axioms cuboctahedron_certificate
end OMA.SemiMagicCubes.WholeSquareFixedRowMordell
