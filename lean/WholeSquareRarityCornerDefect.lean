import Mathlib

/-! A common defect seen from all additive pivots and both Pell directions. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityCornerDefect

abbrev Cell := Fin 3 × Fin 3

def mark (i h : Fin 3) : ℤ := if i=h then 1 else 0

def rounded (R C : Fin 3 → ℤ) (h : Cell) (δ : ℤ) (i j : Fin 3) : ℤ :=
  R i + C j - δ*mark i h.1*mark j h.2

def extrapolate (V : Fin 3 → Fin 3 → ℤ) (r c i j : Fin 3) : ℤ :=
  V i c + V r j - V r c

theorem pivot_defect (R C : Fin 3 → ℤ) (h : Cell) (δ : ℤ) (r c i j : Fin 3) :
    extrapolate (rounded R C h δ) r c i j - rounded R C h δ i j =
      δ*(mark i h.1-mark r h.1)*(mark j h.2-mark c h.2) := by
  unfold extrapolate rounded
  ring

theorem mark_difference (i r h : Fin 3) :
    mark i h - mark r h = -1 ∨ mark i h - mark r h = 0 ∨ mark i h - mark r h = 1 := by
  unfold mark
  split_ifs <;> norm_num

theorem every_cell_affected (R C : Fin 3 → ℤ) (h : Cell) (δ : ℤ) (i j : Fin 3) :
    ∃ r c : Fin 3,
      |extrapolate (rounded R C h δ) r c i j - rounded R C h δ i j| = |δ| := by
  let r := if i=h.1 then h.1+1 else h.1
  let c := if j=h.2 then h.2+1 else h.2
  have next (a : Fin 3) : a+1 ≠ a := by
    fin_cases a <;> decide
  refine ⟨r,c,?_⟩
  rw [pivot_defect]
  by_cases ir : i=h.1 <;> by_cases jc : j=h.2 <;>
    simp [r,c,mark,ir,jc,next]

/-- Every deletion other than the damaged cell retains an exact rectangle
whose signed residual is the original defect. -/
theorem other_deletion_forces_exact (R C : Fin 3 → ℤ) (h k : Cell) (δ : ℤ)
    (diff : h ≠ k)
    (exactExcept : ∀ r c : Fin 3, (r,c) ≠ k → (h.1,c) ≠ k → (r,h.2) ≠ k →
        (h.1,h.2) ≠ k →
        extrapolate (rounded R C h δ) r c h.1 h.2 = rounded R C h δ h.1 h.2) :
    δ = 0 := by
  have third : ∀ a b : Fin 3, ∃ t : Fin 3, t ≠ a ∧ t ≠ b := by decide +kernel
  obtain ⟨r,rh,rk⟩ := third h.1 k.1
  obtain ⟨c,ch,ck⟩ := third h.2 k.2
  have x : (r,c) ≠ k := fun e => rk (congrArg Prod.fst e)
  have y : (h.1,c) ≠ k := fun e => ck (congrArg Prod.snd e)
  have z : (r,h.2) ≠ k := fun e => rk (congrArg Prod.fst e)
  have zero := sub_eq_zero.mpr (exactExcept r c x y z (by simpa using diff))
  rw [pivot_defect] at zero
  simpa [mark,rh,ch] using zero

theorem cube_error_factor (x y : ℝ) :
    |x^3-y^3| = |x-y| * |x^2+x*y+y^2| := by
  have e : x^3-y^3 = (x-y)*(x^2+x*y+y^2) := by ring
  rw [e, abs_mul]

theorem subunit_at_small_root {δ : ℤ} {x y T ε : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (xc : x ≤ T) (yc : y ≤ T) (near : |x-y| ≤ ε)
    (err : |(δ : ℝ)| = |x^3-y^3|) (small : 3*T^2*ε < 1) : δ = 0 := by
  have T0 := x0.trans xc
  have b : x^2+x*y+y^2 ≤ 3*T^2 := by
    nlinarith [mul_le_mul xc xc x0 T0, mul_le_mul xc yc y0 T0,
      mul_le_mul yc yc y0 T0]
  have z : 0 ≤ x^2+x*y+y^2 := by positivity
  have bound : |(δ : ℝ)| < 1 := by
    rw [err, cube_error_factor, abs_of_nonneg z]
    calc
      _ ≤ ε*(3*T^2) := mul_le_mul near b z ((abs_nonneg _).trans near)
      _ < _ := by linarith
  have bn : |δ| < (1 : ℤ) := by exact_mod_cast bound
  rw [abs_lt] at bn
  omega

/-- The two readings on one axis have exactly the same change in norm,
with the shared rounded endpoint supplying the shared midpoint. -/
theorem perturbed_pell {a r U V δ : ℤ}
    (balance : 3*r*U^2+r^3-(3*a*V^2+a^3) = 4*δ) :
    3*((a*V)^2-a*r*U^2) = a*(r^3-a^3-4*δ) := by
  linear_combination -a*balance

theorem subtract_same_defect {a b c U V W δ : ℤ}
    (h₁ : 3*b*U^2+b^3-(3*a*W^2+a^3) = 4*δ)
    (h₂ : 3*c*V^2+c^3-(3*a*W^2+a^3) = 4*δ) :
    3*b*U^2+b^3 = 3*c*V^2+c^3 := by linarith

theorem same_corner_pell_link (a b j : ℤ) :
    b*(a*(2*j-a))-a*(b*(2*j-b)) = a*b*(b-a) := by ring

/-- The two-gap elimination remains valid with one common signed defect. -/
theorem perturbed_two_gap_contrast {a b j P Q δ : ℤ}
    (hp : P = (j-b)^3-(j-a-b)^3) (hq : Q = j^3-(j-b)^3+δ) :
    a*Q-b*P = a*b*(a+b)*(3*j-a-2*b)+a*δ := by
  rw [hp,hq]
  ring

theorem square_pell_factor {k r s U V δ : ℤ}
    (balance : 3*(k*r^2)*U^2+(k*r^2)^3-(3*(k*s^2)*V^2+(k*s^2)^3) = 4*δ) :
    3*k*(r*U-s*V)*(r*U+s*V) = 4*δ-(k*r^2)^3+(k*s^2)^3 := by
  linear_combination balance

theorem resonance_defect {a b k r s U V δ : ℤ} (ha : a=k*s^2) (hb : b=k*r^2)
    (bal : 3*b*U^2+b^3-(3*a*V^2+a^3)=4*δ) (res : r*U=s*V) :
    b^3-a^3=4*δ := by
  have bal' := bal
  rw [ha,hb] at bal'
  have fact := square_pell_factor bal'
  rw [res,sub_self] at fact
  rw [ha,hb]
  linarith

/-- The two square-discriminant zero norms cannot occur together on a
rectangle of distinct roots with a positive mixed root deficit. -/
theorem no_double_resonance {B D S δ : ℤ} (s0 : 0 < S)
    (b0 : S ≤ B) (d0 : S ≤ D) (ne : B ≠ D)
    (hor : B^3-(B-S)^3=4*δ) (ver : D^3-(D-S)^3=4*δ) : False := by
  have factor : 3*S*(B-D)*(B+D-S) =
      (B^3-(B-S)^3)-(D^3-(D-S)^3) := by ring
  rw [hor,ver,sub_self] at factor
  have s1 : 3*S ≠ 0 := by omega
  have end0 : B+D-S ≠ 0 := by omega
  have mid0 : B-D ≠ 0 := sub_ne_zero.mpr ne
  exact (mul_ne_zero (mul_ne_zero s1 mid0) end0) factor

theorem resonance_scale {a b δ W H T G : ℤ}
    (a0 : 1 ≤ a) (ab : a < b) (near : δ≤W)
    (res : b^3-a^3=4*δ) (far : a*H^2 ≤ G-δ)
    (localBound : G ≤ 3*b*T^2) (δlo : -W≤δ) :
    b^2 ≤ 4*W ∧ H^2 ≤ 3*b*T^2+W := by
  have main : b^2 ≤ b^3-a^3 := by
    have d : 1 ≤ b-a := by omega
    have q : b^2 ≤ b^2+b*a+a^2 := by nlinarith [mul_nonneg (by omega : 0≤b) (by omega : 0≤a)]
    have f := mul_le_mul_of_nonneg_right d
      (show 0≤b^2+b*a+a^2 from (sq_nonneg b).trans q)
    nlinarith only [q,f]
  have h := mul_le_mul_of_nonneg_right a0 (sq_nonneg H)
  exact ⟨by linarith, by linarith⟩

/-- The first two visible rows alone still exclude the leading cusp boundary
when the last cube has an error of absolute value at most its root. -/
theorem perturbed_cusp_onset {j E z x y w δ : ℤ} (j9 : 9 ≤ j) (E2 : 2 ≤ E)
    (Ecap : E < j) (xz : 0 < x) (zy : z < y) (z0 : 0 < z)
    (near : |δ| ≤ j)
    (row₀ : z^3-x^3 = j^3-(j-E)^3+δ)
    (row₁ : y^3-w^3 = j^3-(j-E)^3+δ) :
    6*j^2 < y^3 := by
  by_contra! h
  have lowerδ := (abs_le.mp near).1
  have x3 : 0 < x^3 := pow_pos xz _
  have CP := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  by_cases e : E = 2
  · subst E
    have wup : w^3 ≤ 13*j := by nlinarith only [h, row₁, lowerδ]
    have zlo : 4*j^2 < z^3 := by
      nlinarith only [row₀, lowerδ, x3,
        mul_nonneg (show 0≤j-9 by omega) (show 0≤2*j+5 by omega)]
    have wz : 3*z^2 < w^3 := by
      have yy : (z+1)^3 ≤ y^3 := CP.monotone (by omega)
      nlinarith only [yy, row₀, row₁, x3, z0]
    have zup : 3*z^2 < 13*j := wz.trans_le wup
    have l := pow_lt_pow_left₀ zlo (by positivity : 0≤4*j^2) (by decide : (2:ℕ)≠0)
    have u := pow_lt_pow_left₀ zup (by positivity : 0≤3*z^2) (by decide : (3:ℕ)≠0)
    have comp := mul_le_mul_of_nonneg_right j9 (by positivity : 0≤j^3)
    have jp : 0<j^3 := by positivity
    nlinarith only [l,u,comp,jp]
  · have E3 : 3 ≤ E := by omega
    have bot : (j-E)^3 ≤ (j-3)^3 := CP.monotone (by omega)
    have zlo : 6*j^2 < z^3 := by
      nlinarith only [bot,row₀,lowerδ,x3,
        mul_nonneg (show 0≤j-9 by omega) (show 0≤3*j-1 by omega)]
    exact (not_lt_of_ge h) (zlo.trans (CP zy))

/-- The leading-constant boundary retains a polynomial height bound
even before the last integer cube error is zero. -/
theorem perturbed_cusp_boundary {j E z x y w δ : ℤ} (j2 : 2 ≤ j) (E1 : 1 ≤ E)
    (Ecap : E < j) (x0 : 0 < x) (zy : z < y) (z0 : 0 < z)
    (near : |δ| ≤ j) (cap : y^3 ≤ 3*E*j^2)
    (row₀ : z^3-x^3 = j^3-(j-E)^3+δ)
    (row₁ : y^3-w^3 = j^3-(j-E)^3+δ) :
    j < 32*E^4 := by
  have lowerδ := (abs_le.mp near).1
  have x3 : 0 < x^3 := pow_pos x0 _
  have CP := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have span : E*j^2 < j^3-(j-E)^3 := by
    have pr := mul_pos
      (mul_pos (by omega : 0 < E) (by omega : 0 < j-E))
      (by omega : 0 < 2*j-E)
    nlinarith only [pr]
  have nj : 2*j ≤ E*j^2 := by
    have jsize := mul_le_mul_of_nonneg_right j2 (by omega : 0 ≤ j)
    have Esize := mul_le_mul_of_nonneg_right E1 (sq_nonneg j)
    nlinarith only [jsize,Esize]
  have zlo : E*j^2 < 2*z^3 := by nlinarith only [row₀,lowerδ,x3,span,nj]
  have wz : 3*z^2 < w^3 := by
    have yy : (z+1)^3 ≤ y^3 := CP.monotone (by omega)
    nlinarith only [yy,row₀,row₁,x3,z0]
  have E3 : 0 < E^3 := by positivity
  have wu : w^3 ≤ 3*E^2*j+j := by nlinarith only [cap,row₁,lowerδ,E3]
  have leE := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) E1 2
  have leJ : j ≤ E^2*j := by
    simpa using mul_le_mul_of_nonneg_right leE (by omega : 0 ≤ j)
  have zup : z^2 < 2*E^2*j := by linarith
  have p := pow_lt_pow_left₀ zlo (by positivity : 0 ≤ E*j^2) (by decide : (2:ℕ) ≠ 0)
  have q := pow_lt_pow_left₀ zup (sq_nonneg z) (by decide : (3:ℕ) ≠ 0)
  have lower : E^2*j^4 < 32*E^6*j^3 := by nlinarith only [p,q]
  by_contra! h
  have rev := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ E^2*j^3)
  nlinarith only [lower,rev]

theorem far_axis_under_defect {m X r c W M : ℤ} (sep : 2*M < m+X-W)
    (error : |m+X-r-c| ≤ W) : M < r ∨ M < c := by
  by_contra! h
  have up := (abs_le.mp error).2
  omega

/-- Rounding one reconstructed entry is unique once its value is
large enough relative to the entire defect window. -/
theorem unique_large_interval_cube {L W x y : ℤ}
    (x0 : 0 < x) (y0 : 0 < y) (L0 : 0 ≤ L-W)
    (small : (2*W)^3 < (L-W)^2)
    (hx : |x^3-L| ≤ W) (hy : |y^3-L| ≤ W) : x = y := by
  have exclude {a b : ℤ} (a0 : 0 < a) (ab : a < b)
      (ha : |a^3-L| ≤ W) (hb : |b^3-L| ≤ W) : False := by
    have b0 := a0.trans ab
    have low : 1 ≤ b-a := by omega
    have q : b^2 ≤ b^2+b*a+a^2 := by
      nlinarith only [mul_nonneg b0.le a0.le,sq_nonneg a]
    have f := mul_le_mul_of_nonneg_right low
      (show 0≤b^2+b*a+a^2 from (sq_nonneg b).trans q)
    have gap : b^2 ≤ 2*W := by
      linarith only [f,q,(abs_le.mp ha).1,(abs_le.mp hb).2]
    have lower : L-W ≤ b^3 := by linarith [(abs_le.mp hb).1]
    have cb := pow_le_pow_left₀ (sq_nonneg b) gap 3
    have sq := pow_le_pow_left₀ L0 lower 2
    nlinarith only [cb,sq,small]
  rcases lt_trichotomy x y with h | h | h
  · exact (exclude x0 h hx hy).elim
  · exact h
  · exact (exclude y0 h hy hx).elim

#print axioms pivot_defect
#print axioms every_cell_affected
#print axioms other_deletion_forces_exact
#print axioms cube_error_factor
#print axioms subunit_at_small_root
#print axioms perturbed_pell
#print axioms subtract_same_defect
#print axioms same_corner_pell_link
#print axioms perturbed_two_gap_contrast
#print axioms square_pell_factor
#print axioms resonance_defect
#print axioms no_double_resonance
#print axioms resonance_scale
#print axioms perturbed_cusp_onset
#print axioms perturbed_cusp_boundary
#print axioms far_axis_under_defect
#print axioms unique_large_interval_cube

end OMA.SemiMagicCubes.WholeSquareRarityCornerDefect
