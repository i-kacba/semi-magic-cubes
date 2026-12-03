import WholeSquarePairMixedBezout
import WholeSquareLineDifference

/-! Common-gap secants, signed denominator cancellation, and the two
diagonal packet budgets. The heights and local valuations are written inputs. -/
namespace OMA.SemiMagicCubes.WholeSquarePairSecantGram

open scoped BigOperators

section Rings
variable {R : Type*} [CommRing R]

def plusNum (u v m n : R) : R :=
  9 * (n * u - m * v)^2 - (9 * (m^2+n^2) + 3 * (u^2+v^2)) * (u-v)^2

def minusNum (u v m n : R) : R :=
  9 * (n * u + m * v)^2 - (9 * (m^2+n^2) + 3 * (u^2+v^2)) * (u-v)^2

theorem cube_gap (x y : R) :
    (y - x) * (3*(x+y)^2+(y-x)^2) = 4*(y^3-x^3) := by ring

theorem gap_split (u v m n : R) :
    u*(3*m^2+u^2)-v*(3*n^2+v^2) =
      3*u*(m-n)*(m+n)+(u-v)*(3*n^2+u^2+u*v+v^2) := by ring

theorem numerator_difference (u v m n : R) :
    minusNum u v m n - plusNum u v m n = 36*m*n*u*v := by
  unfold plusNum minusNum
  ring

theorem reduced_numerators (u m n : R) :
    plusNum u u m n = 9*u^2*(n-m)^2 ∧
    minusNum u u m n = 9*u^2*(n+m)^2 := by
  constructor
  · unfold plusNum
    ring
  · unfold minusNum
    ring

theorem full_cancellation_plus (k u v m n : ℤ)
    (hu : k ∣ u-v) (hm : k ∣ n-m) : k^2 ∣ plusNum u v m n := by
  have d : k ∣ n*u-m*v := by
    rw [show n*u-m*v=u*(n-m)+m*(u-v) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hm u) (dvd_mul_of_dvd_right hu m)
  unfold plusNum
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd d 2) 9)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu 2) _)

theorem full_cancellation_minus (k u v m n : ℤ)
    (hu : k ∣ u-v) (hm : k ∣ n+m) : k^2 ∣ minusNum u v m n := by
  have d : k ∣ n*u+m*v := by
    rw [show n*u+m*v=u*(n+m)-m*(u-v) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hm u) (dvd_mul_of_dvd_right hu m)
  unfold minusNum
  exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd d 2) 9)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu 2) _)

theorem opposite_sign_units {K : Type*} [Field K]
    (u m n : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hu : u ≠ 0) (hm : m ≠ 0) :
    (n = m → minusNum u u m n ≠ 0) ∧
    (n = -m → plusNum u u m n ≠ 0) := by
  obtain ⟨hp,hn⟩ := reduced_numerators u m n
  have h9 : (9 : K) ≠ 0 := by
    rw [show (9 : K) = 3^2 by ring]
    exact pow_ne_zero 2 h3
  constructor
  · intro hn0
    rw [hn, hn0, ← two_mul]
    exact mul_ne_zero (mul_ne_zero h9 (pow_ne_zero 2 hu)) (pow_ne_zero 2 (mul_ne_zero h2 hm))
  · intro hn0
    rw [hp, hn0, show -m-m= -(2*m) by ring]
    exact mul_ne_zero (mul_ne_zero h9 (pow_ne_zero 2 hu))
      (pow_ne_zero 2 (neg_ne_zero.mpr (mul_ne_zero h2 hm)))

def quad (x y : R) : R := x^2+x*y+y^2

theorem step_factor (a b c d : R) (h : d^3-b^3=c^3-a^3) :
    ((b-a)-(d-c))*quad a c*quad b d =
      (c^3-a^3)*(quad b d-quad a c) := by
  unfold quad
  linear_combination - (a^2+a*c+c^2) * h

theorem diagonal_value (a b c d : R) (h : a^3+d^3=b^3+c^3) :
    a^3+d^3 = b^3+c^3 ∧ a^3+(c^3-a^3)+(b^3-a^3)=d^3 := by
  exact ⟨h,by linear_combination -h⟩

end Rings

section Fields
variable {K : Type*} [Field K] [CharZero K]

theorem two_secants {D w u v m n : K} (hw : w^3=D) (wn : w ≠ 0)
    (un : u ≠ 0) (vn : v ≠ 0) (uv : u-v ≠ 0)
    (hu : u*(3*m^2+u^2)=4*D) (hv : v*(3*n^2+v^2)=4*D) :
    let X := 12*w/u
    let Y := 36*m/u
    let X' := 12*w/v
    let Y' := 36*n/v
    ((Y'-Y)/(X'-X))^2-X-X' = plusNum u v m n / (w^2*(u-v)^2) ∧
    ((-Y'-Y)/(X'-X))^2-X-X' = minusNum u v m n / (w^2*(u-v)^2) := by
  dsimp only
  have hX : 12*w/v-12*w/u = 12*w*(u-v)/(u*v) := by field_simp
  have hY₁ : 36*n/v-36*m/u = 36*(n*u-m*v)/(u*v) := by field_simp
  have hY₂ : -(36*n/v)-36*m/u = -(36*(n*u+m*v)/(u*v)) := by field_simp; ring
  have X₁ : 12*w/u = (9*m^2+3*u^2)/w^2 := by
    field_simp
    linear_combination 12*hw - 3*hu
  have X₂ : 12*w/v = (9*n^2+3*v^2)/w^2 := by
    field_simp
    linear_combination 12*hw - 3*hv
  rw [hX,hY₁,hY₂]
  constructor
  · nth_rw 1 [X₁]
    nth_rw 1 [X₂]
    unfold plusNum
    field_simp
    ring
  · nth_rw 1 [X₁]
    nth_rw 1 [X₂]
    unfold minusNum
    field_simp
    ring

theorem secant_cube (N w D e : K) (hw : w^3=D) :
    (N/(w^2*e^2))^3 = N^3/(D^2*e^6) := by
  rw [div_pow,mul_pow,←pow_mul,←pow_mul,←hw]
  ring

end Fields

def packetA : Fin 3 → Fin 8 := ![0,2,5]
def packetB : Fin 3 → Fin 8 := ![1,3,6]

def pairWeight (left right : Fin 3 → Fin 8) (i : Fin 3) : ℕ :=
  let (a,b) := WholeSquareFullEllipticProduct.pairs i
  ∑ j : Fin 3, WholeSquarePairMixedBezout.mu {left a,left b,right j,4,7}

theorem packet_weights :
    pairWeight packetA packetB = ![15,15,13] ∧
    pairWeight packetB packetA = ![15,15,13] := by decide +kernel

theorem reverse_budget {H D C : ℝ} (h : H ≤ 1215*D + C) :
    (H-C)/1215 ≤ D := by linarith

theorem root_budget {z H D C₁ C₂ : ℝ}
    (hz : z ≤ 18*H+C₁) (h : H ≤ 1215*D+C₂) : z ≤ 21870*D+18*C₂+C₁ := by
  linarith

theorem polar (x y b : ℝ) : ((x+y+2*b)-(x+y-2*b))/4 = b := by ring

theorem center_three (x y z a b c : ℝ) :
    ((x+y-2*a)+(x+z-2*b)+(y+z-2*c))/3 =
      x+y+z-(x+y+z+2*(a+b+c))/3 := by ring

/-- A quotient with kernel killed by three cannot send a point of
nonzero nine-multiple to three-torsion. -/
theorem quotient_nonflex {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (f : G →+ G') (ker : ∀ x, f x = 0 → (3 : ℕ) • x = 0) {x : G}
    (hx : (9 : ℕ) • x ≠ 0) : (3 : ℕ) • f x ≠ 0 := by
  intro z
  have q : f ((3 : ℕ) • x) = 0 := by rwa [map_nsmul]
  exact hx (by simpa only [smul_smul, show (3 : ℕ) * 3 = 9 by decide] using ker _ q)

/-- The extra poles and the pole sums for opposite signs are distinct
unless the corresponding sum lies in the flex subgroup. -/
theorem mixed_poles_distinct {G : Type*} [AddCommGroup G] {a b d e : G}
    (hb : (3 : ℕ) • b = 0) (h : (3 : ℕ) • (d+e) ≠ 0) :
    a+b-d ≠ a+e-b := by
  intro eq
  have he : d+e=(2 : ℕ) • b := by
    calc
      d+e = (a+e-b)-(a+b-d)+(2 : ℕ) • b := by abel
      _ = (2 : ℕ) • b := by rw [eq,sub_self,zero_add]
  apply h
  rw [he]
  calc
    (3 : ℕ) • ((2 : ℕ) • b) = (2 : ℕ) • ((3 : ℕ) • b) := by
      simp only [smul_smul, Nat.mul_comm]
    _ = 0 := by rw [hb,smul_zero]

/-- A degree-three cover of an elliptic curve over a curve of nonnegative
genus cannot be totally ramified at four distinct points. -/
theorem four_ramification_obstruction (genus ram : ℕ)
    (eq : ram+6*genus=6) (h : 8 ≤ ram) : False := by omega

theorem spectral_test {H D T : ℝ} (ht : T ≤ D/3) (hd : D < H/108) :
    T < H/324 := by linarith

theorem five_units :
    ∀ x : Fin 3, ∀ b : Fin 3,
      ((![0,0,1] : Fin 3 → ZMod 5) x + (![1,3,2] : Fin 3 → ZMod 5) b) ≠ 0 := by
  decide +kernel

#print axioms cube_gap
#print axioms gap_split
#print axioms numerator_difference
#print axioms reduced_numerators
#print axioms full_cancellation_plus
#print axioms full_cancellation_minus
#print axioms opposite_sign_units
#print axioms step_factor
#print axioms diagonal_value
#print axioms two_secants
#print axioms secant_cube
#print axioms packet_weights
#print axioms reverse_budget
#print axioms root_budget
#print axioms polar
#print axioms center_three
#print axioms quotient_nonflex
#print axioms mixed_poles_distinct
#print axioms four_ramification_obstruction
#print axioms spectral_test
#print axioms five_units

end OMA.SemiMagicCubes.WholeSquarePairSecantGram
