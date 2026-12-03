import WholeSquareAxialWindowCrossing
import WholeSquareAdjugateShape

/-! Divisibility and limits of the six reflected chord residuals. -/
namespace OMA.SemiMagicCubes.WholeSquareReflectedChordBudget
open ResearchClaims WholeSquareMixedMinor WholeSquareUncreditedGapNorm
open SixGapSharpness (indexPair)
abbrev I := Fin 3

def chord {R : Type} [Ring R] (x y : I → R) : R :=
  (x 2-x 1)*(y 1+x 0)-(y 2-y 1)*(x 1+y 0)

def t {R : Type} [Ring R] (g : Grid R) (i j : I) : R :=
  chord (fun k => g k i) (fun k => g k j)

def affine {R : Type} [Ring R] (x y : I → R) : R :=
  (x 1-x 0)*(y 2-y 1)-(x 2-x 1)*(y 1-y 0)

def mixed {R : Type} [Ring R] (x y : I → R) : R := (x 2-x 1)-(y 2-y 1)

theorem chord_affine {R : Type} [CommRing R] (x y : I → R) :
    chord x y = (x 0+y 0)*mixed x y-affine x y := by unfold chord mixed affine; ring

theorem chord_cofactor {R : Type} [CommRing R] (x y : I → R) :
    chord x y = x 2*y 1-x 1*y 2 + x 0*(x 2-x 1)-y 0*(y 2-y 1) := by
  unfold chord; ring

theorem cycle {R : Type} [CommRing R] (g : Grid R) :
    t g 0 1+t g 1 2-t g 0 2 = -rowAffine g 2 := by
  have a : indexPair 0 = (0,1) := rfl
  have b : indexPair 2 = (1,2) := rfl
  simp only [t,chord,rowAffine,colAffine,step,SixGaps.transpose,a,b]
  ring

/-- The gcd of the three chord integers divides an already measured
affine minor. A vanishing chord may be included in the gcd. -/
theorem common_dvd_affine {g : Grid ℤ} {d : ℤ} (h₀ : d ∣ t g 0 1)
    (h₁ : d ∣ t g 1 2) (h₂ : d ∣ t g 0 2) : d ∣ rowAffine g 2 := by
  have h := dvd_sub (dvd_add h₀ h₁) h₂
  rw [cycle] at h
  exact dvd_neg.mp h

/-- All known common depth with the mixed difference is already shared
with the affine minor. This holds at every prime and for nonunits. -/
theorem common_mixed_iff (x y : I → ℤ) {d : ℤ} (h : d ∣ mixed x y) :
    d ∣ chord x y ↔ d ∣ affine x y := by
  have k := dvd_mul_of_dvd_right h (x 0+y 0)
  rw [chord_affine]
  constructor
  · intro j
    simpa using dvd_sub k j
  · exact dvd_sub k

/-- A uniform real bound by two positive pieces of the mixed and affine
accounts. The actual first roots and the actual late step are retained. -/
theorem shape_cap (x y : I → ℝ) (low : 0 ≤ x 0+y 0) (late : 0 ≤ mixed x y)
    (A : 0 ≤ affine x y) (v : 0 ≤ x 1-x 0) :
    |chord x y| ≤ max ((x 0+y 0)*mixed x y) ((x 2-x 1)*((x 1-x 0)-(y 1-y 0))) := by
  have e : affine x y = (x 2-x 1)*((x 1-x 0)-(y 1-y 0))-(x 1-x 0)*mixed x y := by
    unfold affine mixed; ring
  have cap : affine x y ≤ (x 2-x 1)*((x 1-x 0)-(y 1-y 0)) := by
    rw [e]; exact sub_le_self _ (mul_nonneg v late)
  have nonneg := mul_nonneg low late
  rw [chord_affine]
  have hl := le_max_left ((x 0+y 0)*mixed x y) ((x 2-x 1)*((x 1-x 0)-(y 1-y 0)))
  have hr := le_max_right ((x 0+y 0)*mixed x y) ((x 2-x 1)*((x 1-x 0)-(y 1-y 0)))
  exact abs_le.mpr ⟨by linarith only [nonneg,cap,hr],by linarith only [A,hl]⟩


/-- The factor left outside two axial common divisors must still pay N.
Each common divisor is bounded by the associated last affine minor. -/
theorem residual_above_common {E C F Z N : ℤ} (zp : 0 < Z) (fp : 0 ≤ F)
    (paid : 4*Z^4*N < E) (fac : E = C*F) (cap : C ≤ Z^4) : 4*N < F := by
  apply (mul_lt_mul_iff_right₀ (pow_pos zp 4)).mp
  calc
    _ = 4*Z^4*N := by ring
    _ < E := paid
    _ = C*F := fac
    _ ≤ _ := mul_le_mul_of_nonneg_right cap fp

/-- The two positive terms in the shape bound also give a lower bound
when the initial root scale dominates the spans. -/
theorem base_dominant_lower (x y : I → ℝ) {m : ℝ}
    (base : 2*m ≤ x 0+y 0) (v : 0 ≤ x 1-x 0) (late : 0 ≤ mixed x y)
    (early_cap : (x 2-x 1)*((x 1-x 0)-(y 1-y 0)) ≤ (4/3)*m*mixed x y) :
    (2/3)*m*mixed x y ≤ chord x y := by
  have e : affine x y = (x 2-x 1)*((x 1-x 0)-(y 1-y 0))-(x 1-x 0)*mixed x y := by
    unfold affine mixed; ring
  rw [chord_affine,e]
  nlinarith only [mul_le_mul_of_nonneg_right base late,early_cap,mul_nonneg v late]

/-- Cubic content of a parallel strip scales its chord quadratically. -/
theorem chord_scale {R : Type} [CommRing R] (x y : I → R) (c : R) :
    chord (fun i => c*x i) (fun i => c*y i) = c^2*chord x y := by unfold chord; ring

theorem phase_formula {R : Type} [CommRing R] (x r : I → R) :
    chord x (fun i => r i*x i) = (r 1-r 2)*x 1*x 2 +
      (1-r 0*r 2)*x 0*x 2 + (r 0*r 1-1)*x 0*x 1 := by
  unfold chord; ring

/-- Phase-enforced vanishing on a pair with all six endpoints units.
The converse tests polynomial vanishing in the three free roots. -/
theorem phase_identity_iff {R : Type} [CommRing R] (r : I → R) :
    (∀ x, chord x (fun i => r i*x i) = 0) ↔ r 1=r 2 ∧ r 0*r 1=1 := by
  constructor
  · intro h
    have a := h (![0,1,1] : I → R)
    have b := h (![1,1,0] : I → R)
    rw [phase_formula] at a b
    have ea : r 1-r 2=0 := by simpa [Matrix.cons_val_two] using a
    have eb : r 0*r 1-1=0 := by simpa [Matrix.cons_val_two] using b
    exact ⟨sub_eq_zero.mp ea,sub_eq_zero.mp eb⟩
  · rintro ⟨a,b⟩ x
    rw [phase_formula,← a,b]; simp

/-- With a perpendicular collision of the last two indices, the two
ordinary agreements force the chord. Other phases have explicit coefficients. -/
theorem late_phase_formula {R : Type} [CommRing R] (x y : I → R) (a b : R)
    (hx : x 2=a*x 1) (hy : y 2=b*y 1) :
    chord x y = (a-b)*x 1*y 1+(a-1)*x 0*x 1-(b-1)*y 0*y 1 := by
  unfold chord; rw [hx,hy]; ring

theorem two_rows_zero {R : Type} [CommRing R] (g : Grid R) (k i j : I)
    (h : ∀ a b, a ≠ k → g a b = 0) : t g i j = 0 := by
  fin_cases k
  · have a (b : I) : g 1 b=0 := h 1 b (by decide)
    have c (b : I) : g 2 b=0 := h 2 b (by decide)
    simp [t,chord,a,c]
  · have a (b : I) : g 0 b=0 := h 0 b (by decide)
    have c (b : I) : g 2 b=0 := h 2 b (by decide)
    simp [t,chord,a,c]; ring
  · have a (b : I) : g 0 b=0 := h 0 b (by decide)
    have c (b : I) : g 1 b=0 := h 1 b (by decide)
    simp [t,chord,a,c]

/-- A common root factor on any two parallel lines divides every
perpendicular chord. This also handles a missed (zero) parallel chord. -/
theorem strip_dvd {g : Grid ℤ} (d : ℕ) (k i j : I)
    (h : ∀ a b, a ≠ k → (d:ℤ) ∣ g a b) : (d:ℤ) ∣ t g i j := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
  have eq := two_rows_zero (fun a b => (g a b : ZMod d)) k i j
    (fun a b ab => (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr (h a b ab))
  simpa [t,chord] using eq

section Seeds

private def template {F : Type} [CommRing F] (b c z : F) : Grid F :=
  ![![1,b,1],![b,c,z*b],![1,z*b,z]]

private def caps {F : Type} [CommRing F] (g : Grid F) : Prop :=
    (Matrix.of g).det ≠ 0 ∧ minor g ≠ 0 ∧
    (∀ i, colAffine g i ≠ 0 ∧ rowAffine g i ≠ 0) ∧
    (∀ i j, (step g i j = 0 ↔ i = 1 ∧ j = 0) ∧
      (step (SixGaps.transpose g) i j = 0 ↔ i = 1 ∧ j = 0) ∧
      (rectMinor g i j = 0 ↔ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

private def seeded {F : Type} [CommRing F] (b c z : F) (σ : I → I) : Prop :=
  let g := template b c z
  let v : Grid F := ![![1,b^3,1],![b^3,c^3,b^3],![1,b^3,1]]
  let h : Grid F := fun i j => g (σ i) (σ j)
  (∀ i j, g i j ≠ 0 ∧ g i j^3=v i j) ∧ caps g ∧
  (∀ i j, i ≠ j → t h i j ≠ 0 ∧ t (SixGaps.transpose h) i j ≠ 0)

/-- All six real-order chords are units at each of the three marks of
the common CRT family. At 67 take the other cube-root phase. -/
theorem crossing_units :
    seeded (F:=ZMod 67) 2 6 29 ![0,2,1] ∧
    seeded (F:=ZMod 163) 3 6 104 ![1,0,2] ∧
    seeded (F:=ZMod 571) 2 12 461 id := by
  refine ⟨?_,?_,?_⟩
  all_goals
    unfold seeded caps
    dsimp only
    refine ⟨?_,⟨?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel

private def sparse (edge : Bool) : Grid (ZMod 43) :=
  ![![17,41,6],![if edge then 17 else 16,31,1],![24,32,16]]

/-- Both a private three-phase band and a private repeated-phase band
can be missed by every chord. The changed third-line entry keeps its cube. -/
theorem private_band_units : ∀ edge : Bool,
    (∀ i j, sparse edge i j ≠ 0 ∧
      (sparse edge i j)^3=(WholeSquareCrossNormSparse.sparseValues 0 i j : ZMod 43)) ∧
    (Matrix.of (sparse edge)).det ≠ 0 ∧ minor (sparse edge) ≠ 0 ∧
    (∀ i j, i ≠ j → t (sparse edge) i j ≠ 0 ∧ t (SixGaps.transpose (sparse edge)) i j ≠ 0) := by
  decide +kernel

end Seeds

#print axioms chord_affine
#print axioms chord_cofactor
#print axioms cycle
#print axioms common_dvd_affine
#print axioms common_mixed_iff
#print axioms shape_cap
#print axioms residual_above_common
#print axioms base_dominant_lower
#print axioms chord_scale
#print axioms phase_formula
#print axioms phase_identity_iff
#print axioms late_phase_formula
#print axioms two_rows_zero
#print axioms strip_dvd
#print axioms crossing_units
#print axioms private_band_units

end OMA.SemiMagicCubes.WholeSquareReflectedChordBudget
