import WholeSquareValueDeterminant

/-! The common Heron discriminant in the original row and column order. -/
namespace OMA.SemiMagicCubes.WholeSquareUnitaryCubes

abbrev I := Fin 3
abbrev Table := I → I → ℚ

def chart (S a b c d : ℚ) : Table :=
  ![![a,b,S-a-b], ![c,d,S-c-d], ![S-a-c,S-b-d,a+b+c+d-S]]

theorem chart_of_sums (m : Table) (S : ℚ) (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) :
    m = chart S (m 0 0) (m 0 1) (m 1 0) (m 1 1) := by
  simp only [Fin.sum_univ_three] at rows cols
  funext i j
  fin_cases i <;> fin_cases j <;> simp [chart] <;>
    linarith only [rows 0, rows 1, rows 2, cols 0, cols 1]

-- Two selected lines and their complement.
def first : I → I := ![0,0,1]
def second : I → I := ![1,2,2]
def third : I → I := ![2,1,0]

def pairProduct (m : Table) (r j : I) := m (first r) j * m (second r) j
def rectangle (m : Table) (r c : I) := pairProduct m r (first c) * pairProduct m r (second c)
def traceTerm (m : Table) (r c : I) :=
  pairProduct m r (first c) + pairProduct m r (second c) - pairProduct m r (third c)
def heron (a b c : ℚ) := 4*a*b-(a+b-c)^2
def disc (m : Table) := heron (pairProduct m 0 0) (pairProduct m 0 1) (pairProduct m 0 2)

/-- A single discriminant for all nine rectangles of a semi-magic table. -/
theorem common_discriminant (m : Table) (S : ℚ) (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) (r c : I) :
    (traceTerm m r c)^2 + disc m = 4*rectangle m r c := by
  rw [chart_of_sums m S rows cols]
  fin_cases r <;> fin_cases c <;>
    simp [traceTerm, disc, heron, rectangle, pairProduct, chart, first, second, third] <;> ring

def cubes (v : Table) : Table := fun i j => (v i j)^3

theorem cube_rectangle (v : Table) (r c : I) :
    rectangle (cubes v) r c = (rectangle v r c)^3 := by
  unfold rectangle pairProduct cubes
  ring

/-- Integral roots specialize to nine rational points on the same Mordell curve. -/
theorem common_mordell (v : Table) (S : ℚ) (rows : ∀ i, ∑ j, cubes v i j = S)
    (cols : ∀ j, ∑ i, cubes v i j = S) (r c : I) :
    (4*traceTerm (cubes v) r c)^2 = (4*rectangle v r c)^3-16*disc (cubes v) := by
  have e := common_discriminant (cubes v) S rows cols r c
  rw [cube_rectangle] at e
  linear_combination 16*e

/-- Explicit norm in the quadratic algebra with generator squaring to -disc. -/
theorem rectangle_norm (v : Table) (S : ℚ) (rows : ∀ i, ∑ j, cubes v i j = S)
    (cols : ∀ j, ∑ i, cubes v i j = S) (r c : I) (hn : rectangle v r c ≠ 0) :
    (traceTerm (cubes v) r c/(2*rectangle v r c))^2 +
      disc (cubes v)*(1/(2*rectangle v r c))^2 = rectangle v r c := by
  have e := common_discriminant (cubes v) S rows cols r c
  rw [cube_rectangle] at e
  field_simp
  linear_combination e

private theorem phase_cube {p a : ℚ} (an : a ≠ 0) (h : p^2=a^3) : (p/a)^3=p := by
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero _ an)).mpr
  linear_combination p*h

/-- A degenerate unitarity triangle with nonzero rational cube data would give
two nonzero rational cubes summing to one. -/
theorem heron_cubes_ne_zero {A B C : ℚ} (an : A ≠ 0) (bn : B ≠ 0) (cn : C ≠ 0) :
    heron (A^3) (B^3) (C^3) ≠ 0 := by
  intro boundary
  let a := A/C
  let b := B/C
  have h : heron (a^3) (b^3) 1 = 0 := by
    dsimp [heron,a,b]
    field_simp
    unfold heron at boundary
    linear_combination boundary
  let p := (1+a^3-b^3)/2
  have ha : p^2=a^3 := by dsimp [p]; unfold heron at h; linear_combination -h/4
  have hb : (1-p)^2=b^3 := by dsimp [p]; unfold heron at h; linear_combination -h/4
  have a0 : a ≠ 0 := div_ne_zero an cn
  have b0 : b ≠ 0 := div_ne_zero bn cn
  have p0 : p ≠ 0 := by intro z; exact (pow_ne_zero 3 a0) (by simpa only [z, zero_pow (by decide : 2 ≠ 0)] using ha.symm)
  have q0 : 1-p ≠ 0 := by intro z; exact (pow_ne_zero 3 b0) (by simpa only [z, zero_pow (by decide : 2 ≠ 0)] using hb.symm)
  apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
    (p/a) ((1-p)/b) 1 (div_ne_zero p0 a0) (div_ne_zero q0 b0) one_ne_zero
  rw [phase_cube a0 ha, phase_cube b0 hb]
  ring

theorem disc_ne_zero (v : Table) (nz : ∀ i j, v i j ≠ 0) : disc (cubes v) ≠ 0 := by
  have prod (j : I) : pairProduct (cubes v) 0 j = (pairProduct v 0 j)^3 := by
    unfold pairProduct cubes
    ring
  have ne (j : I) : pairProduct v 0 j ≠ 0 := mul_ne_zero (nz _ _) (nz _ _)
  unfold disc
  simp only [prod]
  exact heron_cubes_ne_zero (ne _) (ne _) (ne _)

/-- Both signs occur for positive distinct semi-magic value tables over the reals. -/
theorem sign_controls :
    let a := chart 300 91 100 106 98
    let b := chart 300 2 146 154 3
    let good (m : Table) := (∀ i j, 0 < m i j) ∧
      (∀ u v : I × I, m u.1 u.2 = m v.1 v.2 → u=v) ∧
      (∀ i, ∑ j, m i j = 300) ∧ (∀ j, ∑ i, m i j = 300)
    good a ∧ good b ∧ 0 < disc a ∧ disc b < 0 := by
  simp only [Fin.sum_univ_three]
  decide +kernel

#print axioms common_discriminant
#print axioms common_mordell
#print axioms rectangle_norm
#print axioms heron_cubes_ne_zero
#print axioms disc_ne_zero
#print axioms sign_controls

end OMA.SemiMagicCubes.WholeSquareUnitaryCubes
