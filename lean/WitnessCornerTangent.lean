import WitnessTripleContact

/-! Cleared polynomial roots on the cubic-contact family. -/

namespace OMA.WitnessCornerTangent

open WitnessTripleContact

def h (B q : ℚ) : ℚ := -3 / 2 + B * q
def j (B q : ℚ) : ℚ := 2 * B + q * h B q ^ 2
def p (B q : ℚ) : ℚ := 1 + q ^ 2 * h B q
def m (B q : ℚ) : ℚ := 1 + q ^ 3 * j B q
def t (B q : ℚ) : ℚ := m B q ^ 2 + m B q + 1
def w (B q : ℚ) : ℚ := 2 * q * j B q * t B q

def a (B q : ℚ) : ℚ := 3 * m B q - q * h B q * m B q - q ^ 2 * j B q
def b (B q : ℚ) : ℚ := 6 * m B q - a B q
def c (B q : ℚ) : ℚ := 3 + q * h B q - q ^ 2 * j B q * (m B q + 1)
def d (B q : ℚ) : ℚ := 6 - c B q

def rowCore (B q : ℚ) : ℚ :=
  (-h B q * (m B q + 1) + q * j B q * m B q + 3 * q ^ 2 * j B q) * (a B q + c B q)
    + q ^ 2 * j B q * a B q ^ 2

def colCore (B q : ℚ) : ℚ :=
  q * j B q * (3 * q - q ^ 2 * h B q - m B q - 2) * (a B q + d B q) + q ^ 2 * j B q * a B q ^ 2

def rowX (B q : ℚ) : ℚ := rowCore B q - w B q * q * c B q
def rowY (B q : ℚ) : ℚ := m B q * rowCore B q - w B q * q * a B q
def colX (B q : ℚ) : ℚ := w B q * q * a B q - m B q * colCore B q
def colY (B q : ℚ) : ℚ := w B q * q * d B q - colCore B q

def eight (B q : ℚ) : List ℚ :=
  [w B q * q * a B q, w B q * q * c B q, colX B q,
    w B q * q * d B q, w B q * q * b B q, colY B q, rowX B q, rowY B q]

def numerator (B q : ℚ) : ℚ := rowX B q ^ 3 + colX B q ^ 3 - (w B q * q * a B q) ^ 3

theorem euler_p (B q : ℚ) : p B q = 1 - 3 * q ^ 2 / 2 + B * q ^ 3 := by
  unfold p h
  ring

theorem euler_m (B q : ℚ) : mE (p B q) q = m B q := by
  unfold mE p m j h
  ring

theorem w_pos (B q : ℚ) (hB : 0 < B) (hq : 0 < q) : 0 < w B q := by
  have hj : 0 < j B q := by unfold j; positivity
  have ht : 0 < t B q := by unfold t; nlinarith [sq_nonneg (m B q + 1 / 2)]
  unfold w
  positivity

theorem euler_cells (B q : ℚ) :
    aE (p B q) q = q * a B q ∧ bE (p B q) q = q * b B q ∧
      cE (p B q) q = q * c B q ∧ dE (p B q) q = q * d B q := by
  simp only [aE, bE, cE, dE, euler_m]
  simp only [p, a, b, c, d, m]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cores (B q : ℚ) :
    m B q * a B q ^ 2 - c B q ^ 2 = q * rowCore B q ∧
      m B q * a B q ^ 2 - d B q ^ 2 = q * colCore B q := by
  simp only [rowCore, colCore, a, c, d, m]
  constructor <;> ring

private theorem m_cube_sub (B q : ℚ) : m B q ^ 3 - 1 = q ^ 3 * j B q * t B q := by
  unfold t m
  ring

private theorem scaled_chord (B q X Y Z : ℚ) (hB : 0 < B) (hq : 0 < q)
    (hXY : X + Y = 6 * q) (hgap : m B q * (q * a B q) ^ 2 - X ^ 2 = q ^ 3 * Z) :
    w B q * (-chordY (q * a B q) X (-(q * b B q)) (-Y)) = Z - w B q * X ∧
    w B q * (-chordX (q * a B q) X (-(q * b B q)) (-Y)) = m B q * Z - w B q * q * a B q := by
  have hX : -Y-X = -(6*q) := by linarith
  have ha : -(q * b B q) - q * a B q = -(6*q*m B q) := by unfold b; ring
  have hj : 0 < j B q := by unfold j; positivity
  have ht : 0 < t B q := by unfold t; nlinarith [sq_nonneg (m B q + 1/2)]
  have hdelta : (-(6 * q)) ^ 3 - (-(6 * q * m B q)) ^ 3 = 216 * q ^ 6 * j B q * t B q := by
    linear_combination 216 * q ^ 3 * m_cube_sub B q
  have hnon : (216 : ℚ) * q ^ 6 * j B q * t B q ≠ 0 := by positivity
  have hL : w B q * (6*q) * lam (q * a B q) X (-(q * b B q)) (-Y) = Z := by
    rw [lam, hX, ha, hdelta, ← mul_div_assoc, div_eq_iff hnon]
    unfold w
    linear_combination 216 * q ^ 3 * j B q * t B q * hgap
  constructor
  · rw [chordY, hX]
    linear_combination hL
  · rw [chordX, ha]
    linear_combination m B q * hL

theorem euler_sections (B q : ℚ) (hB : 0 < B) (hq : 0 < q) :
    rowX B q = w B q * uE (p B q) q ∧ rowY B q = w B q * u2E (p B q) q ∧
      colX B q = w B q * (-s2E (p B q) q) ∧ colY B q = w B q * (-sE (p B q) q) := by
  obtain ⟨ha,hb,hc,hd⟩ := euler_cells B q
  obtain ⟨hrow,hcol⟩ := cores B q
  have hcd : q * c B q + q * d B q = 6*q := by unfold d; ring
  have hr := scaled_chord B q (q*c B q) (q*d B q) (rowCore B q) hB hq hcd
    (by linear_combination q ^ 2 * hrow)
  have hs := scaled_chord B q (q*d B q) (q*c B q) (colCore B q) hB hq (by linarith)
    (by linear_combination q ^ 2 * hcol)
  simp only [uE, u2E, sE, s2E, ha, hb, hc, hd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rowX; linear_combination -hr.1
  · unfold rowY; linear_combination -hr.2
  · unfold colX; linear_combination hs.2
  · unfold colY; linear_combination hs.1

theorem corner_identity (B q : ℚ) (hB : 0 < B) (hq : 0 < q) :
    numerator B q = w B q ^ 3 *
      ((uE (p B q) q) ^ 3 + (-s2E (p B q) q) ^ 3 - (aE (p B q) q) ^ 3) := by
  obtain ⟨hr, -, hc, -⟩ := euler_sections B q hB hq
  rw [numerator, hr, hc, (euler_cells B q).1]
  ring

theorem numerator_boundary (B : ℚ) : rowX B 0 = 18 ∧ colX B 0 = 0 ∧ numerator B 0 = 18 ^ 3 := by
  norm_num [rowX,colX,numerator,rowCore,colCore,a,c,w,t,m,j,h]

end OMA.WitnessCornerTangent

#print axioms OMA.WitnessCornerTangent.euler_p
#print axioms OMA.WitnessCornerTangent.euler_m
#print axioms OMA.WitnessCornerTangent.w_pos
#print axioms OMA.WitnessCornerTangent.euler_cells
#print axioms OMA.WitnessCornerTangent.cores
#print axioms OMA.WitnessCornerTangent.euler_sections
#print axioms OMA.WitnessCornerTangent.corner_identity
#print axioms OMA.WitnessCornerTangent.numerator_boundary
