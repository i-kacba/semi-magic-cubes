import WholeSquarePlaneDefectHeight
import WholeSquareTieTranslationHeight
import WholeSquareRectangleDefectOverlap

/-! The two physical tie tests on the canonical normalized gaps of every grid. -/
namespace OMA.SemiMagicCubes.WholeSquarePlaneCanonicalShape

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareRectangleDefectShape (gapGcd rowGap colGap)
open WholeSquareRectangleDefectHeight (normalizedSpan)
open WholeSquareSixShiftShared (cells)
open WholeSquareTieTranslation

def adjacent (g : Grid ℤ) : Fin 4 → ℤ :=
  ![rowGap g 2, colGap g 2, rowGap g 0, colGap g 0]

def canonical (g : Grid ℤ) : Shape :=
  ⟨rowGap g 2 / gapGcd g, colGap g 2 / gapGcd g,
   rowGap g 0 / gapGcd g, colGap g 0 / gapGcd g⟩

private theorem divides_adjacent (g : Grid ℤ) (d : ℤ) :
    d ∣ gapGcd g ↔ ∀ i, d ∣ adjacent g i := by
  have axes : d ∣ gapGcd g ↔
      (∀ i, d ∣ rowGap g i) ∧ (∀ j, d ∣ colGap g j) := by
    simp only [←Int.natAbs_dvd_natAbs, gapGcd, Int.natAbs_natCast, Nat.dvd_gcd_iff,
      Finset.dvd_gcd_iff, Finset.mem_univ, forall_const]
  constructor
  · intro h i
    obtain ⟨r,c⟩ := axes.mp h
    fin_cases i
    · exact r 2
    · exact c 2
    · exact r 0
    · exact c 0
  · intro h
    have r₀ : d ∣ rowGap g 0 := h 2
    have r₂ : d ∣ rowGap g 2 := h 0
    have c₀ : d ∣ colGap g 0 := h 3
    have c₂ : d ∣ colGap g 2 := h 1
    apply axes.mpr
    constructor <;> intro i <;> fin_cases i
    · exact r₀
    · exact (show rowGap g 1 = rowGap g 2 + rowGap g 0 by
        dsimp [rowGap,WholeSquareMixedCubicBand.lo,WholeSquareMixedCubicBand.hi]; ring) ▸ r₂.add r₀
    · exact r₂
    · exact c₀
    · exact (show colGap g 1 = colGap g 2 + colGap g 0 by
        dsimp [colGap,WholeSquareMixedCubicBand.lo,WholeSquareMixedCubicBand.hi]; ring) ▸ c₂.add c₀
    · exact c₂

theorem canonical_shape {g : Grid ℤ} (hg : g∈candidates) :
    0 < gapGcd g ∧ Admissible (canonical g) ∧ Matches (canonical g) (gapGcd g) g ∧
    span (canonical g) = normalizedSpan g := by
  obtain ⟨frame⟩ := WholeSquareRectangleDefectShape.shape hg
    (by decide : ((0,0) : Fin 3 × Fin 3) ≠ (1,1))
  have gp : 0 < gapGcd g := frame.G_eq ▸ frame.G_pos
  have divs := (divides_adjacent g (gapGcd g)).mp (dvd_refl _)
  have scale (i : Fin 4) : gapGcd g * gaps (canonical g) i = adjacent g i := by
    have d := Int.mul_ediv_cancel' (divs i)
    fin_cases i <;> exact d
  have m := matches_of_gaps hg.1 (scale 0).symm (scale 2).symm (scale 1).symm (scale 3).symm
  have top := m 2 2
  change g 2 2^3=g 0 0^3+gapGcd g*((_+_)+(_+_)) at top
  have width : WholeSquareRectangleDefectHeight.span g = gapGcd g * span (canonical g) := by
    unfold WholeSquareRectangleDefectHeight.span span
    linear_combination top
  refine ⟨gp,⟨?_,?_,?_⟩,m,?_⟩
  · intro i
    have p : 0 < adjacent g i := by
      fin_cases i
      · exact WholeSquareRectangleDefectLedger.row_pos hg.1 2
      · exact WholeSquareRectangleDefectLedger.col_pos hg.1 2
      · exact WholeSquareRectangleDefectLedger.row_pos hg.1 0
      · exact WholeSquareRectangleDefectLedger.col_pos hg.1 0
    exact pos_of_mul_pos_right ((scale i).symm ▸ p) gp.le
  · let c := Finset.univ.gcd (gaps (canonical g))
    have mult : gapGcd g * c ∣ gapGcd g := (divides_adjacent g _).mpr fun i => by
      rw [←scale i]
      exact mul_dvd_mul_left _ (Finset.gcd_dvd (Finset.mem_univ i))
    obtain ⟨k,h⟩ := mult
    have ck : c*k=1 := by
      apply mul_left_cancel₀ gp.ne'
      rw [←mul_assoc,←h,mul_one]
    have signs := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ ck)
    have nonneg : 0 ≤ c := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
    change c=1
    omega
  · intro i k j l eq
    apply hg.1.1
    apply (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).injective
    change g i j^3 = g k l^3
    rw [m i j,m k l,eq]
  · rw [normalizedSpan,width,Int.mul_ediv_cancel_left _ gp.ne']

theorem plane_cases {g : Grid ℤ} (hg : g∈candidates)
    (p : WholeSquareSixShiftGlobal.Plane (cells hg)) : ∃ e : Tie, Holds e g := by
  rcases WholeSquareSixShiftGlobal.plane_tie hg p with h|h
  · exact ⟨.offDiagonal,h.1⟩
  · exact ⟨.diagonal,h.1⟩

theorem plane_cell_test {g : Grid ℤ} (hg : g∈candidates)
    (p : WholeSquareSixShiftGlobal.Plane (cells hg)) :
    ∃ e : Tie, Test (canonical g) e ∧
      ∀ i j, g i j ^ 3 = WholeSquareTieTranslation.cell (canonical g) (translation (canonical g) e) i j := by
  obtain ⟨e,h⟩ := plane_cases hg p
  obtain ⟨gp,hs,m,_⟩ := canonical_shape hg
  exact ⟨e,(test_iff hs e).mpr ⟨g,hg,_,gp,m,h⟩,
    (primitive_scale hg gp m (translation_eq hs hg.1 gp m h).2).2⟩

theorem plane_span {g : Grid ℤ} (hg : g∈candidates) (p : WholeSquareSixShiftGlobal.Plane (cells hg)) :
    4*g 2 2^3 ≤ (normalizedSpan g)^3 ∧ 4*(gapGcd g)^3 < g 2 2^6 := by
  obtain ⟨e,h⟩ := plane_cases hg p
  obtain ⟨gp,hs,m,sm⟩ := canonical_shape hg
  have bound := height_of_span hs hg gp m h
  rw [sm] at bound
  refine ⟨bound,?_⟩
  have top := m 2 2
  have off : offset (canonical g) 2 2 = normalizedSpan g := by
    rw [←sm]; change (_+_)+(_+_)=_; unfold span; ring
  rw [off] at top
  have s : 0 ≤ normalizedSpan g := by
    rw [←sm]; have a := hs.1 0; have b := hs.1 1; have c := hs.1 2; have d := hs.1 3
    change 0 ≤ (canonical g).a+(canonical g).b+(canonical g).c+(canonical g).d
    change 0 < (canonical g).a at a
    change 0 < (canonical g).b at b
    change 0 < (canonical g).c at c
    change 0 < (canonical g).d at d
    omega
  have narrow : gapGcd g*normalizedSpan g < g 2 2^3 := by
    linarith only [top,pow_pos (hg.1.2.1 0 0) 3]
  have sp := pow_lt_pow_left₀ narrow (mul_nonneg gp.le s) (by decide : (3:ℕ)≠0)
  rw [mul_pow] at sp
  have b := (mul_le_mul_of_nonneg_left bound (pow_nonneg gp.le 3)).trans_lt sp
  exact (mul_lt_mul_iff_left₀ (pow_pos (hg.1.2.1 2 2) 3)).mp (by nlinarith only [b])

#print axioms canonical_shape
#print axioms plane_cases
#print axioms plane_cell_test
#print axioms plane_span
end OMA.SemiMagicCubes.WholeSquarePlaneCanonicalShape
