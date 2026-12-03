import WholeSquareRamifiedNumerator

/-! The exact numerator after omitting one cubic gap. -/
namespace OMA.SemiMagicCubes.WholeSquareOmittedGapNumerator

open ResearchClaims WholeSquareQuarticNumerator WholeSquareRamifiedCofactor
open WholeSquareGapRemainder (remainder complementary_dvd)
open WholeSquarePrimitiveFiniteness (Axial)
open scoped BigOperators

theorem remainder_dvd {a b k : ℤ} (ap : 0<a) :
    remainder a b ∣ k ↔ a ∣ b*k := by
  constructor
  · intro h
    have v := mul_dvd_mul (Int.gcd_dvd_right a b) h
    rwa [mul_comm (Int.gcd a b : ℤ) (remainder a b),
      remainder,Int.ediv_mul_cancel (Int.gcd_dvd_left a b)] at v
  · exact complementary_dvd ap

theorem remainder_pos {a b : ℤ} (ap : 0<a) : 0<remainder a b := by
  have f : remainder a b*(Int.gcd a b:ℤ)=a := Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
  exact pos_of_mul_pos_left (f.symm ▸ ap) (Int.natCast_nonneg _)

theorem same_remainder {a b c d : ℤ} (ap : 0<a) (cp : 0<c) (eq : a*d=c*b)
    (bn : b≠0) (dn : d≠0) :
    remainder a b=remainder c d := by
  have test (k : ℤ) : remainder a b∣k ↔ remainder c d∣k := by
    rw [remainder_dvd ap,remainder_dvd cp]
    calc
      a ∣ b*k ↔ d*a ∣ d*(b*k) := (mul_dvd_mul_iff_left dn).symm
      _ ↔ b*c ∣ b*(d*k) := by
        rw [mul_comm d a,eq,mul_comm c b]
        ring_nf
      _ ↔ c ∣ d*k := mul_dvd_mul_iff_left bn
  exact le_antisymm (Int.le_of_dvd (remainder_pos cp) ((test _).mpr dvd_rfl))
    (Int.le_of_dvd (remainder_pos ap) ((test _).mp dvd_rfl))

theorem omit_factor {a b h : ℤ} (ap : 0<a) (hp : 0<h) (hd : h∣a) :
    remainder (remainder (a^2) b) (h^2)=remainder ((a/h)^2) b := by
  let d := a/h
  have e : h*d=a := Int.mul_ediv_cancel' hd
  have dp : 0<d := pos_of_mul_pos_right (e.symm ▸ ap) hp.le
  have n := remainder_pos (b:=b) (pow_pos ap 2)
  have test (k : ℤ) : remainder (remainder (a^2) b) (h^2)∣k ↔ remainder (d^2) b∣k := by
    rw [remainder_dvd n,remainder_dvd (pow_pos dp 2),remainder_dvd (pow_pos ap 2),←e,mul_pow]
    rw [show b*(h^2*k)=h^2*(b*k) by ring]
    exact mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne')
  exact le_antisymm (Int.le_of_dvd (remainder_pos (pow_pos dp 2)) ((test _).mpr dvd_rfl))
    (Int.le_of_dvd (remainder_pos n) ((test _).mp dvd_rfl))

def omitted (g : Grid ℤ) (H : ℤ) : ℤ :=
  remainder ((SixGaps.gapProduct g / H)^2) (weight g)

theorem gap_data {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ} (ax : Axial g H) :
    0<H ∧ H≤g 2 2^3 ∧ H∣SixGaps.gapProduct g := by
  have basic {f : Grid ℤ} (hf : SortedRootGrid f) {i j : Fin 3} (ij : i<j) :
      let h := f j 0^3-f i 0^3
      0<h ∧ h≤f 2 2^3 ∧ h∣SixGaps.gapProduct f := by
    let c := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
    have high := ((hf.2.2.1 j).monotone (show (0:Fin 3)≤2 by decide)).trans
      ((hf.2.2.2.1 2).monotone (show j≤2 by omega))
    have pair : ∀ i j : Fin 3, i<j → ∃ r : Fin 3, indexPair r=(i,j) := by decide
    obtain ⟨r,hr⟩ := pair i j ij
    have e : SixGaps.gap f r=f j 0^3-f i 0^3 := by simp [SixGaps.gap,hr]
    refine ⟨sub_pos.mpr (c (hf.2.2.2.1 0 ij)),?_,?_⟩
    · have h := c.monotone high
      have p := pow_pos (hf.2.1 i 0) 3
      omega
    · rw [←e]
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ r)) _
  obtain ⟨i,j,ij,rfl|rfl⟩ := ax
  · have e := basic (f:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) ij
    rw [show SixGaps.gapProduct (SixGaps.transpose g)=SixGaps.gapProduct g from mul_comm _ _] at e
    exact e
  · exact basic hg ij

/-- This is an equality of reduced numerators for every one of the six gaps. -/
theorem exact_omitted {g : Grid ℤ} (hg : SortedRootGrid g) {H : ℤ} (ax : Axial g H) :
    remainder (numerator g 1) (H^2)=omitted g H := by
  obtain ⟨hp,_,hd⟩ := gap_data hg ax
  simpa only [numerator,one_mul,omitted] using
    omit_factor (b:=weight g) (ResidualGapProduct.gapProduct_pos hg) hp hd

theorem axial_gap {g : Grid ℤ} (r : Fin 3) : Axial g (SixGaps.gap g r) :=
  ⟨(indexPair r).1,(indexPair r).2,ordered r,Or.inr rfl⟩

theorem axial_transpose {g : Grid ℤ} {H : ℤ} (h : Axial (SixGaps.transpose g) H) : Axial g H := by
  obtain ⟨i,j,ij,p|p⟩ := h
  · exact ⟨i,j,ij,Or.inr p⟩
  · exact ⟨i,j,ij,Or.inl p⟩

#print axioms remainder_dvd
#print axioms same_remainder
#print axioms omit_factor
#print axioms gap_data
#print axioms exact_omitted

end OMA.SemiMagicCubes.WholeSquareOmittedGapNumerator
