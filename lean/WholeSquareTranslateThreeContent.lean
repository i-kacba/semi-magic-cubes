import WholeSquareTranslateThree

/-! Exact common contents for the three translated resultants and
the nine two-by-two minors of the root evaluations. -/
namespace OMA.SemiMagicCubes.WholeSquareTranslateThree

open ResearchClaims WholeSquareCubicSlopeDet WholeSquareTranslateSubresultant

def common (f : Fin 3 → ℤ) : ℕ := Finset.univ.gcd (fun i => (f i).natAbs)

private theorem common_scale (a : ℤ) (f : Fin 3 → ℤ) :
    common (fun i => a*f i)=a.natAbs*common f := by
  simp only [common,Int.natAbs_mul,Finset.gcd_mul_left,normalize_eq]

def rowPairs (g : Grid ℤ) (i : Fin 3) : ℤ := pairCert g (next i) (prev i)
def colGaps (g : Grid ℤ) (j : Fin 3) : ℤ := g 0 (prev j)^3-g 0 (next j)^3

def minorContent (g : Grid ℤ) : ℕ :=
  Finset.univ.gcd fun i => common (fun j => evaluatedMinor g (next i) (prev i) (next j) (prev j))

/-- The extra factor from evaluating the three certificates at all three
vertical lines is precisely the gcd of the three transverse gaps. -/
theorem minor_content {g : Grid ℤ} (h : Additive g) :
    minorContent g=8*common (colGaps g)*common (rowPairs g) := by
  have move (i : Fin 3) : common
      (fun j => evaluatedMinor g (next i) (prev i) (next j) (prev j)) =
        (8*common (colGaps g))*(rowPairs g i).natAbs := by
    have e : (fun j => evaluatedMinor g (next i) (prev i) (next j) (prev j)) =
        fun j => (8*rowPairs g i)*colGaps g j := by
      funext j
      rw [minor_factors h]
      unfold rowPairs colGaps
      ring
    rw [e,common_scale,Int.natAbs_mul]
    norm_num
    ring
  unfold minorContent
  simp_rw [move]
  simp only [Finset.gcd_mul_left,normalize_eq,common]

private theorem off_residue (H K L : ℤ) :
    L^2 ∣ offDiagonal H K L+(H*K*(K-H))^2 := by
  refine ⟨L^4-L^2*(H^2+K^2+(K-H)^2)+
    (H^2*K^2+H^2*(K-H)^2+K^2*(K-H)^2),?_⟩
  unfold offDiagonal
  ring

private theorem three_congr_gcd {a b c d t : ℤ}
    (hb : a∣b+t) (hc : a∣c+t) (hd : a∣d+t) :
    Int.gcd a (Int.gcd (Int.gcd b c : ℤ) d : ℤ)=Int.gcd a t := by
  let G : ℤ := Int.gcd (Int.gcd b c : ℤ) d
  change Int.gcd a G=Int.gcd a t
  apply Nat.dvd_antisymm
  · have w : (Int.gcd a G:ℤ)∣b :=
      (Int.gcd_dvd_right _ _).trans ((Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _))
    have z := (Int.gcd_dvd_left a G).trans hb
    have u : (Int.gcd a G:ℤ)∣(Int.gcd a t:ℤ) :=
      Int.dvd_coe_gcd (Int.gcd_dvd_left _ _) (by simpa only [add_sub_cancel_left] using dvd_sub z w)
    exact_mod_cast u
  · have a₀ := Int.gcd_dvd_left a t
    have t₀ := Int.gcd_dvd_right a t
    have v (x : ℤ) (q : a∣x+t) : (Int.gcd a t:ℤ)∣x := by
      simpa only [add_sub_cancel_right] using dvd_sub (a₀.trans q) t₀
    have u : (Int.gcd a t:ℤ)∣(Int.gcd a G:ℤ) :=
      Int.dvd_coe_gcd a₀ (Int.dvd_coe_gcd (Int.dvd_coe_gcd (v _ hb) (v _ hc)) (v _ hd))
    exact_mod_cast u

/-- After removal of the three matched factors in each resultant,
joint cancellation at the common square depth sees only the common
horizontal cube-value discriminant. -/
theorem three_resultant_overlap (H K U V : ℤ) :
    let a : ℤ := (Int.gcd U V : ℤ)^2
    Int.gcd a
        (Int.gcd (Int.gcd (offDiagonal H K U) (offDiagonal H K V) : ℤ)
          (offDiagonal H K (U+V)) : ℤ) =
      Int.gcd a ((H*K*(K-H))^2) := by
  dsimp only
  have u : (Int.gcd U V:ℤ)∣U := Int.gcd_dvd_left _ _
  have v : (Int.gcd U V:ℤ)∣V := Int.gcd_dvd_right _ _
  exact three_congr_gcd
    ((pow_dvd_pow_of_dvd u 2).trans (off_residue H K U))
    ((pow_dvd_pow_of_dvd v 2).trans (off_residue H K V))
    ((pow_dvd_pow_of_dvd (dvd_add u v) 2).trans (off_residue H K (U+V)))

theorem grid_resultant_overlap (g : Grid ℤ) :
    let H := g 0 1^3-g 0 0^3
    let K := g 0 2^3-g 0 0^3
    let U := g 1 0^3-g 0 0^3
    let V := g 2 0^3-g 1 0^3
    let a : ℤ := (Int.gcd U V : ℤ)^2
    Int.gcd a
        (Int.gcd (Int.gcd (offDiagonal H K U) (offDiagonal H K V) : ℤ)
          (offDiagonal H K (g 2 0^3-g 0 0^3)) : ℤ) =
      Int.gcd a ((H*K*(K-H))^2) := by
  dsimp only
  rw [show g 2 0^3-g 0 0^3=(g 1 0^3-g 0 0^3)+(g 2 0^3-g 1 0^3) by ring]
  exact three_resultant_overlap _ _ _ _

/-- The factor left by cancelling the common root from the row and
column derivative remainders has degree five in the roots. -/
def crossed {R : Type} [CommRing R] (g : Grid R) (i j : Fin 3) : R :=
  rowLead (g i)*rowTail (SixGaps.transpose g j)-
    rowLead (SixGaps.transpose g j)*rowTail (g i)

theorem crossed_cubes {R : Type} [CommRing R] (g : Grid R) (i j : Fin 3) :
    weight g i*evaluate (SixGaps.transpose g) j i -
      weight (SixGaps.transpose g) j*evaluate g i j =
      crossed g i j * WholeSquareUncreditedGapNorm.quad
        (rowLead (g i)*rowTail (SixGaps.transpose g j))
        (rowLead (SixGaps.transpose g j)*rowTail (g i)) := by
  let h := SixGaps.transpose g
  let a := rowLead (g i)
  let b := rowTail (g i)
  let c := rowLead (h j)
  let d := rowTail (h j)
  let x := g i j
  change a^3*(d^3-8*c^3*x^3)-c^3*(b^3-8*a^3*x^3)=
    (a*d-c*b)*WholeSquareUncreditedGapNorm.quad (a*d) (c*b)
  unfold WholeSquareUncreditedGapNorm.quad
  ring

#print axioms WholeSquareTranslateSubresultant.cube_resultant
#print axioms WholeSquareTranslateSubresultant.offDiagonal_gcd
#print axioms minor_content
#print axioms three_resultant_overlap
#print axioms grid_resultant_overlap
#print axioms crossed_cubes

end OMA.SemiMagicCubes.WholeSquareTranslateThree
