import WholeSquareCubicSlopeGrid

/-! The second compound of the root matrix couples the Eisenstein
norms of four faces. The four gap factors are shared across the axes. -/
namespace OMA.SemiMagicCubes.WholeSquareFaceNormCofactor

open ResearchClaims WholeSquareCubicSlopeDet WholeSquareUncreditedGapNorm

def diag {R : Type} [Ring R] (g : Grid R) (i j : Fin 3) : R :=
  g (next i) (next j) * g (prev i) (prev j)

def anti {R : Type} [Ring R] (g : Grid R) (i j : Fin 3) : R :=
  g (next i) (prev j) * g (prev i) (next j)

def cof {R : Type} [Ring R] (g : Grid R) (i j : Fin 3) : R :=
  diag g i j - anti g i j

def faceNorm {R : Type} [Ring R] (g : Grid R) (i j : Fin 3) : R :=
  quad (diag g i j) (anti g i j)

def vertical (g : Grid ℤ) (i : Fin 3) : ℤ := g (prev i) 0^3-g (next i) 0^3
def horizontal (g : Grid ℤ) (j : Fin 3) : ℤ := vertical (SixGaps.transpose g) j

theorem cof_cof {R : Type} [CommRing R] (g : Grid R) (i j : Fin 3) :
    cof (cof g) i j = (Matrix.of g).det * g i j := by
  rw [Matrix.det_fin_three]
  rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
    simp only [cof, diag, anti, next_zero, next_one, next_two, prev_zero, prev_one, prev_two,
      Matrix.of_apply] <;> ring

theorem cof_norm {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    cof g i j * faceNorm g i j = -(vertical g i * horizontal g j) := by
  let a := g (next i) (next j)
  let b := g (next i) (prev j)
  let c := g (prev i) (next j)
  let d := g (prev i) (prev j)
  have e : a^3+d^3=b^3+c^3 := by
    dsimp [a,b,c,d]
    linarith only [AxialSearch.rectangle hg (next i) (prev i) (next j) (prev j)]
  have v : c^3-a^3=vertical g i := by
    dsimp [a,c,vertical]
    linarith only [AxialSearch.rectangle hg (prev i) (next i) (next j) 0]
  have h : b^3-a^3=horizontal g j := by
    dsimp [a,b,horizontal,vertical,SixGaps.transpose]
    linarith only [AxialSearch.rectangle hg (next i) 0 (prev j) (next j)]
  calc
    _ = (a*d)^3-(b*c)^3 := by change (a*d-b*c)*quad (a*d) (b*c)=_; unfold quad; ring
    _ = -((c^3-a^3)*(b^3-a^3)) := by linear_combination a^3*e
    _ = _ := by rw [v,h]

/-- At each cell, four complementary face norms couple to that root
and the determinant. All signs use the same cyclic cofactor convention. -/
theorem coupled {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    let n00 := faceNorm g (next i) (next j)
    let n01 := faceNorm g (next i) (prev j)
    let n10 := faceNorm g (prev i) (next j)
    let n11 := faceNorm g (prev i) (prev j)
    ((Matrix.of g).det * g i j)*(n00*n01*n10*n11) =
      (vertical g (next i)*vertical g (prev i)*horizontal g (next j)*horizontal g (prev j))*
        (n01*n10-n00*n11) := by
  dsimp only
  rw [←cof_cof]
  let a := next i
  let b := prev i
  let c := next j
  let d := prev j
  let n₀₀ := faceNorm g a c
  let n₀₁ := faceNorm g a d
  let n₁₀ := faceNorm g b c
  let n₁₁ := faceNorm g b d
  change (cof g a c*cof g b d-cof g a d*cof g b c)*(n₀₀*n₀₁*n₁₀*n₁₁)=_
  calc
    _ = (cof g a c*n₀₀)*(cof g b d*n₁₁)*(n₀₁*n₁₀) -
        (cof g a d*n₀₁)*(cof g b c*n₁₀)*(n₀₀*n₁₁) := by ring
    _ = _ := by
      change ((cof g a c*faceNorm g a c)*(cof g b d*faceNorm g b d)*(n₀₁*n₁₀) -
        (cof g a d*faceNorm g a d)*(cof g b c*faceNorm g b c)*(n₀₀*n₁₁)) =
        (vertical g a*vertical g b*horizontal g c*horizontal g d)*(n₀₁*n₁₀-n₀₀*n₁₁)
      rw [cof_norm hg a c,cof_norm hg b d,cof_norm hg a d,cof_norm hg b c]
      ring

/-- The common content of the nine normalized norm minors is exactly
the root determinant when the roots are primitive. -/
theorem coupled_gcd {g : Grid ℤ} (prim : PrimitiveRoots.Primitive g) :
    (Finset.univ : Finset (Fin 3 × Fin 3)).gcd
      (fun p => (cof (cof g) p.1 p.2).natAbs) = (Matrix.of g).det.natAbs := by
  have roots : (Finset.univ : Finset (Fin 3 × Fin 3)).gcd
      (fun p => (g p.1 p.2).natAbs) = 1 := by
    by_contra bad
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd bad
    apply prim p hp
    intro i j
    exact Int.ofNat_dvd_left.mpr (d.trans (Finset.gcd_dvd
      (f := fun q : Fin 3 × Fin 3 => (g q.1 q.2).natAbs) (Finset.mem_univ (i,j))))
  simp_rw [cof_cof,Int.natAbs_mul]
  rw [Finset.gcd_mul_left,roots,mul_one]
  simp

#print axioms cof_cof
#print axioms cof_norm
#print axioms coupled
#print axioms coupled_gcd

end OMA.SemiMagicCubes.WholeSquareFaceNormCofactor
