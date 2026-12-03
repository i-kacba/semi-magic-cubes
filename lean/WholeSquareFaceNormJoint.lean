import WholeSquareFaceNormCofactor

/-! Cancel the pivot root in each norm minor before taking the common
gcd over the nine complementary blocks. -/
namespace OMA.SemiMagicCubes.WholeSquareFaceNormJoint

open ResearchClaims WholeSquareCubicSlopeDet WholeSquareFaceNormCofactor
open WholeSquareUncreditedGapNorm (quad)

def normBlock (g : Grid ℤ) (i j : Fin 3) : ℤ :=
  faceNorm g (next i) (next j) * faceNorm g (next i) (prev j) *
    faceNorm g (prev i) (next j) * faceNorm g (prev i) (prev j)

def gapBlock (g : Grid ℤ) (i j : Fin 3) : ℤ :=
  vertical g (next i) * vertical g (prev i) *
    horizontal g (next j) * horizontal g (prev j)

def normMinor (g : Grid ℤ) (i j : Fin 3) : ℤ :=
  faceNorm g (next i) (prev j) * faceNorm g (prev i) (next j) -
    faceNorm g (next i) (next j) * faceNorm g (prev i) (prev j)

def omitted (g : Grid ℤ) (i j : Fin 3) : ℤ := vertical g i * horizontal g j

def weighted (g : Grid ℤ) (i j : Fin 3) : ℤ := omitted g i j * normBlock g i j

def dividedMinor (g : Grid ℤ) (i j : Fin 3) : ℤ := normMinor g i j / g i j

private theorem next_next (i : Fin 3) : next (next i) = prev i := by
  revert i
  decide

private theorem prev_next (i : Fin 3) : prev (next i) = i := by
  revert i
  decide

private theorem next_prev (i : Fin 3) : next (prev i) = i := by
  revert i
  decide

private theorem prev_prev (i : Fin 3) : prev (prev i) = next i := by
  revert i
  decide

/-- At the zero pivot each norm reduces to the square of the other
diagonal product. Those four squares form an outer product. -/
theorem pivot_dvd (g : Grid ℤ) (i j : Fin 3) : g i j ∣ normMinor g i j := by
  let a := g i j
  let b := g i (next j)
  let c := g i (prev j)
  let d := g (next i) j
  let h := g (prev i) j
  let x := g (next i) (next j)
  let y := g (next i) (prev j)
  let z := g (prev i) (next j)
  let w := g (prev i) (prev j)
  simp only [normMinor, faceNorm, diag, anti, next_next, prev_next, next_prev, prev_prev]
  change a ∣ quad (h*b) (z*a)*quad (c*d) (a*y) -
    quad (w*a) (h*c)*quad (a*x) (b*d)
  let B := b*d
  let C := c*d
  let P := b*h
  let Q := c*h
  let u := z*P+a*z^2
  let v := y*C+a*y^2
  let s := w*Q+a*w^2
  let t := x*B+a*x^2
  refine ⟨P^2*v+C^2*u+a*u*v-(Q^2*t+B^2*s+a*s*t),?_⟩
  dsimp [B,C,P,Q,u,v,s,t]
  unfold quad
  ring

theorem omitted_times_gapBlock (g : Grid ℤ) (i j : Fin 3) :
    omitted g i j * gapBlock g i j = SixGaps.gapProduct g := by
  have axis (k : Fin 3) (f : Fin 3 → ℤ) :
      f k * f (next k) * f (prev k) = f 0 * f 1 * f 2 := by
    rcases three_cases k with rfl | rfl | rfl <;> simp only [next_zero, next_one, next_two,
      prev_zero, prev_one, prev_two] <;> ring
  calc
    _ = (vertical g i * vertical g (next i) * vertical g (prev i)) *
        (horizontal g j * horizontal g (next j) * horizontal g (prev j)) := by
      unfold omitted gapBlock
      ring
    _ = _ := by
      rw [axis i, axis j]
      simp only [SixGaps.gapProduct, Fin.prod_univ_three, horizontal, vertical,
        next_zero, next_one, next_two, prev_zero, prev_one, prev_two]
      change
        ((g 2 0^3-g 1 0^3)*(g 0 0^3-g 2 0^3)*(g 1 0^3-g 0 0^3))*
        ((g 0 2^3-g 0 1^3)*(g 0 0^3-g 0 2^3)*(g 0 1^3-g 0 0^3)) =
        ((g 1 0^3-g 0 0^3)*(g 2 0^3-g 0 0^3)*(g 2 0^3-g 1 0^3))*
        ((g 0 1^3-g 0 0^3)*(g 0 2^3-g 0 0^3)*(g 0 2^3-g 0 1^3))
      ring

theorem cancelled {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    (Matrix.of g).det * weighted g i j = SixGaps.gapProduct g * dividedMinor g i j := by
  have h : (Matrix.of g).det * g i j * normBlock g i j =
      gapBlock g i j * normMinor g i j := coupled hg i j
  have e : dividedMinor g i j * g i j = normMinor g i j :=
    Int.ediv_mul_cancel (pivot_dvd g i j)
  have f : (Matrix.of g).det * normBlock g i j =
      gapBlock g i j * dividedMinor g i j := by
    apply mul_right_cancel₀ (hg.2.1 i j).ne'
    rw [←e] at h
    linear_combination h
  calc
    _ = omitted g i j * ((Matrix.of g).det * normBlock g i j) := by unfold weighted; ring
    _ = _ := by rw [f, ←mul_assoc, omitted_times_gapBlock]

def common (f : Grid ℤ) : ℤ :=
  (((Finset.univ : Finset (Fin 3 × Fin 3)).gcd (fun p => (f p.1 p.2).natAbs) : ℕ) : ℤ)

theorem common_dvd (f : Grid ℤ) (i j : Fin 3) : common f ∣ f i j := by
  apply Int.ofNat_dvd_left.mpr
  exact Finset.gcd_dvd (f := fun p : Fin 3 × Fin 3 => (f p.1 p.2).natAbs) (Finset.mem_univ (i,j))

private theorem common_scale {a : ℤ} (ha : 0 ≤ a) (f : Grid ℤ) :
    common (fun i j => a*f i j) = a*common f := by
  simp only [common, Int.natAbs_mul, Finset.gcd_mul_left, normalize_eq, Nat.cast_mul,
    Int.natAbs_of_nonneg ha]

def normCommon (g : Grid ℤ) : ℤ := common (weighted g)
def minorCommon (g : Grid ℤ) : ℤ := common (dividedMinor g)

theorem gap_joint {g : Grid ℤ} (hg : SortedRootGrid g) :
    (Matrix.of g).det * normCommon g = SixGaps.gapProduct g * minorCommon g := by
  rw [normCommon,minorCommon, ←common_scale (RootDeterminant.det_pos_int hg).le,
    ←common_scale (ResidualGapProduct.gapProduct_pos hg).le]
  congr 1
  funext i j
  exact cancelled hg i j

theorem normCommon_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < normCommon g := by
  have sc := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have v : vertical g 0 ≠ 0 := by
    change g 2 0^3-g 1 0^3 ≠ 0
    exact sub_ne_zero.mpr (ne_of_gt (sc (hg.2.2.2.1 0 (by decide : (1:Fin 3)<2))))
  have h : horizontal g 0 ≠ 0 := by
    change g 0 2^3-g 0 1^3 ≠ 0
    exact sub_ne_zero.mpr (ne_of_gt (sc (hg.2.2.1 0 (by decide : (1:Fin 3)<2))))
  have norm (i j : Fin 3) : 0 < faceNorm g i j := by
    have d : 0 < diag g i j := mul_pos (hg.2.1 _ _) (hg.2.1 _ _)
    have a : 0 < anti g i j := mul_pos (hg.2.1 _ _) (hg.2.1 _ _)
    unfold faceNorm quad
    positivity
  have w : weighted g 0 0 ≠ 0 := by
    unfold weighted omitted normBlock
    exact mul_ne_zero (mul_ne_zero v h)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (norm _ _).ne' (norm _ _).ne') (norm _ _).ne')
        (norm _ _).ne')
  have d : normCommon g ∣ weighted g 0 0 := common_dvd (weighted g) 0 0
  have p : 0 ≤ normCommon g := Int.natCast_nonneg _
  refine lt_of_le_of_ne p ?_
  intro e
  rw [←e] at d
  exact w (zero_dvd_iff.mp d)

theorem minorCommon_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < minorCommon g := by
  apply pos_of_mul_pos_right _ (ResidualGapProduct.gapProduct_pos hg).le
  rw [←gap_joint hg]
  exact mul_pos (RootDeterminant.det_pos_int hg) (normCommon_pos hg)

#print axioms WholeSquareFaceNormCofactor.coupled
#print axioms WholeSquareFaceNormCofactor.coupled_gcd
#print axioms pivot_dvd
#print axioms omitted_times_gapBlock
#print axioms cancelled
#print axioms gap_joint
#print axioms normCommon_pos
#print axioms minorCommon_pos

end OMA.SemiMagicCubes.WholeSquareFaceNormJoint
