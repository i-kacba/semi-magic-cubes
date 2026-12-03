import WholeSquareRamifiedNumeratorEdges

/-! A collision forced by two normalized nonunit columns. -/
namespace OMA.SemiMagicCubes.WholeSquareRamifiedNumerator

open ResearchClaims WholeSquareRamifiedCofactor WholeSquareRamifiedNonunits

local notation "v" => padicValInt 3

/-- Two columns whose entries have common root depth at least `m`,
with transverse cube depth exactly `3*m`, force a deeper axial pair. -/
theorem normalized_collision {g : Grid ℤ} (hg : SortedRootGrid g) {a b : Fin 3} {m : ℕ}
    (ab : a<b) (ad : ∀ i, m≤v (g i a)) (bd : ∀ i, m≤v (g i b))
    (transverse : v (g 0 b^3-g 0 a^3)=3*m) :
    ∃ r : Fin 3, 3*m<v (SixGaps.gap g r) := by
  let A (i : Fin 3) := g i a/3^m
  let B (i : Fin 3) := g i b/3^m
  have ae (i : Fin 3) : g i a=(3:ℤ)^m*A i := (Int.mul_ediv_cancel' (depth_dvd (ad i))).symm
  have be (i : Fin 3) : g i b=(3:ℤ)^m*B i := (Int.mul_ediv_cancel' (depth_dvd (bd i))).symm
  have scaling : ((3:ℤ)^m)^3=(3:ℤ)^(3*m) := by rw [←pow_mul,Nat.mul_comm]
  have ac (i : Fin 3) : g i a^3=(3:ℤ)^(3*m)*(A i)^3 := by rw [ae i,mul_pow,scaling]
  have bc (i : Fin 3) : g i b^3=(3:ℤ)^(3*m)*(B i)^3 := by rw [be i,mul_pow,scaling]
  have e (i : Fin 3) : g i b^3-g i a^3=(3:ℤ)^(3*m)*((B i)^3-(A i)^3) := by
    rw [ac i,bc i,mul_sub]
  have E (i : Fin 3) : (B i)^3-(A i)^3=(B 0)^3-(A 0)^3 := by
    apply mul_left_cancel₀ (pow_ne_zero (3*m) (by decide : (3:ℤ)≠0))
    rw [←e i,←e 0]
    linarith only [AxialSearch.rectangle hg 0 i a b]
  have digit_shift (i : Fin 3) : digit (B i)-digit (A i)=digit (B 0)-digit (A 0) := by
    have a₀ := cube_digit (A 0)
    have b₀ := cube_digit (B 0)
    have ai := cube_digit (A i)
    have bi := cube_digit (B i)
    have x := digit_bound (A 0)
    have y := digit_bound (B 0)
    have z := digit_bound (A i)
    have w := digit_bound (B i)
    have eq := E i
    omega
  have z0 : g 0 b^3-g 0 a^3≠0 := by
    exact sub_ne_zero.mpr ((Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) (hg.2.2.1 0 ab)).ne'
  have shift_nonzero : digit (B 0)≠digit (A 0) := by
    intro eq
    have d : (3:ℤ)∣(B 0)^3-(A 0)^3 := by
      have a := cube_digit (A 0)
      have b := cube_digit (B 0)
      omega
    have p := mul_dvd_mul (dvd_refl ((3:ℤ)^(3*m))) d
    rw [←e 0,←pow_succ] at p
    have h := depth_le z0 p
    omega
  have pair : ∃ r : Fin 3, digit (A (indexPair r).1)=digit (A (indexPair r).2) := by
    by_contra! h
    have a := h 0
    have b := h 1
    have c := h 2
    change digit (A 0)≠digit (A 1) at a
    change digit (A 0)≠digit (A 2) at b
    change digit (A 1)≠digit (A 2) at c
    have a₀ := digit_bound (A 0)
    have a₁ := digit_bound (A 1)
    have a₂ := digit_bound (A 2)
    have b₀ := digit_bound (B 0)
    have b₁ := digit_bound (B 1)
    have b₂ := digit_bound (B 2)
    have h₁ := digit_shift 1
    have h₂ := digit_shift 2
    omega
  obtain ⟨r,h⟩ := pair
  refine ⟨r,?_⟩
  let i := (indexPair r).1
  let j := (indexPair r).2
  have d : (3:ℤ)^2∣(A j)^3-(A i)^3 := by
    have x := cube_digit (A i)
    have y := cube_digit (A j)
    change digit (A i)=digit (A j) at h
    norm_num
    omega
  have eq : SixGaps.gap g r=(3:ℤ)^(3*m)*((A j)^3-(A i)^3) := by
    rw [gap_at hg r a]
    change g j a^3-g i a^3=_
    rw [ac j,ac i,mul_sub]
  have p := mul_dvd_mul (dvd_refl ((3:ℤ)^(3*m))) d
  rw [←eq,←pow_add] at p
  have nz := (ResidualGapProduct.gap_pos hg r).1.ne'
  have h := depth_le nz p
  omega

#print axioms normalized_collision

end OMA.SemiMagicCubes.WholeSquareRamifiedNumerator
