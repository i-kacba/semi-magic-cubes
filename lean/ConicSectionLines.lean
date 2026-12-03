import Mathlib

/-!
# Real lines on the cubic surface `a³ + b³ = c³ + d³`

A real projective line in `P³` is given by four real binary linear forms
`a = xa σ + ya τ, …, d = xd σ + yd τ` of rank two (some `2 × 2` minor is nonzero). This file
classifies the real lines contained in the surface `a³ + b³ = c³ + d³`:

* `line_classification`: a rank-two quadruple lies on the surface if and only if
  `a = c, b = d` or `a = d, b = c` or `a = -b, c = -d` (as forms).

No form is assumed nonzero and no two forms are assumed nonproportional: zero and proportional
forms are covered by the statement (they are shown to be impossible or forced into the three
lines). The proof contracts the cubic identity `Σ ε ℓ⊗ℓ⊗ℓ = 0` with the forms themselves
(`contract`): each form is proportional to another one, and the cube identities on the kernel of a
form fix the proportionality constants through unique real cube roots.

* `no_rankTwo_line_through_positive`: such a line has no point where `a, b > 0`, `a ≠ c` and
  `a ≠ d`. This is the exclusion of rank-two intersections at a positive distinct point.
-/

namespace OMA.SemiMagicCubes.ConicSection

theorem cube_inj {x y : ℝ} (h : x ^ 3 = y ^ 3) : x = y := (Odd.pow_inj (by decide)).mp h

/-- The coefficient identities of `a³ + b³ = c³ + d³` for `a = xa σ + ya τ`, …. -/
def OnSurface (xa ya xb yb xc yc xd yd : ℝ) : Prop :=
  xa ^ 3 + xb ^ 3 = xc ^ 3 + xd ^ 3 ∧
    xa ^ 2 * ya + xb ^ 2 * yb = xc ^ 2 * yc + xd ^ 2 * yd ∧
    xa * ya ^ 2 + xb * yb ^ 2 = xc * yc ^ 2 + xd * yd ^ 2 ∧
    ya ^ 3 + yb ^ 3 = yc ^ 3 + yd ^ 3

/-- Every point of the parametrized line lies on the surface. -/
def LineOn (xa ya xb yb xc yc xd yd : ℝ) : Prop :=
  ∀ σ τ : ℝ, (xa * σ + ya * τ) ^ 3 + (xb * σ + yb * τ) ^ 3 =
    (xc * σ + yc * τ) ^ 3 + (xd * σ + yd * τ) ^ 3

/-- The three real lines `a = c, b = d`, `a = d, b = c`, `a = -b, c = -d`. -/
def ThreeLines (xa ya xb yb xc yc xd yd : ℝ) : Prop :=
  (xa = xc ∧ ya = yc ∧ xb = xd ∧ yb = yd) ∨ (xa = xd ∧ ya = yd ∧ xb = xc ∧ yb = yc) ∨
    (xa = -xb ∧ ya = -yb ∧ xc = -xd ∧ yc = -yd)

/-- Rank two: some two of the four forms are linearly independent. -/
def RankTwo (xa ya xb yb xc yc xd yd : ℝ) : Prop :=
  xa * yb - ya * xb ≠ 0 ∨ xa * yc - ya * xc ≠ 0 ∨ xa * yd - ya * xd ≠ 0 ∨
    xb * yc - yb * xc ≠ 0 ∨ xb * yd - yb * xd ≠ 0 ∨ xc * yd - yc * xd ≠ 0

variable {xa ya xb yb xc yc xd yd : ℝ}

theorem lineOn_iff_onSurface :
    LineOn xa ya xb yb xc yc xd yd ↔ OnSurface xa ya xb yb xc yc xd yd := by
  constructor
  · intro h
    have e10 := h 1 0
    have e01 := h 0 1
    have e11 := h 1 1
    have e1m := h 1 (-1)
    exact ⟨by linear_combination e10, by linear_combination (e11 - e1m - 2 * e01) / 6,
      by linear_combination (e11 + e1m - 2 * e10) / 6, by linear_combination e01⟩
  · rintro ⟨h3, h2, h1, h0⟩ σ τ
    linear_combination σ ^ 3 * h3 + 3 * σ ^ 2 * τ * h2 + 3 * σ * τ ^ 2 * h1 + τ ^ 3 * h0

/-- Contraction of `Σ ε ℓ ⊗ ℓ ⊗ ℓ = 0` with three covectors `(pₖ, qₖ)`. -/
theorem contract (h : OnSurface xa ya xb yb xc yc xd yd) (p₁ q₁ p₂ q₂ p₃ q₃ : ℝ) :
    (p₁ * ya - q₁ * xa) * (p₂ * ya - q₂ * xa) * (p₃ * ya - q₃ * xa) +
        (p₁ * yb - q₁ * xb) * (p₂ * yb - q₂ * xb) * (p₃ * yb - q₃ * xb) =
      (p₁ * yc - q₁ * xc) * (p₂ * yc - q₂ * xc) * (p₃ * yc - q₃ * xc) +
        (p₁ * yd - q₁ * xd) * (p₂ * yd - q₂ * xd) * (p₃ * yd - q₃ * xd) := by
  obtain ⟨h3, h2, h1, h0⟩ := h
  linear_combination (-(q₁ * q₂ * q₃)) * h3 + (p₁ * q₂ * q₃ + q₁ * p₂ * q₃ + q₁ * q₂ * p₃) * h2 -
    (q₁ * p₂ * p₃ + p₁ * q₂ * p₃ + p₁ * p₂ * q₃) * h1 + p₁ * p₂ * p₃ * h0

/-- A form proportional to two independent forms is zero. -/
theorem zero_of_par {xa ya xc yc wx wy : ℝ} (hac : xa * yc - ya * xc ≠ 0)
    (h1 : xa * wy - ya * wx = 0) (h2 : xc * wy - yc * wx = 0) : wx = 0 ∧ wy = 0 := by
  constructor
  · have : wx * (xa * yc - ya * xc) = 0 := by linear_combination xc * h1 - xa * h2
    exact (mul_eq_zero.mp this).resolve_right hac
  · have : wy * (xa * yc - ya * xc) = 0 := by linear_combination yc * h1 - ya * h2
    exact (mul_eq_zero.mp this).resolve_right hac

theorem onSurface_swap_cd (h : OnSurface xa ya xb yb xc yc xd yd) :
    OnSurface xa ya xb yb xd yd xc yc := by
  obtain ⟨h3, h2, h1, h0⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem onSurface_swap_ab (h : OnSurface xa ya xb yb xc yc xd yd) :
    OnSurface xb yb xa ya xc yc xd yd := by
  obtain ⟨h3, h2, h1, h0⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem onSurface_sides (h : OnSurface xa ya xb yb xc yc xd yd) :
    OnSurface xc yc xd yd xa ya xb yb := by
  obtain ⟨h3, h2, h1, h0⟩ := h
  exact ⟨h3.symm, h2.symm, h1.symm, h0.symm⟩

/-- Core case: `a` and `c` (one row form, one column form) independent. -/
theorem case_across (h : OnSurface xa ya xb yb xc yc xd yd) (hac : xa * yc - ya * xc ≠ 0) :
    ThreeLines xa ya xb yb xc yc xd yd := by
  have hca : xc * ya - yc * xa ≠ 0 := fun e => hac (by linear_combination -e)
  have ia : (xb * ya - yb * xa) * ((xc * ya - yc * xa) * (xd * ya - yd * xa)) = 0 := by
    linear_combination contract h xb yb xc yc xd yd
  have ic : (xa * yc - ya * xc) * ((xb * yc - yb * xc) * (xd * yc - yd * xc)) = 0 := by
    linear_combination -(contract h xa ya xb yb xd yd)
  have hA : xb * ya - yb * xa = 0 ∨ xd * ya - yd * xa = 0 := by
    rcases mul_eq_zero.mp ia with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ((mul_eq_zero.mp h1).resolve_left hca)
  have hC : xb * yc - yb * xc = 0 ∨ xd * yc - yd * xc = 0 :=
    mul_eq_zero.mp ((mul_eq_zero.mp ic).resolve_left hac)
  rcases hA with hba | hda <;> rcases hC with hbc | hdc
  · -- `b` is proportional to `a` and `c`: `b = 0`, impossible.
    exfalso
    obtain ⟨hxb, hyb⟩ := zero_of_par hac (wx := xb) (wy := yb) (by linear_combination -hba) (by linear_combination -hbc)
    subst hxb hyb
    have e1 : (xc * ya - yc * xa) ^ 2 * (xd * ya - yd * xa) = 0 := by
      linear_combination contract h xc yc xc yc xd yd
    have hda := (mul_eq_zero.mp e1).resolve_left (pow_ne_zero 2 hca)
    have e2 : (xa * yc - ya * xc) ^ 3 = 0 := by
      linear_combination -(contract h xa ya xa ya xa ya) + (xd * ya - yd * xa) ^ 2 * hda
    exact hac (pow_eq_zero_iff (by norm_num) |>.mp e2)
  · -- classes `{a, b}` and `{c, d}`: `a = -b`, `c = -d`.
    have e : (xc * yb - yc * xb) ^ 3 = (-(xc * ya - yc * xa)) ^ 3 := by
      linear_combination contract h xc yc xc yc xc yc - (xd * yc - yd * xc) ^ 2 * hdc
    have hcb := cube_inj e
    obtain ⟨h1, h2⟩ := zero_of_par hac (wx := xa + xb) (wy := ya + yb)
      (by linear_combination -hba) (by linear_combination hcb)
    have e' : (xa * yd - ya * xd) ^ 3 = (-(xa * yc - ya * xc)) ^ 3 := by
      linear_combination -(contract h xa ya xa ya xa ya) - (xb * ya - yb * xa) ^ 2 * hba
    have had := cube_inj e'
    obtain ⟨h3, h4⟩ := zero_of_par hac (wx := xc + xd) (wy := yc + yd)
      (by linear_combination had) (by linear_combination -hdc)
    exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)
  · -- classes `{a, d}` and `{b, c}`: `a = d`, `b = c`.
    have e : (xa * yb - ya * xb) ^ 3 = (xa * yc - ya * xc) ^ 3 := by
      linear_combination contract h xa ya xa ya xa ya - (xd * ya - yd * xa) ^ 2 * hda
    have hab := cube_inj e
    obtain ⟨h1, h2⟩ := zero_of_par hac (wx := xb - xc) (wy := yb - yc)
      (by linear_combination hab) (by linear_combination -hbc)
    have e2 : (xc * ya - yc * xa) ^ 3 = (xc * yd - yc * xd) ^ 3 := by
      linear_combination contract h xc yc xc yc xc yc + (xb * yc - yb * xc) ^ 2 * hbc
    have hcd := cube_inj e2
    obtain ⟨h3, h4⟩ := zero_of_par hac (wx := xa - xd) (wy := ya - yd)
      (by linear_combination hda) (by linear_combination hcd)
    exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
  · -- `d` is proportional to `a` and `c`: `d = 0`, impossible.
    exfalso
    obtain ⟨hxd, hyd⟩ := zero_of_par hac (wx := xd) (wy := yd) (by linear_combination -hda) (by linear_combination -hdc)
    subst hxd hyd
    have e1 : (xc * ya - yc * xa) ^ 2 * (xb * ya - yb * xa) = 0 := by
      linear_combination contract h xc yc xc yc xb yb
    have hba := (mul_eq_zero.mp e1).resolve_left (pow_ne_zero 2 hca)
    have e2 : (xa * yc - ya * xc) ^ 3 = 0 := by
      linear_combination -(contract h xa ya xa ya xa ya) - (xb * ya - yb * xa) ^ 2 * hba
    exact hac (pow_eq_zero_iff (by norm_num) |>.mp e2)

/-- Core case: the two row forms `a` and `b` independent. -/
theorem case_same (h : OnSurface xa ya xb yb xc yc xd yd) (hab : xa * yb - ya * xb ≠ 0) :
    ThreeLines xa ya xb yb xc yc xd yd := by
  have hba : xb * ya - yb * xa ≠ 0 := fun e => hab (by linear_combination -e)
  have ia : (xb * ya - yb * xa) * ((xc * ya - yc * xa) * (xd * ya - yd * xa)) = 0 := by
    linear_combination contract h xb yb xc yc xd yd
  have ib : (xa * yb - ya * xb) * ((xc * yb - yc * xb) * (xd * yb - yd * xb)) = 0 := by
    linear_combination contract h xa ya xc yc xd yd
  have hA : xc * ya - yc * xa = 0 ∨ xd * ya - yd * xa = 0 :=
    mul_eq_zero.mp ((mul_eq_zero.mp ia).resolve_left hba)
  have hB : xc * yb - yc * xb = 0 ∨ xd * yb - yd * xb = 0 :=
    mul_eq_zero.mp ((mul_eq_zero.mp ib).resolve_left hab)
  rcases hA with hca | hda <;> rcases hB with hcb | hdb
  · exfalso
    obtain ⟨hxc, hyc⟩ := zero_of_par hab (wx := xc) (wy := yc) (by linear_combination -hca) (by linear_combination -hcb)
    subst hxc hyc
    have e1 : (xb * ya - yb * xa) ^ 2 * (xd * ya - yd * xa) = 0 := by
      linear_combination contract h xb yb xb yb xd yd
    have hda := (mul_eq_zero.mp e1).resolve_left (pow_ne_zero 2 hba)
    have e2 : (xa * yb - ya * xb) ^ 3 = 0 := by
      linear_combination contract h xa ya xa ya xa ya - (xd * ya - yd * xa) ^ 2 * hda
    exact hab (pow_eq_zero_iff (by norm_num) |>.mp e2)
  · -- classes `{a, c}` and `{b, d}`: `a = c`, `b = d`.
    have e : (xa * yb - ya * xb) ^ 3 = (xa * yd - ya * xd) ^ 3 := by
      linear_combination contract h xa ya xa ya xa ya - (xc * ya - yc * xa) ^ 2 * hca
    have h1 := cube_inj e
    obtain ⟨h2, h3⟩ := zero_of_par hab (wx := xb - xd) (wy := yb - yd)
      (by linear_combination h1) (by linear_combination hdb)
    have e2 : (xb * ya - yb * xa) ^ 3 = (xb * yc - yb * xc) ^ 3 := by
      linear_combination contract h xb yb xb yb xb yb - (xd * yb - yd * xb) ^ 2 * hdb
    have h4 := cube_inj e2
    obtain ⟨h5, h6⟩ := zero_of_par hab (wx := xa - xc) (wy := ya - yc)
      (by linear_combination hca) (by linear_combination h4)
    exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- classes `{a, d}` and `{b, c}`: `a = d`, `b = c`.
    have e : (xa * yb - ya * xb) ^ 3 = (xa * yc - ya * xc) ^ 3 := by
      linear_combination contract h xa ya xa ya xa ya - (xd * ya - yd * xa) ^ 2 * hda
    have h1 := cube_inj e
    obtain ⟨h2, h3⟩ := zero_of_par hab (wx := xb - xc) (wy := yb - yc)
      (by linear_combination h1) (by linear_combination hcb)
    have e2 : (xb * ya - yb * xa) ^ 3 = (xb * yd - yb * xd) ^ 3 := by
      linear_combination contract h xb yb xb yb xb yb - (xc * yb - yc * xb) ^ 2 * hcb
    have h4 := cube_inj e2
    obtain ⟨h5, h6⟩ := zero_of_par hab (wx := xa - xd) (wy := ya - yd)
      (by linear_combination hda) (by linear_combination h4)
    exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
  · exfalso
    obtain ⟨hxd, hyd⟩ := zero_of_par hab (wx := xd) (wy := yd) (by linear_combination -hda) (by linear_combination -hdb)
    subst hxd hyd
    have e1 : (xb * ya - yb * xa) ^ 2 * (xc * ya - yc * xa) = 0 := by
      linear_combination contract h xb yb xb yb xc yc
    have hca := (mul_eq_zero.mp e1).resolve_left (pow_ne_zero 2 hba)
    have e2 : (xa * yb - ya * xb) ^ 3 = 0 := by
      linear_combination contract h xa ya xa ya xa ya - (xc * ya - yc * xa) ^ 2 * hca
    exact hab (pow_eq_zero_iff (by norm_num) |>.mp e2)

/-- Every rank-two quadruple on the surface is one of the three lines. -/
theorem threeLines_of_onSurface (h : OnSurface xa ya xb yb xc yc xd yd)
    (hr : RankTwo xa ya xb yb xc yc xd yd) : ThreeLines xa ya xb yb xc yc xd yd := by
  rcases hr with hr | hr | hr | hr | hr | hr
  · exact case_same h hr
  · exact case_across h hr
  · rcases case_across (onSurface_swap_cd h) hr with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)
    · exact Or.inl ⟨h1, h2, h3, h4⟩
    · exact Or.inr (Or.inr ⟨h1, h2, by linarith, by linarith⟩)
  · rcases case_across (onSurface_swap_ab h) hr with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h3, h4, h1, h2⟩)
    · exact Or.inl ⟨h3, h4, h1, h2⟩
    · exact Or.inr (Or.inr ⟨by linarith, by linarith, h3, h4⟩)
  · rcases case_across (onSurface_swap_ab (onSurface_swap_cd h)) hr with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h3, h4, h1, h2⟩
    · exact Or.inr (Or.inl ⟨h3, h4, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)
  · rcases case_same (onSurface_sides h) hr with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
    · exact Or.inr (Or.inl ⟨h3.symm, h4.symm, h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨h3, h4, h1, h2⟩)

/-- **Classification of the real lines on `a³ + b³ = c³ + d³`.** A rank-two quadruple of real
binary linear forms parametrizes a line in the surface if and only if it is one of the three
real lines `a = c, b = d`, `a = d, b = c`, `a = -b, c = -d`. -/
theorem line_classification (hr : RankTwo xa ya xb yb xc yc xd yd) :
    LineOn xa ya xb yb xc yc xd yd ↔ ThreeLines xa ya xb yb xc yc xd yd := by
  rw [lineOn_iff_onSurface]
  refine ⟨fun h => threeLines_of_onSurface h hr, ?_⟩
  rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;>
    exact ⟨by ring, by ring, by ring, by ring⟩

/-- No rank-two line in the surface passes through a point with `a, b > 0`, `a ≠ c`, `a ≠ d`. -/
theorem no_rankTwo_line_through_positive (hr : RankTwo xa ya xb yb xc yc xd yd)
    (h : LineOn xa ya xb yb xc yc xd yd) {σ τ : ℝ} (ha : 0 < xa * σ + ya * τ)
    (hb : 0 < xb * σ + yb * τ) (hac : xa * σ + ya * τ ≠ xc * σ + yc * τ)
    (had : xa * σ + ya * τ ≠ xd * σ + yd * τ) : False := by
  rcases (line_classification hr).mp h with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩
  · exact hac (by rw [h1, h2])
  · exact had (by rw [h1, h2])
  · rw [h1, h2] at ha
    linarith

end OMA.SemiMagicCubes.ConicSection

#print axioms OMA.SemiMagicCubes.ConicSection.lineOn_iff_onSurface
#print axioms OMA.SemiMagicCubes.ConicSection.threeLines_of_onSurface
#print axioms OMA.SemiMagicCubes.ConicSection.line_classification
#print axioms OMA.SemiMagicCubes.ConicSection.no_rankTwo_line_through_positive
