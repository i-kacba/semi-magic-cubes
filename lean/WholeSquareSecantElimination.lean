import WholeSquareSecantClosure

/-! Eliminate the common translation in the affine chart of sorted
primitive offset tables. Two equations are linear after subtraction. -/
namespace OMA.SemiMagicCubes.WholeSquareSecantElimination

open ResearchClaims PrimitiveRoots WholeSquareMixedDistortion WholeSquareSecantClosure

def translated (h : Grid ℤ) (a s : ℤ) : Grid ℤ := fun i j => a+s*h i j

def cleared (h : Grid ℤ) (i j : Fin 2) : ℤ :=
  3*mixed h i j*(diagNum h)^2 +
    3*moment h 2 i j*diagNum h*diagDen h + moment h 3 i j*(diagDen h)^2

def linearResidual (h : Grid ℤ) (i j : Fin 2) : ℤ :=
  3*(mixed h 0 0*moment h 2 i j-mixed h i j*moment h 2 0 0)*diagNum h +
    (mixed h 0 0*moment h 3 i j-mixed h i j*moment h 3 0 0)*diagDen h

/-- The positive affine chart and three homogeneous equations. -/
def PositiveChart (h : Grid ℤ) : Prop :=
  0 < diagDen h ∧ 0 < diagNum h ∧ 0 < mixed h 0 0 ∧
    cleared h 0 0=0 ∧ linearResidual h 0 1=0 ∧ linearResidual h 1 0=0

theorem mixed_scale (h : Grid ℤ) (s : ℤ) (i j : Fin 2) :
    mixed (fun r t => s*h r t) i j=s*mixed h i j := by
  unfold mixed
  ring

theorem moment_scale (h : Grid ℤ) (s : ℤ) (k : ℕ) (i j : Fin 2) :
    moment (fun r t => s*h r t) k i j=s^k*moment h k i j := by
  unfold moment
  simp only [mul_pow,mixed_scale]

theorem den_scale (h : Grid ℤ) (s : ℤ) :
    diagDen (fun i j => s*h i j)=s^3*diagDen h := by
  simp only [diagDen,mixed_scale,moment_scale]
  ring

theorem num_scale (h : Grid ℤ) (s : ℤ) :
    diagNum (fun i j => s*h i j)=s^4*diagNum h := by
  simp only [diagNum,mixed_scale,moment_scale]
  ring

theorem cleared_scale (h : Grid ℤ) (s : ℤ) (i j : Fin 2) :
    cleared (fun r t => s*h r t) i j=s^9*cleared h i j := by
  simp only [cleared,mixed_scale,moment_scale,den_scale,num_scale]
  ring

theorem linear_scale (h : Grid ℤ) (s : ℤ) (i j : Fin 2) :
    linearResidual (fun r t => s*h r t) i j=s^7*linearResidual h i j := by
  simp only [linearResidual,mixed_scale,moment_scale,den_scale,num_scale]
  ring

theorem eliminated_difference (h : Grid ℤ) (i j : Fin 2) :
    mixed h 0 0*cleared h i j-mixed h i j*cleared h 0 0 =
      diagDen h*linearResidual h i j := by
  unfold cleared linearResidual
  ring

theorem all_cleared_iff {h : Grid ℤ} (den : diagDen h≠0) (m : mixed h 0 0≠0) :
    (∀ i j, cleared h i j=0) ↔
      cleared h 0 0=0 ∧ linearResidual h 0 1=0 ∧ linearResidual h 1 0=0 := by
  constructor
  · intro h0
    have res (i j : Fin 2) : linearResidual h i j=0 := by
      have e := eliminated_difference h i j
      rw [h0 i j,h0 0 0,mul_zero,mul_zero,sub_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_left den
    exact ⟨h0 0 0,res 0 1,res 1 0⟩
  · rintro ⟨h0,h₁,h₂⟩ i j
    have r (i j : Fin 2) (z : linearResidual h i j=0) : cleared h i j=0 := by
      have e := eliminated_difference h i j
      rw [h0,z,mul_zero,mul_zero,sub_zero] at e
      exact (mul_eq_zero.mp e).resolve_left m
    fin_cases i <;> fin_cases j
    · exact h0
    · exact r 0 1 h₁
    · exact r 1 0 h₂
    · apply r 1 1
      unfold linearResidual diagNum diagDen
      ring

theorem mixed_translate (h : Grid ℤ) (a s : ℤ) (i j : Fin 2) :
    mixed (translated h a s) i j=s*mixed h i j := by
  unfold mixed translated
  ring

theorem moment_translate (h : Grid ℤ) (a s : ℤ) (i j : Fin 2) :
    moment (translated h a s) 3 i j=
      s*(3*mixed h i j*a^2+3*moment h 2 i j*a*s+moment h 3 i j*s^2) := by
  unfold translated moment mixed
  ring

/-- If the prescribed anchor and step scale give the reconstructed ratio,
the fully cleared equation is equivalent to the original cubic. -/
theorem cleared_eq_zero_iff {h : Grid ℤ} {a s : ℤ}
    (hs : s≠0) (hd : diagDen h≠0) (eq : diagDen h*a=s*diagNum h)
    (i j : Fin 2) :
    cleared h i j=0 ↔ moment (translated h a s) 3 i j=0 := by
  let D := diagDen h
  let N := diagNum h
  have e : s^2*cleared h i j =
      D^2*(3*mixed h i j*a^2+3*moment h 2 i j*a*s+moment h 3 i j*s^2) := calc
    _ = 3*mixed h i j*(s*N)^2+
        3*moment h 2 i j*(s*N)*(s*D)+moment h 3 i j*(s*D)^2 := by
      unfold cleared D N
      ring
    _ = _ := by
      have he : D*a=s*N := eq
      rw [← he]
      ring
  rw [moment_translate]
  constructor
  · intro z
    rw [z,mul_zero] at e
    rw [(mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ hd),mul_zero]
  · intro z
    rw [(mul_eq_zero.mp z).resolve_left hs,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hs)

theorem denominator_anchor {h : Grid ℤ} {a s : ℤ} (hh : h 0 0=0) (hs : 0<s)
    (pos : ∀ i j, 0<translated h a s i j)
    (row : ∀ i, StrictMono (translated h a s i))
    (col : ∀ j, StrictMono (fun i => translated h a s i j))
    (nw : moment (translated h a s) 3 0 0=0) (se : moment (translated h a s) 3 1 1=0) :
    0 < diagDen h ∧ diagDen h*a=s*diagNum h := by
  let g := translated h a s
  have zero : g 0 0=a := by simp [g,translated,hh]
  have off : offset g=(fun i j => s*h i j) := by
    funext i j
    unfold offset
    rw [zero]
    unfold g translated
    ring
  obtain ⟨p,eq⟩ := reconstruct pos row col nw se
  change 0<diagDen (offset g) at p
  change diagDen (offset g)*g 0 0=diagNum (offset g) at eq
  rw [off, den_scale] at p
  rw [off,den_scale,num_scale,zero] at eq
  refine ⟨pos_of_mul_pos_right p (pow_nonneg hs.le 3),?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 hs.ne')
  linear_combination eq

private theorem anchor_primitive {h : Grid ℤ} {a s : ℤ} (hh : h 0 0=0)
    (prim : Primitive h) (cop : IsCoprime a s) : Primitive (translated h a s) := by
  intro p hp all
  have pa : (p:ℤ) ∣ a := by simpa [translated,hh] using all 0 0
  have pp := Nat.prime_iff_prime_int.mp hp
  have ps : ¬ (p:ℤ) ∣ s := by
    intro ps
    obtain ⟨x,y,hxy⟩ := cop
    exact pp.not_dvd_one (hxy ▸ dvd_add (pa.mul_left x) (ps.mul_left y))
  apply prim p hp
  intro i j
  have q := dvd_sub (all i j) pa
  simp only [translated,add_sub_cancel_left] at q
  exact (pp.dvd_mul.mp q).resolve_left ps

/-- Necessity of all the chart equations. This works even before imposing
primitivity on the actual root grid. -/
theorem chart_of_grid {h : Grid ℤ} {a s : ℤ}
    (hh : h 0 0=0) (hs : 0<s) (hg : SortedRootGrid (translated h a s)) :
    PositiveChart h := by
  let g := translated h a s
  have cubes : ∀ i j, moment g 3 i j=0 :=
    adjacency_iff_anchor.mpr hg.2.2.2.2
  obtain ⟨dp,eq⟩ := denominator_anchor hh hs hg.2.1 hg.2.2.1 hg.2.2.2.1
    (cubes 0 0) (cubes 1 1)
  have ap : 0<a := by simpa [translated,hh] using hg.2.1 0 0
  have np : 0<diagNum h := by
    have e : 0<s*diagNum h := eq ▸ mul_pos dp ap
    exact pos_of_mul_pos_right e hs.le
  have m : 0 < mixed h 0 0 := by
    have e : 0 < mixed g 0 0 := mixed_difference_pos (g 0 0) (g 0 1) (g 1 0) (g 1 1)
      (hg.2.1 0 0) (hg.2.2.1 0 (by decide)) (hg.2.2.2.1 0 (by decide))
      (by linarith only [AxialSearch.rectangle hg 0 1 0 1])
    change 0 < mixed (translated h a s) 0 0 at e
    rw [mixed_translate] at e
    exact pos_of_mul_pos_right e hs.le
  refine ⟨dp,np,m,(all_cleared_iff dp.ne' m.ne').mp ?_⟩
  intro i j
  exact (cleared_eq_zero_iff hs.ne' dp.ne' eq i j).mpr (cubes i j)

/-- A solution of the homogeneous equations on the positive chart lifts to
one positive primitive integral cube grid at the reduced scale. -/
theorem grid_of_chart {h : Grid ℤ} (h0 : h 0 0=0) (prim : Primitive h)
    (inj : h.Injective2) (row : ∀ i, StrictMono (h i))
    (col : ∀ j, StrictMono (fun i => h i j)) (ch : PositiveChart h) :
    ∃ a s : ℤ, 0<a ∧ 0<s ∧ IsCoprime a s ∧
      (Int.gcd (diagDen h) (diagNum h):ℤ)*s=diagDen h ∧
      (Int.gcd (diagDen h) (diagNum h):ℤ)*a=diagNum h ∧
      SortedRootGrid (translated h a s) ∧ Primitive (translated h a s) := by
  obtain ⟨dp,np,mp,rest⟩ := ch
  let D := diagDen h
  let N := diagNum h
  let k : ℤ := Int.gcd D N
  have kpNat := Int.gcd_pos_of_ne_zero_left N (show D≠0 from dp.ne')
  have kp : 0<k := by
    change (0:ℤ)<(Int.gcd D N:ℤ)
    exact_mod_cast kpNat
  obtain ⟨s,a,cop,es,ea⟩ := Int.exists_gcd_one kpNat
  change D=s*k at es
  change N=a*k at ea
  have dsp : 0<s*k := by rw [← es]; exact dp
  have nap : 0<a*k := by rw [← ea]; exact np
  have sp := pos_of_mul_pos_left dsp kp.le
  have ap := pos_of_mul_pos_left nap kp.le
  have ca : IsCoprime a s := (Int.isCoprime_iff_gcd_eq_one.mpr cop).symm
  have eq : D*a=s*N := by rw [es,ea]; ring
  have hl (i j : Fin 3) : 0≤h i j := by
    have h₁ := (row i).monotone (Fin.zero_le j)
    have h₂ := (col 0).monotone (Fin.zero_le i)
    exact h0 ▸ h₂.trans h₁
  have esk : k*s=D := by rw [es]; ring
  have eak : k*a=N := by rw [ea]; ring
  refine ⟨a,s,ap,sp,ca,esk,eak,?_,anchor_primitive h0 prim ca⟩
  refine ⟨?_,?_,?_,?_,adjacency_iff_anchor.mp ?_⟩
  · intro i j k l e
    apply inj
    apply mul_left_cancel₀ sp.ne'
    unfold translated at e
    linarith only [e]
  · intro i j
    exact add_pos_of_pos_of_nonneg ap (mul_nonneg sp.le (hl i j))
  · intro i j k ij
    exact add_lt_add_right (mul_lt_mul_of_pos_left (row i ij) sp) _
  · intro j i k ij
    exact add_lt_add_right (mul_lt_mul_of_pos_left (col j ij) sp) _
  · intro i j
    exact (cleared_eq_zero_iff sp.ne' dp.ne' eq i j).mp
      ((all_cleared_iff dp.ne' mp.ne').mpr rest i j)

/-- At zero denominator the first cleared equation forces a zero numerator
unless the northwest mixed difference also vanishes. -/
private theorem base_at_cell {h : Grid ℤ} {i j : Fin 2} (d : diagDen h=0)
    (m : mixed h i j≠0) : cleared h i j=0 ↔ diagNum h=0 := by
  constructor
  · intro h0
    have e : (3*mixed h i j)*(diagNum h)^2=0 := by simpa [cleared,d] using h0
    by_contra he
    exact (mul_ne_zero (mul_ne_zero (by decide : (3:ℤ)≠0) m) (pow_ne_zero 2 he)) e
  · intro h0
    simp [cleared,d,h0]

theorem base_locus {h : Grid ℤ} (d : diagDen h=0) :
    (∀ i j, cleared h i j=0) ↔ diagNum h=0 ∨ ∀ i j, mixed h i j=0 := by
  constructor
  · intro all
    by_cases q : diagNum h=0
    · exact Or.inl q
    · refine Or.inr fun i j => ?_
      by_contra m
      exact q ((base_at_cell d m).mp (all i j))
  · rintro q i j
    rcases q with q | q
    · simp [cleared,d,q]
    · simp [cleared,d,q]

/-- At an integral reconstructed anchor the cleared ninth-cell residual
automatically carries the square of the raw diagonal denominator. -/
theorem raw_residual_factor {h : Grid ℤ} {a : ℤ} (e : diagDen h*a=diagNum h)
    (i j : Fin 2) :
    cleared h i j=(diagDen h)^2*moment (translated h a 1) 3 i j := by
  rw [moment_translate]
  unfold cleared
  rw [← e]
  ring

#print axioms cleared_scale
#print axioms linear_scale
#print axioms all_cleared_iff
#print axioms cleared_eq_zero_iff
#print axioms denominator_anchor
#print axioms chart_of_grid
#print axioms grid_of_chart
#print axioms base_locus
#print axioms raw_residual_factor

end OMA.SemiMagicCubes.WholeSquareSecantElimination
