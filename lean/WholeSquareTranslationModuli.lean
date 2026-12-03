import WholeSquareFourModuli

/-! Reconstruction of the translation-cover shape from marked branch cross-ratios. -/
namespace OMA.SemiMagicCubes.WholeSquareTranslationModuli

section Field

variable {F : Type*} [Field F]

/-- With anchors 0, 1, c the targets have normalized coordinates 0, 1, ∞. -/
def branchRead (c x : F) : F := (1-c)*x/(x-c)

theorem read_middle (c : F) : branchRead c (1+c)=1-c^2 := by
  unfold branchRead
  rw [show 1+c-c=1 by ring, div_one]
  ring

theorem read_ne_one {c x : F} (c0 : c ≠ 0) (xc : x ≠ c) (x1 : x ≠ 1) :
    branchRead c x ≠ 1 := by
  intro eq
  have e := (div_eq_iff (sub_ne_zero.mpr xc)).mp eq
  rw [one_mul] at e
  have fact : c*(x-1)=0 := by linear_combination -e
  exact x1 (sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left c0))

theorem recover_offset {c x : F} (c0 : c ≠ 0) (c1 : c ≠ 1) (xc : x ≠ c) :
    x=c*branchRead c x/(branchRead c x+c-1) := by
  let r := branchRead c x
  have e : r*(x-c)=(1-c)*x := div_mul_cancel₀ _ (sub_ne_zero.mpr xc)
  have den : (r+c-1)*(x-c)=c*(1-c) := by linear_combination e
  have nz : (r+c-1)*(x-c) ≠ 0 := by
    rw [den]
    exact mul_ne_zero c0 (sub_ne_zero.mpr c1.symm)
  have rn : r+c-1 ≠ 0 := (mul_ne_zero_iff.mp nz).1
  apply (eq_div_iff rn).mpr
  linear_combination e

theorem recover_anchor [CharZero F] {b c : F}
    (c0 : c ≠ 0) (bc : b ≠ c) (b0 : b ≠ 0) (b1 : b ≠ 1) :
    c = (branchRead c b * branchRead c (b+c) - 2*branchRead c b + 2 -
      branchRead c (1+c))/(2*(1-branchRead c b)) := by
  rw [read_middle]
  apply (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (read_ne_one c0 bc b1).symm))).mpr
  unfold branchRead
  rw [show b+c-c=b by ring]
  field_simp [sub_ne_zero.mpr bc, b0]
  ring

/-- All four readings agree only for the same normalized labelled shape. -/
theorem labelled_injective [CharZero F] {b c d b' c' d' : F}
    (c0 : c ≠ 0) (c1 : c ≠ 1) (bc : b ≠ c) (b0 : b ≠ 0) (b1 : b ≠ 1)
    (dc : d ≠ c)
    (c'0 : c' ≠ 0) (c'1 : c' ≠ 1) (b'c' : b' ≠ c') (b'0 : b' ≠ 0) (b'1 : b' ≠ 1)
    (d'c' : d' ≠ c')
    (rb : branchRead c b=branchRead c' b') (rd : branchRead c d=branchRead c' d')
    (rx : branchRead c (b+c)=branchRead c' (b'+c'))
    (rm : branchRead c (1+c)=branchRead c' (1+c')) :
    b=b' ∧ c=c' ∧ d=d' := by
  have ce : c=c' := (recover_anchor c0 bc b0 b1).trans
    (by rw [rb, rx, rm, ←recover_anchor c'0 b'c' b'0 b'1])
  subst c'
  refine ⟨(recover_offset c0 c1 bc).trans ?_, rfl, (recover_offset c0 c1 dc).trans ?_⟩
  · rw [rb, ←recover_offset c0 c1 b'c']
  · rw [rd, ←recover_offset c0 c1 d'c']

end Field

/-- On the positive chamber the middle reading chooses the positive square
root, so these two readings already recover both gaps of a two-row strip. -/
theorem two_reads_recover {b c b' c' : ℝ} (cp : 0<c) (c'p : 0<c') (c1 : c ≠ 1)
    (bc : b ≠ c) (b'c' : b' ≠ c')
    (rb : branchRead c b=branchRead c' b')
    (rm : branchRead c (1+c)=branchRead c' (1+c')) : b=b' ∧ c=c' := by
  rw [read_middle, read_middle] at rm
  have fact : (c-c')*(c+c')=0 := by linear_combination -rm
  have ce : c=c' := sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (add_pos cp c'p).ne')
  subst c'
  refine ⟨(recover_offset cp.ne' c1 bc).trans ?_, rfl⟩
  rw [rb, ←recover_offset cp.ne' c1 b'c']

/-- Riemann–Hurwitz inputs for the first two rows and the last row with the
first two fixed. The latter has a fourth branch at infinity. -/
theorem strip_genera {g h : ℤ} (strip : 2*g-2=(3:ℤ)^5*2)
    (row : 2*h-2=(3:ℤ)^3*2/3) : g=244 ∧ h=10 := by
  norm_num at strip row
  omega

theorem finite_of_finite_base_and_fibres {G S : Type*} [Finite S] (base : G → S)
    (fibre : ∀ s, Finite {g : G // base g=s}) : Finite G := by
  let _ : ∀ s, Finite {g : G // base g=s} := fibre
  apply Finite.of_injective (fun g : G => (⟨base g, ⟨g, rfl⟩⟩ : Σ s, {p : G // base p=s}))
  intro x y eq
  exact congrArg (fun z : (Σ s, {p : G // base p=s}) => z.2.1) eq

def consecutiveCross {F : Type*} [Field F] (a b c d : F) : F := (c-a)*(d-b)/((c-b)*(d-a))

def mobius {F : Type*} [Field F] (k l m n x : F) : F := (k*x+l)/(m*x+n)

private theorem mobius_difference {F : Type*} [Field F] {k l m n x y : F}
    (hx : m*x+n ≠ 0) (hy : m*y+n ≠ 0) :
    mobius k l m n x - mobius k l m n y = (k*n-l*m)*(x-y)/((m*x+n)*(m*y+n)) := by
  unfold mobius
  rw [div_sub_div _ _ hx hy]
  congr 1
  ring

theorem cross_invariant {F : Type*} [Field F] {k l m n a b c d : F}
    (det : k*n-l*m ≠ 0) (ha : m*a+n ≠ 0) (hb : m*b+n ≠ 0)
    (hc : m*c+n ≠ 0) (hd : m*d+n ≠ 0) (bc : b ≠ c) (ad : a ≠ d) :
    consecutiveCross (mobius k l m n a) (mobius k l m n b) (mobius k l m n c)
      (mobius k l m n d) = consecutiveCross a b c d := by
  unfold consecutiveCross
  rw [mobius_difference hc ha, mobius_difference hd hb, mobius_difference hc hb,
    mobius_difference hd ha]
  field_simp [ha, hb, hc, hd, det, sub_ne_zero.mpr bc.symm, sub_ne_zero.mpr ad.symm]

theorem reverse_cross (a b c d : ℚ) :
    consecutiveCross d c b a = consecutiveCross a b c d := by
  unfold consecutiveCross
  congr 1 <;> ring

private def sample : Fin 9 → ℚ := ![0,1,3,7,8,10,18,19,21]

/-- One shape has no nonidentity dihedral symmetry on its branch readings. -/
theorem asymmetric_sample :
    (List.ofFn fun i : Fin 9 => consecutiveCross
      (sample i) (sample (i+1)) (sample (i+2)) (sample (i+3))).Nodup := by decide +kernel

/-- Finite choices for a labeling, once the unordered configuration is supplied. -/
theorem labeling_bound {S : Type*} [Fintype S] (label : S → Equiv.Perm (Fin 9))
    (inj : Function.Injective label) : Fintype.card S ≤ Nat.factorial 9 := by
  calc
    Fintype.card S ≤ Fintype.card (Equiv.Perm (Fin 9)) := Fintype.card_le_of_injective label inj
    _ = Nat.factorial 9 := by rw [Fintype.card_perm, Fintype.card_fin]

theorem real_labeling_bound {S : Type*} [Fintype S] (label : S → Fin 18 × Fin 42)
    (inj : Function.Injective label) : Fintype.card S ≤ 756 := by
  calc
    Fintype.card S ≤ Fintype.card (Fin 18 × Fin 42) := Fintype.card_le_of_injective label inj
    _ = 756 := by simp

private def rowOffset (n : ℤ) : Fin 3 → ℤ := ![0,n,3*n]
private def colOffset : Fin 3 → ℤ := ![0,1,3]

/-- All nine branch values in the bounded-degree varying-shape control are distinct. -/
theorem moving_distinct {n : ℤ} (hn : 3<n) :
    Function.Injective fun ij : Fin 3 × Fin 3 => rowOffset n ij.1 + colOffset ij.2 := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [rowOffset, colOffset] at eq <;> norm_num <;> omega

/-- A relative estimate can be absorbed only below the coefficient in the
reverse comparison, when both use these normalized logarithmic heights. -/
theorem subcritical_height {base point β C : ℝ} (lower : base ≤ 3*point)
    (upper : point ≤ β*base+C) (subcritical : β < 1/3) :
    base ≤ 3*C/(1-3*β) := by
  apply (le_div_iff₀ (by linarith : 0<1-3*β)).mpr
  linarith only [lower, upper]

end OMA.SemiMagicCubes.WholeSquareTranslationModuli

#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.read_middle
#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.read_ne_one
#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.recover_offset
#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.recover_anchor
#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.labelled_injective
#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.two_reads_recover
#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.strip_genera
#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.finite_of_finite_base_and_fibres
#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.cross_invariant
#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.reverse_cross
#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.asymmetric_sample
#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.labeling_bound
#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.real_labeling_bound
#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.moving_distinct
#print axioms OMA.SemiMagicCubes.WholeSquareTranslationModuli.subcritical_height
