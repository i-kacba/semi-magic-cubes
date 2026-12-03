import WholeSquarePolarNumerators
import WholeSquareSexticDenominators

/-! The exact numerator content of a primitive line trims the entire
opposite projection cover, including all powers of its forbidden primes. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarNumeratorScale

open ResearchClaims PrimitiveRoots WholeSquarePolarHeight WholeSquarePolarNumerators
open WholeSquarePhysicalScale WholeSquareArrangementCross WholeSquareSingleLineHeight
open WholeSquareSexticDenominators WholeSquareRunge

def numeratorContent {g : Grid ℤ} (L : Line g) : ℕ :=
  (polarContent (L.a 0) (L.a 1) (L.a 2)).natAbs

private theorem scale_piece {g : Grid ℤ} (L : Line g) (j : I) :
    L.d.natAbs ∣ (g L.r j).natAbs := by
  rw [L.eq,Int.natAbs_mul]
  exact dvd_mul_right _ _

private theorem scale_row_dvd {g : Grid ℤ} (L : Line g) :
    L.d.natAbs ∣ rowScale g L.r :=
  Nat.dvd_gcd (scale_piece L 0) (Nat.dvd_gcd (scale_piece L 1) (scale_piece L 2))

private theorem primitive_component {g : Grid ℤ} (L : Line g)
    (reduced : content (L.a 0) (L.a 1) (L.a 2)=1) (j : I) :
    (numeratorContent L).Coprime (L.a j).natAbs := by
  have cp := coprime_product reduced
  apply Int.isCoprime_iff_nat_coprime.mp
  apply cp.of_isCoprime_of_dvd_right
  fin_cases j
  · exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  · exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  · exact dvd_mul_left _ _

/-- The entire perpendicular line content divides the primitive root
at the crossing, so it is coprime to the primitive numerator content.
The opposite column can be any column. -/
theorem opposite_columns {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : Line g) (reduced : content (L.a 0) (L.a 1) (L.a 2)=1) (j : I) :
    colScale g j ∣ (L.a j).natAbs ∧ (numeratorContent L).Coprime (colScale g j) := by
  have co : (colScale g j).Coprime L.d.natAbs :=
    ((cross_contents_coprime hg prim L.r j).coprime_dvd_left (scale_row_dvd L)).symm
  have div : colScale g j ∣ (g L.r j).natAbs := by
    rw [cell_factors hg prim L.r j]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  rw [L.eq,Int.natAbs_mul] at div
  have h := co.dvd_of_dvd_mul_left div
  exact ⟨h,(primitive_component L reduced j).coprime_dvd_right h⟩

/-- This conclusion also holds for a marked divisor of the opposite
line, with the exact projection gcd substituted for that divisor. -/
theorem opposite_projection {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : Line g) (M : Line (fun i j => g j i)) (reduced : content (L.a 0) (L.a 1) (L.a 2)=1) :
    (numeratorContent L).Coprime
      (common (rowDen (fun i j => g j i) M (leftCol M.r))
        (rowDen (fun i j => g j i) M (rightCol M.r))) := by
  have ht := AxialSearch.transpose_grid hg
  have pt : Primitive (fun i j => g j i) := fun p hp all => prim p hp (fun i j => all j i)
  have e := congrArg Int.natAbs (scale_from_abscissas ht pt M)
  simp only [Int.natAbs_natCast] at e
  rw [←e]
  exact ((opposite_columns hg prim L reduced M.r).2).coprime_dvd_right (scale_row_dvd M)

private theorem gcd_strip {a b k : ℕ} (co : a.Coprime k) :
    a.gcd (k*b)=a.gcd b := by
  apply Nat.dvd_antisymm
  · have c := co.coprime_dvd_left (Nat.gcd_dvd_left a (k*b))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) (c.dvd_of_dvd_mul_left (Nat.gcd_dvd_right ..))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..)
      ((Nat.gcd_dvd_right a b).trans (dvd_mul_left b k))

/-- The full cubed line scales introduce no new shared factor in the
crossing of the two physical numerator budgets. -/
theorem scaled_contents_gcd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : Line g) (M : Line (fun i j => g j i))
    (lr : content (L.a 0) (L.a 1) (L.a 2)=1) (mr : content (M.a 0) (M.a 1) (M.a 2)=1) :
    (L.d.natAbs^3 * numeratorContent L).gcd (M.d.natAbs^3 * numeratorContent M) =
      (numeratorContent L).gcd (numeratorContent M) := by
  have ht := AxialSearch.transpose_grid hg
  have pt : Primitive (fun i j => g j i) := fun p hp all => prim p hp (fun i j => all j i)
  have scales : L.d.natAbs.Coprime M.d.natAbs :=
    ((cross_contents_coprime hg prim L.r M.r).coprime_dvd_left (scale_row_dvd L)).coprime_dvd_right
      (scale_row_dvd M)
  have x := (opposite_columns hg prim L lr M.r).2.coprime_dvd_right (scale_row_dvd M)
  have y := (opposite_columns ht pt M mr L.r).2.coprime_dvd_right (scale_row_dvd L)
  have notM : (L.d.natAbs^3 * numeratorContent L).Coprime (M.d.natAbs^3) :=
    ((scales.pow_left 3).mul_left x).pow_right 3
  calc
    _ = (L.d.natAbs^3*numeratorContent L).gcd (numeratorContent M) := gcd_strip notM
    _ = (numeratorContent M).gcd (L.d.natAbs^3*numeratorContent L) := Nat.gcd_comm ..
    _ = (numeratorContent M).gcd (numeratorContent L) := gcd_strip (y.pow_right 3)
    _ = _ := Nat.gcd_comm ..

/-- Keep precisely the prime powers in the cover whose primes are
absent from the opposite numerator content. -/
noncomputable def trim (B D : ℕ) : ℕ :=
  (B.factorization.filter (fun p => ¬ p∣D)).prod (· ^ ·)

private theorem depth_le (B D : ℕ) :
    B.factorization.filter (fun p => ¬ p∣D) ≤ B.factorization := by
  intro p
  rw [Finsupp.filter_apply]
  split <;> simp

theorem trim_pos (B D : ℕ) : 0 < trim B D := by
  apply Nat.pos_of_ne_zero
  unfold trim
  exact Finsupp.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finsupp.support_mono (depth_le B D) hp)).ne_zero

theorem trim_depth (B D p : ℕ) :
    (trim B D).factorization p = if p∣D then 0 else B.factorization p := by
  unfold trim
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (depth_le B D),Finsupp.filter_apply]
  by_cases h : p∣D <;> simp [h]

theorem trim_dvd {B D : ℕ} (bp : B≠0) : trim B D ∣ B := by
  apply (Nat.factorization_le_iff_dvd (trim_pos B D).ne' bp).mp
  intro p
  rw [trim_depth]
  split <;> simp

theorem dvd_trim {s B D : ℕ} (bp : B≠0) (dv : s∣B) (cp : s.Coprime D) :
    s ∣ trim B D := by
  have sn : s≠0 := by
    rintro rfl
    exact bp (Nat.eq_zero_of_zero_dvd dv)
  have le := (Nat.factorization_le_iff_dvd sn bp).mpr dv
  apply (Nat.factorization_le_iff_dvd sn (trim_pos B D).ne').mp
  intro p
  rw [trim_depth]
  by_cases d : p∣D
  · rw [if_pos d]
    have ss : s.factorization p=0 := by
      by_contra e
      have hp := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr e)
      have h := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr e)
      exact hp.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd h d)
    rw [ss]
  · rw [if_neg d]
    exact le p

theorem trim_eq_self {B D : ℕ} (bp : B≠0) (cp : B.Coprime D) : trim B D=B :=
  Nat.dvd_antisymm (trim_dvd bp) (dvd_trim bp dvd_rfl cp)

noncomputable def crossedBudget {g : Grid ℤ} (L : Line g) (M : Line (fun i j => g j i))
    (B F : I → ℕ) : ℕ :=
  (trim (coverGcd B) (numeratorContent M)).lcm (trim (coverGcd F) (numeratorContent L))

theorem crossed_budget_depth {g : Grid ℤ} (L : Line g) (M : Line (fun i j => g j i))
    (B F : I → ℕ) (p : ℕ) :
    (crossedBudget L M B F).factorization p =
      max (if p∣numeratorContent M then 0 else (coverGcd B).factorization p)
        (if p∣numeratorContent L then 0 else (coverGcd F).factorization p) := by
  unfold crossedBudget
  rw [Nat.factorization_lcm (trim_pos ..).ne' (trim_pos ..).ne',Finsupp.sup_apply,trim_depth,trim_depth]

theorem crossed_budget_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : Line g) (M : Line (fun i j => g j i))
    (lr : content (L.a 0) (L.a 1) (L.a 2)=1) (mr : content (M.a 0) (M.a 1) (M.a 2)=1)
    {B F : I → ℕ} (bp : 0<coverGcd B) (fp : 0<coverGcd F) (hb : Covers L B) (hf : Covers M F) :
    L.d.natAbs*M.d.natAbs ∣ crossedBudget L M B F := by
  have ht := AxialSearch.transpose_grid hg
  have pt : Primitive (fun i j => g j i) := fun p hp all => prim p hp (fun i j => all j i)
  have cr : L.d.natAbs.Coprime M.d.natAbs :=
    ((cross_contents_coprime hg prim L.r M.r).coprime_dvd_left (scale_row_dvd L)).coprime_dvd_right
      (scale_row_dvd M)
  have a := (opposite_columns hg prim L lr M.r).2.coprime_dvd_right (scale_row_dvd M)
  have b := (opposite_columns ht pt M mr L.r).2.coprime_dvd_right (scale_row_dvd L)
  have hd := Int.natAbs_dvd_natAbs.mpr (scale_dvd_cover hg prim L hb)
  have vd := Int.natAbs_dvd_natAbs.mpr (scale_dvd_cover ht pt M hf)
  simp only [Int.natAbs_natCast] at hd vd
  unfold crossedBudget
  exact cr.mul_dvd_of_dvd_of_dvd
    ((dvd_trim bp.ne' hd b.symm).trans (Nat.dvd_lcm_left ..))
    ((dvd_trim fp.ne' vd a.symm).trans (Nat.dvd_lcm_right ..))

/-- The exact parts discarded by the numerator supports reduce the
cubed scale budget in the full fourth-power height inequality. -/
theorem crossed_height_of_trim {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (L : Line g) (M : Line (fun i j => g j i))
    (lr : content (L.a 0) (L.a 1) (L.a 2)=1) (mr : content (M.a 0) (M.a 1) (M.a 2)=1)
    {B F : I → ℕ} (bp : 0<coverGcd B) (fp : 0<coverGcd F) (hb : Covers L B) (hf : Covers M F) :
    (g 2 2)^4 < (L.a 2^3-L.a 0^3)*(M.a 2^3-M.a 0^3)*(crossedBudget L M B F : ℤ)^3 := by
  have atScale {s : Grid ℤ} (hs : SortedRootGrid s) (pr : Primitive s) (J : Line s) :
      (s 2 2)^2 < (J.a 2^3-J.a 0^3)*J.d^3 := by
    have v := height_from_abscissas hs pr J
    dsimp only at v
    rwa [←scale_from_abscissas hs pr J] at v
  have ht := AxialSearch.transpose_grid hg
  have pt : Primitive (fun i j => g j i) := fun p hp all => prim p hp (fun i j => all j i)
  have a := atScale hg prim L
  have b := atScale ht pt M
  change (g 2 2)^2 < _ at b
  have kL := pos_of_mul_pos_left ((sq_nonneg _).trans_lt a) (pow_nonneg L.pos.le 3)
  have kM := pos_of_mul_pos_left ((sq_nonneg _).trans_lt b) (pow_nonneg M.pos.le 3)
  have divs := crossed_budget_dvd hg prim L M lr mr bp fp hb hf
  have bpos : 0 < crossedBudget L M B F := Nat.lcm_pos (trim_pos ..) (trim_pos ..)
  have le : L.d*M.d ≤ (crossedBudget L M B F : ℤ) := by
    have c := Int.ofNat_le.mpr (Nat.le_of_dvd bpos divs)
    simpa only [Int.natCast_mul,Int.natAbs_of_nonneg L.pos.le,Int.natAbs_of_nonneg M.pos.le] using c
  calc
    _ = (g 2 2)^2*(g 2 2)^2 := by ring
    _ < _ := mul_lt_mul'' a b (sq_nonneg _) (sq_nonneg _)
    _ = (L.a 2^3-L.a 0^3)*(M.a 2^3-M.a 0^3)*(L.d*M.d)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg L.pos.le M.pos.le) le 3)
      (mul_nonneg kL.le kM.le)

theorem trimmed_le_original {g : Grid ℤ} (L : Line g) (M : Line (fun i j => g j i))
    {B F : I → ℕ} (bp : 0<coverGcd B) (fp : 0<coverGcd F) :
    crossedBudget L M B F ∣ (coverGcd B).lcm (coverGcd F) :=
  Nat.lcm_dvd ((trim_dvd bp.ne').trans (Nat.dvd_lcm_left ..))
    ((trim_dvd fp.ne').trans (Nat.dvd_lcm_right ..))

#print axioms opposite_columns
#print axioms opposite_projection
#print axioms scaled_contents_gcd
#print axioms trim_depth
#print axioms dvd_trim
#print axioms trim_eq_self
#print axioms crossed_budget_depth
#print axioms crossed_budget_dvd
#print axioms crossed_height_of_trim
#print axioms trimmed_le_original

end OMA.SemiMagicCubes.WholeSquarePolarNumeratorScale
