import WholeSquareCubicSlopeDet
import WholeSquareLineContentMinor
import WholeSquareUncreditedGapNormBudget

/-! Simultaneous use of the already proved cubic-minor divisibilities.
The restored factor for overlapping contents is visible before cubing. -/
namespace OMA.SemiMagicCubes.WholeSquareCubicSlopeDet

open ResearchClaims WholeSquareSingleLineHeight WholeSquareUncreditedGapNorm
open SixGapSharpness (indexPair)

def rawM (g : Grid ℤ) (j : Fin 3) : ℤ := g 1 j-g 0 j
def rawN (g : Grid ℤ) (j : Fin 3) : ℤ := g 2 j-g 0 j
def stepGcd (g : Grid ℤ) (j : Fin 3) : ℤ := Int.gcd (rawM g j) (rawN g j)
def reducedM (g : Grid ℤ) (j : Fin 3) : ℤ := rawM g j / stepGcd g j
def reducedN (g : Grid ℤ) (j : Fin 3) : ℤ := rawN g j / stepGcd g j

def reducedScore (g : Grid ℤ) : ℤ := score (reducedM g) (reducedN g)
def rawScore (g : Grid ℤ) : ℤ := score (rawM g) (rawN g)

theorem scaleM (g : Grid ℤ) (j : Fin 3) :
    stepGcd g j*reducedM g j=rawM g j := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
theorem scaleN (g : Grid ℤ) (j : Fin 3) :
    stepGcd g j*reducedN g j=rawN g j := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)

private theorem stepGcd_pos {g : Grid ℤ} (hg : SortedRootGrid g) (j : Fin 3) :
    0 < stepGcd g j := by
  have p : 0 < rawM g j := sub_pos.mpr (hg.2.2.2.1 j (by decide : (0:Fin 3)<1))
  unfold stepGcd
  exact_mod_cast Int.gcd_pos_of_ne_zero_left _ p.ne'

private theorem interp (g : Grid ℤ) (i j : Fin 3) :
    coefficient (reducedM g) (reducedN g) (next i) j * g (next i) j +
    coefficient (reducedM g) (reducedN g) (prev i) j * g (prev i) j +
    coefficient (reducedM g) (reducedN g) i j * g i j = 0 := by
  have e : reducedN g j*rawM g j=reducedM g j*rawN g j := by
    rw [←scaleM g j,←scaleN g j]
    ring
  unfold rawM rawN at e
  rcases three_cases i with rfl | rfl | rfl <;> simp only [next_zero, next_one, next_two,
    prev_zero, prev_one, prev_two, coefficient_zero, coefficient_one, coefficient_two] <;>
    linear_combination -e

theorem primitive_minors {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {i : Fin 3} {d : ℤ} (dp : 0<d) (row : ∀ j, d∣g i j) (j k : Fin 3) :
    d ∣ cubicMinor (reducedM g) (reducedN g) i j k := by
  have h : ∀ r s : Fin 3, s=r ∨ s=next r ∨ s=prev r := by decide
  exact WholeSquareLineContentMinor.row_divides_minor hg prim (h i) dp row j k
    (interp g i j) (interp g i k)

/-- Cancelling the step gcd loses no prime of any marked row. A prime
in both would vanish on the entire crossed pair of lines. -/
theorem stepGcd_coprime_row {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {i : Fin 3} {d : ℤ} (row : ∀ k, d ∣ g i k) (j : Fin 3) :
    IsCoprime d (stepGcd g j) := by
  apply RationalGapDenominator.isCoprime_of_primes
  intro p hp pd ph
  have dm : (p:ℤ) ∣ rawM g j := ph.trans (Int.gcd_dvd_left _ _)
  have dn : (p:ℤ) ∣ rawN g j := ph.trans (Int.gcd_dvd_right _ _)
  have ds (r : Fin 3) : (p:ℤ) ∣ g r j-g 0 j := by
    rcases three_cases r with rfl | rfl | rfl
    · simp
    · exact dm
    · exact dn
  have h0 : (p:ℤ) ∣ g 0 j := by
    have e := dvd_sub (pd.trans (row j)) (ds i)
    simpa only [sub_sub_cancel] using e
  have column (r : Fin 3) : (p:ℤ) ∣ g r j := by
    have e := dvd_add (ds r) h0
    simpa only [sub_add_cancel] using e
  apply prim p hp
  intro r k
  apply RationalGapDenominator.prime_dvd_of_dvd_cube hp
  rw [show g r k^3=g r j^3+g i k^3-g i j^3 by linarith only [AxialSearch.rectangle hg r i k j]]
  exact dvd_sub (dvd_add (dvd_pow (column r) (by decide : (3:ℕ)≠0))
    (dvd_pow (pd.trans (row k)) (by decide))) (dvd_pow (column i) (by decide))

private theorem coefficient_scale (g : Grid ℤ) (i j : Fin 3) :
    stepGcd g j*coefficient (reducedM g) (reducedN g) i j = g (prev i) j-g (next i) j := by
  have a := scaleM g j
  have b := scaleN g j
  unfold rawM at a
  unfold rawN at b
  rcases three_cases i with rfl | rfl | rfl <;> simp only [next_zero, next_one, next_two,
    prev_zero, prev_one, prev_two, coefficient_zero, coefficient_one, coefficient_two]
  · linear_combination b-a
  · linear_combination -b
  · exact a

/-- A common divisor of two rows divides the product of the three
reduced coefficients in each column. -/
theorem shared_dvd_columnProduct {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {i : Fin 3} {d : ℤ} (r : ∀ j, d ∣ g (next i) j) (s : ∀ j, d ∣ g (prev i) j) :
    ∀ j, d ∣ columnProduct (reducedM g) (reducedN g) j := by
  intro j
  have v : d ∣ coefficient (reducedM g) (reducedN g) i j :=
    (stepGcd_coprime_row hg prim r j).dvd_of_dvd_mul_left
      (by rw [coefficient_scale]; exact dvd_sub (s j) (r j))
  rcases three_cases i with rfl | rfl | rfl
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left v _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right v _) _
  · exact dvd_mul_of_dvd_right v _

theorem pair_contents_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {i k : Fin 3} (ik : i≠k) {a b : ℕ} (ap : 0<a) (bp : 0<b)
    (r : ∀ j, (a:ℤ) ∣ g i j) (s : ∀ j, (b:ℤ) ∣ g k j) :
    ((a*b:ℕ):ℤ) ∣ reducedScore g := by
  let c := Nat.gcd a b
  have ra (j : Fin 3) : (c:ℤ) ∣ g i j :=
    (by exact_mod_cast Nat.gcd_dvd_left a b : (c:ℤ) ∣ (a:ℤ)).trans (r j)
  have sb (j : Fin 3) : (c:ℤ) ∣ g k j :=
    (by exact_mod_cast Nat.gcd_dvd_right a b : (c:ℤ) ∣ (b:ℤ)).trans (s j)
  have missing : ∃ t : Fin 3, (next t=i ∧ prev t=k) ∨ (next t=k ∧ prev t=i) := by
    have h : ∀ i k : Fin 3, i≠k →
        ∃ t : Fin 3, (next t=i ∧ prev t=k) ∨ (next t=k ∧ prev t=i) := by decide
    exact h i k ik
  obtain ⟨t,tv⟩ := missing
  have sharing (j : Fin 3) : (c:ℤ) ∣ columnProduct (reducedM g) (reducedN g) j := by
    rcases tv with ⟨u,v⟩|⟨u,v⟩
    · exact shared_dvd_columnProduct hg prim (i:=t) (by simpa only [u] using ra)
        (by simpa only [v] using sb) j
    · exact shared_dvd_columnProduct hg prim (i:=t) (by simpa only [u] using sb)
        (by simpa only [v] using ra) j
  have va : a*c ∣ (reducedScore g).natAbs := Int.ofNat_dvd_left.mp
    (by simpa only [Int.natCast_mul, reducedScore] using
      score_dvd (primitive_minors hg prim (by exact_mod_cast ap) r) sharing)
  have vb : b*c ∣ (reducedScore g).natAbs := Int.ofNat_dvd_left.mp
    (by simpa only [Int.natCast_mul, reducedScore] using
      score_dvd (primitive_minors hg prim (by exact_mod_cast bp) s) sharing)
  apply Int.ofNat_dvd_left.mpr
  have h := Nat.lcm_dvd va vb
  rw [Nat.lcm_mul_right, mul_comm (Nat.lcm a b), show c = Nat.gcd a b from rfl, Nat.gcd_mul_lcm] at h
  exact h

theorem all_contents_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (d : Fin 3 → ℕ) (dp : ∀ i, 0<d i) (content : ∀ i j, (d i:ℤ)∣g i j) :
    ((d 0*d 1*d 2:ℕ):ℤ) ∣ reducedScore g := by
  classical
  by_cases z : reducedScore g=0
  · simp [z]
  have v (i k : Fin 3) (ik : i≠k) : d i*d k ∣ (reducedScore g).natAbs :=
    Int.ofNat_dvd_left.mp (pair_contents_dvd hg prim ik (dp i) (dp k) (content i) (content k))
  have pos : 0 < (reducedScore g).natAbs := Int.natAbs_pos.mpr z
  apply Int.ofNat_dvd_left.mpr
  apply (Nat.factorization_le_iff_dvd (by exact (mul_pos (mul_pos (dp 0) (dp 1)) (dp 2)).ne') pos.ne').mp
  intro p
  have e (i k : Fin 3) (ik : i≠k) :
      (d i).factorization p+(d k).factorization p≤(reducedScore g).natAbs.factorization p := by
    have h := ((Nat.factorization_le_iff_dvd (mul_pos (dp i) (dp k)).ne' pos.ne').mpr (v i k ik)) p
    simpa only [Nat.factorization_mul (dp i).ne' (dp k).ne',Finsupp.add_apply] using h
  rw [Nat.factorization_mul (mul_pos (dp 0) (dp 1)).ne' (dp 2).ne',
    Nat.factorization_mul (dp 0).ne' (dp 1).ne',Finsupp.add_apply,Finsupp.add_apply]
  by_cases hp : p.Prime
  · have one : ∃ i, ¬p ∣ d i := by
      by_contra! h
      exact prim p hp (fun i j => (by exact_mod_cast h i : (p:ℤ)∣(d i:ℤ)).trans (content i j))
    obtain ⟨i,hi⟩ := one
    have h0 := Nat.factorization_eq_zero_of_not_dvd hi
    rcases three_cases i with rfl | rfl | rfl
    · simpa only [h0,zero_add] using e 1 2 (by decide)
    · simpa only [h0,add_zero] using e 0 2 (by decide)
    · simpa only [h0,add_zero] using e 0 1 (by decide)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem raw_score_identity (g : Grid ℤ) :
    ((stepGcd g 0)*(stepGcd g 1)*(stepGcd g 2))^3*reducedScore g=rawScore g := by
  unfold reducedScore rawScore score bracket weight
  rw [←scaleM g 0, ←scaleM g 1, ←scaleM g 2, ←scaleN g 0, ←scaleN g 1, ←scaleN g 2]
  ring

private theorem raw_bracket (g : Grid ℤ) (p : Fin 3) :
    bracket (rawM g) (rawN g) (indexPair p).1 (indexPair p).2 = colAffine g p := by
  rcases three_cases p with rfl | rfl | rfl
  · change (g 1 0-g 0 0)*(g 2 1-g 0 1)-(g 1 1-g 0 1)*(g 2 0-g 0 0) =
      (g 1 0-g 0 0)*(g 2 1-g 1 1)-(g 1 1-g 0 1)*(g 2 0-g 1 0)
    ring
  · change (g 1 0-g 0 0)*(g 2 2-g 0 2)-(g 1 2-g 0 2)*(g 2 0-g 0 0) =
      (g 1 0-g 0 0)*(g 2 2-g 1 2)-(g 1 2-g 0 2)*(g 2 0-g 1 0)
    ring
  · change (g 1 1-g 0 1)*(g 2 2-g 0 2)-(g 1 2-g 0 2)*(g 2 1-g 0 1) =
      (g 1 1-g 0 1)*(g 2 2-g 1 2)-(g 1 2-g 0 2)*(g 2 1-g 1 1)
    ring

theorem raw_score_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < rawScore g := by
  have mp (j : Fin 3) : 0<rawM g j := sub_pos.mpr (hg.2.2.2.1 j (by decide : (0:Fin 3)<1))
  have mn (j : Fin 3) : rawM g j<rawN g j :=
    sub_lt_sub_right (hg.2.2.2.1 j (by decide : (1:Fin 3)<2)) _
  apply score_pos mp mn
  · exact (raw_bracket g 0).symm ▸ colAffine_pos hg 0
  · exact (raw_bracket g 1).symm ▸ colAffine_pos hg 1
  · exact (raw_bracket g 2).symm ▸ colAffine_pos hg 2

theorem reduced_score_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < reducedScore g := by
  exact pos_of_mul_pos_right ((raw_score_identity g).symm ▸ raw_score_pos hg)
    (pow_nonneg (mul_nonneg (mul_nonneg (stepGcd_pos hg 0).le (stepGcd_pos hg 1).le)
      (stepGcd_pos hg 2).le) 3)

/-- Coupling the two height budgets charges both full line products and
all six clearing factors to the two affine products times their weights. -/
theorem crossed_budget {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (d e : Fin 3 → ℕ) (dp : ∀ i, 0<d i) (ep : ∀ i, 0<e i)
    (dr : ∀ i j, (d i:ℤ)∣g i j) (ec : ∀ j i, (e j:ℤ)∣g i j) :
    (((d 0*d 1*d 2:ℕ):ℤ)*((e 0*e 1*e 2:ℕ):ℤ)) *
      ((stepGcd g 0*stepGcd g 1*stepGcd g 2) *
        (stepGcd (SixGaps.transpose g) 0*stepGcd (SixGaps.transpose g) 1*stepGcd (SixGaps.transpose g) 2))^3
      ≤ rawScore g*rawScore (SixGaps.transpose g) := by
  let gt := SixGaps.transpose g
  have ht : SortedRootGrid gt := AxialSearch.transpose_grid hg
  have pt : PrimitiveRoots.Primitive gt := fun p hp h => prim p hp (fun i j => h j i)
  have z0 := Int.le_of_dvd (reduced_score_pos hg) (all_contents_dvd hg prim d dp dr)
  have z1 := Int.le_of_dvd (reduced_score_pos ht) (all_contents_dvd ht pt e ep ec)
  have p : 0≤((e 0*e 1*e 2:ℕ):ℤ) := by positivity
  have e := mul_le_mul z0 z1 p (reduced_score_pos hg).le
  have clear (q : Grid ℤ) (hq : SortedRootGrid q) :
      0 ≤ stepGcd q 0 * stepGcd q 1 * stepGcd q 2 :=
    mul_nonneg (mul_nonneg (stepGcd_pos hq 0).le (stepGcd_pos hq 1).le) (stepGcd_pos hq 2).le
  calc
    _ ≤ _ * (((stepGcd g 0*stepGcd g 1*stepGcd g 2) *
        (stepGcd gt 0*stepGcd gt 1*stepGcd gt 2))^3) :=
      mul_le_mul_of_nonneg_right e (pow_nonneg (mul_nonneg (clear g hg) (clear gt ht)) 3)
    _ = _ := by rw [←raw_score_identity g,←raw_score_identity gt]; ring

theorem raw_score_factor (g : Grid ℤ) :
    rawScore g = colAffineProduct g * weight (rawM g) (rawN g) := by
  simp only [rawScore, score, colAffineProduct, Fin.prod_univ_three]
  rw [← raw_bracket g 0, ← raw_bracket g 1, ← raw_bracket g 2]
  rfl

/-- Joint upper bound with the exact two symmetric factors retained. -/
theorem crossed_score_upper {g : Grid ℤ} (hg : SortedRootGrid g) :
    4 * (rawScore g * rawScore (SixGaps.transpose g)) <
      ((Matrix.of g).det * rectDelta g 1 1)^3 *
        (weight (rawM g) (rawN g) *
          weight (rawM (SixGaps.transpose g)) (rawN (SixGaps.transpose g))) := by
  let gt := SixGaps.transpose g
  let w := weight (rawM g) (rawN g) * weight (rawM gt) (rawN gt)
  have wp (q : Grid ℤ) (hq : SortedRootGrid q) : 0 < weight (rawM q) (rawN q) :=
    weight_pos (fun j => sub_pos.mpr (hq.2.2.2.1 j (by decide : (0:Fin 3)<1)))
      (fun j => sub_lt_sub_right (hq.2.2.2.1 j (by decide : (1:Fin 3)<2)) _)
  have p : 0<w := mul_pos (wp g hg) (wp gt (AxialSearch.transpose_grid hg))
  rw [raw_score_factor g, raw_score_factor gt]
  change 4*(colAffineProduct g * weight (rawM g) (rawN g) *
    (rowAffineProduct g * weight (rawM gt) (rawN gt))) < _ * w
  calc
    _ = (4*(colAffineProduct g * rowAffineProduct g))*w := by dsimp [w]; ring
    _ < ((Matrix.of g).det * rectDelta g 1 1)^3*w := by
      apply mul_lt_mul_of_pos_right _ p
      rw [mul_pow]
      exact (mul_lt_mul_of_pos_left (affine_products_bound hg) (by decide : (0:ℤ)<4)).trans_le
        (affine_bound_amgm hg)

#print axioms primitive_minors
#print axioms stepGcd_coprime_row
#print axioms shared_dvd_columnProduct
#print axioms pair_contents_dvd
#print axioms all_contents_dvd
#print axioms raw_score_identity
#print axioms reduced_score_pos
#print axioms crossed_budget
#print axioms raw_score_factor
#print axioms crossed_score_upper

end OMA.SemiMagicCubes.WholeSquareCubicSlopeDet
