import WholeSquareAxialWindowComplement
import WholeSquareAffineJointCollision
import Mathlib.Data.Nat.ChineseRemainder

/-! Three separate two-axis collisions can be imposed on the same pair
of primitive integer additive triples. -/
namespace OMA.SemiMagicCubes.WholeSquareAxialWindowCrossing

open ResearchClaims WholeSquareMixedMinor WholeSquareUncreditedGapNorm
open SixGapSharpness (indexPair)
abbrev I := Fin 3

private def template {F : Type} [CommRing F] (a b c z : F) : Grid F :=
  ![![a,b,a],![b,c,z*b],![a,z*b,z*a]]

private def target {F : Type} [CommRing F] (v w q : F) : Grid F :=
  ![![v,w,v],![w,q,w],![v,w,v]]

private def mask {F : Type} [Field F] (g : Grid F) : Prop :=
  (∀ i j, g i j ≠ 0) ∧ (Matrix.of g).det ≠ 0 ∧ minor g ≠ 0 ∧
  (∀ i, colAffine g i ≠ 0 ∧ rowAffine g i ≠ 0) ∧
  ∀ i j, (step g i j = 0 ↔ i = 1 ∧ j = 0) ∧
    (step (SixGaps.transpose g) i j = 0 ↔ i = 1 ∧ j = 0) ∧
    (rectMinor g i j = 0 ↔ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))

private def seed {p : ℕ} [Fact p.Prime] (b c : ZMod p) : Prop :=
  ∃ z : ZMod p,
    let g := template 1 b c z
    mask g ∧ ∀ i j, g i j^3 = target 1 (b^3) (c^3) i j

/-- The two distinct residue levels on each axis are compatible with
a common all-unit phase choice at each of the three marked primes. -/
theorem crossing_seeds :
    letI : Fact (Nat.Prime 67) := ⟨by norm_num⟩
    letI : Fact (Nat.Prime 163) := ⟨by norm_num⟩
    letI : Fact (Nat.Prime 571) := ⟨by norm_num⟩
    seed (p:=67) 2 6 ∧ seed (p:=163) 3 6 ∧ seed (p:=571) 2 12 := by
  refine ⟨⟨37,?_⟩,⟨104,?_⟩,⟨461,?_⟩⟩
  all_goals unfold mask; decide +kernel

def modulusPrime : I → ℕ := ![67,163,571]
def coeff : I → ℕ := ![1,2,3]
def intercept (e : ℕ) : I → ℕ := ![0,e,e]
def gap (e x : ℕ) (i : I) := coeff i*x+intercept e i

theorem prime_data (i : I) : (modulusPrime i).Prime ∧ (coeff i).Coprime (modulusPrime i) := by
  fin_cases i <;> norm_num [modulusPrime,coeff,Matrix.cons_val_two]

private theorem pairwise_prime :
    Pairwise (fun i j => (modulusPrime i).Coprime (modulusPrime j)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

private theorem affine_modEq {c q : ℕ} (hq : q ≠ 0) (cop : c.Coprime q) (e r : ℕ) :
    ∃ a : ℕ, c*a+e ≡ r [MOD q] := by
  let _ : NeZero q := ⟨hq⟩
  let u := ZMod.unitOfCoprime c cop
  let t : ZMod q := (u⁻¹ : (ZMod q)ˣ) * ((r : ZMod q)-(e : ZMod q))
  refine ⟨t.val,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  change (u : ZMod q) * t + (e : ZMod q) = r
  rw [show (u : ZMod q) * t = (r : ZMod q)-(e : ZMod q) by
    rw [show t = (↑u⁻¹ : ZMod q)*((r : ZMod q)-(e : ZMod q)) from rfl,
      ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul], sub_add_cancel]

/-- Impose three exact levels of collision on both axes with a common
modulus. The fourth congruence keeps each axial triple primitive. -/
theorem coupled_schedule (e : ℕ) (ep : e ≠ 0) (ec : ∀ i, e.Coprime (modulusPrime i))
    (h : I → ℕ) :
    let q (i : I) := (modulusPrime i)^(h i+1)
    let m := e*(∏ i : I, q i)
    ∃ r : ℕ, r < m ∧ ∀ t : ℕ,
      (r+t*m).Coprime e ∧
      ∀ i, gap e (r+t*m) i ≡ (modulusPrime i)^(h i) [MOD q i] := by
  let q (i : I) := (modulusPrime i)^(h i+1)
  have qn (i : I) : q i ≠ 0 := pow_ne_zero _ (prime_data i).1.ne_zero
  have qp : Pairwise (fun i j => (q i).Coprime (q j)) :=
    fun i j ne => (pairwise_prime ne).pow _ _
  choose a ha using fun i => affine_modEq (qn i) ((prime_data i).2.pow_right _) (intercept e i)
    ((modulusPrime i)^(h i))
  let s := Nat.chineseRemainderOfFinset a q Finset.univ
    (fun i _ => qn i) (fun _ _ _ _ ne => qp ne)
  let p := ∏ i : I, q i
  have pn : p ≠ 0 := by simp [p,Fin.prod_univ_three,qn]
  have cp : e.Coprime p := by
    simp only [p,Fin.prod_univ_three,Nat.coprime_mul_iff_right]
    exact ⟨⟨(ec 0).pow_right _, (ec 1).pow_right _⟩, (ec 2).pow_right _⟩
  let r := Nat.chineseRemainder cp 1 s
  have rm : (r:ℕ) < e*p := Nat.chineseRemainder_lt_mul cp 1 s ep pn
  refine ⟨r,rm,fun t => ?_⟩
  have lift (m z : ℕ) (d : m ∣ e*p) (r0 : (r:ℕ) ≡ z [MOD m]) :
      (r:ℕ)+t*(e*p) ≡ z [MOD m] := by
    simpa using r0.add (Nat.modEq_zero_iff_dvd.mpr (d.trans (dvd_mul_left _ t)))
  have l := lift e 1 (dvd_mul_right _ _) r.prop.1
  refine ⟨Nat.coprime_of_mul_modEq_one 1 (by simpa using l),fun i => ?_⟩
  have qi : q i ∣ p := Finset.dvd_prod_of_mem q (Finset.mem_univ _)
  have rr := (r.prop.2.of_dvd qi).trans (s.property i (Finset.mem_univ _))
  have rr' := lift (q i) (a i) (qi.trans (dvd_mul_left _ _)) rr
  exact (((rr'.mul_left (coeff i)).add (Nat.ModEq.refl _))).trans (ha i)

theorem exact_depth {p n x : ℕ} (hp : p.Prime)
    (r : x ≡ p^n [MOD p^(n+1)]) : x.factorization p = n := by
  have pd : p^n ∣ p^(n+1) := pow_dvd_pow _ (Nat.le_succ n)
  have xn : x ≠ 0 := by
    rintro rfl
    have d := Nat.modEq_zero_iff_dvd.mp r.symm
    have := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hp.ne_zero)).mp d
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self hp, smul_eq_mul, mul_one] at this
    omega
  apply Nat.le_antisymm
  · by_contra! h
    have d := (hp.pow_dvd_iff_le_factorization xn).mpr (show n+1 ≤ x.factorization p by omega)
    have d' := Nat.modEq_zero_iff_dvd.mp (r.symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
    have f := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hp.ne_zero)).mp d'
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self hp, smul_eq_mul, mul_one] at f
    omega
  · apply (hp.pow_dvd_iff_le_factorization xn).mp
    exact Nat.modEq_zero_iff_dvd.mp ((r.of_dvd pd).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

/-- Normalizing the two adjacent gaps by their gcd leaves a primitive triple. -/
theorem primitive_triple {x e : ℕ} (h : x.Coprime e) :
    x.Coprime (2*x+e) ∧ x.Coprime (3*x+e) ∧ (2*x+e).Coprime (3*x+e) := by
  have first : x.Coprime (2*x+e) := (Nat.coprime_mul_right_add_right _ _ _).mpr h
  refine ⟨first,(Nat.coprime_mul_right_add_right _ _ _).mpr h,?_⟩
  rw [show 3*x+e = x+(2*x+e) by omega, Nat.coprime_add_self_right]
  exact first.symm

/-- Both axes have a collision, so this split prime is automatically outside
the optional single-axis exclusion and retains all its gap depth in E. -/
theorem retained_crossing_depth {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : WholeSquareTwoAgreementResidual.Eligible g S) {p : ℕ} [Fact p.Prime]
    (split : p % 3 = 1) {i j : I}
    (row : (p:ℤ) ∣ SixGaps.gap g i) (col : (p:ℤ) ∣ SixGaps.gap (SixGaps.transpose g) j)
    (D : ¬ (p:ℤ) ∣ (Matrix.of g).det) (K : ¬ (p:ℤ) ∣ minor g) :
    padicValInt p (WholeSquareDoubleLineCofactorAspect.afterInert g S) =
      padicValInt p (SixGaps.gapProduct g) ∧
    padicValInt p (WholeSquareDeterminantPaid.unused g) = 0 := by
  have outside : p ∉ S := by
    intro m
    rcases (hs p m).2.2 with ⟨_,_,other,_⟩ | ⟨_,_,other,_⟩
    · exact other j col
    · exact other i row
  have detUnit : padicValInt p (WholeSquarePhasePartition.determinantProduct g) = 0 := by
    unfold WholeSquarePhasePartition.determinantProduct
    rw [padicValInt.mul (RootDeterminant.det_pos_int hg).ne' (minor_pos_int hg).ne',
      padicValInt.eq_zero_of_not_dvd D, padicValInt.eq_zero_of_not_dvd K, add_zero]
  constructor
  · rw [WholeSquareUncreditedGap.Q_depth hg hs, if_pos ⟨by omega,outside⟩, detUnit, Nat.sub_zero]
  · rw [WholeSquareDeterminantPaid.unused_depth hg, detUnit, Nat.zero_sub]

/-- Each selected crossing supplies both gap depths to E and none to
N, under the exact local valuation rule furnished by the two unit determinants. -/
theorem marking_beats_quartic {M Z X e v p q r B : ℕ} (Zp : Z > 0)
    (modulus : M = e*p*q*r*X) (size : Z^3 ≤ B*M) (power : X^2 = v)
    (large : 4*B^2*(e*p*q*r)^2 < Z^2) : 4*Z^4 < v := by
  have A : 4*B^2*(e*p*q*r)^2*Z^4 < Z^2*Z^4 :=
    Nat.mul_lt_mul_of_pos_right large (pow_pos Zp 4)
  have cap : (Z^3)^2 ≤ (B*M)^2 := Nat.pow_le_pow_left size 2
  rw [modulus] at cap
  have e1 : Z^2*Z^4 = (Z^3)^2 := by ring
  have e2 : (B*(e*p*q*r*X))^2 = B^2*(e*p*q*r)^2*v := by rw [← power]; ring
  rw [e1] at A
  rw [e2] at cap
  have H := A.trans_le cap
  by_contra! h
  exact (not_le_of_gt H) (by nlinarith only [Nat.mul_le_mul_left (B^2*(e*p*q*r)^2) h])

#print axioms crossing_seeds
#print axioms prime_data
#print axioms coupled_schedule
#print axioms exact_depth
#print axioms primitive_triple
#print axioms retained_crossing_depth
#print axioms marking_beats_quartic

end OMA.SemiMagicCubes.WholeSquareAxialWindowCrossing
