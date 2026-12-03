import WholeSquareFaceNormJointResidual
import WholeSquareUncreditedGap

/-! Exact cancellation over all nine complementary blocks of a full root grid. -/
namespace OMA.SemiMagicCubes.WholeSquareFaceNormChartMinimum

open ResearchClaims WholeSquareCubicSlopeDet WholeSquareFaceNormCofactor
open WholeSquareFaceNormJoint WholeSquareTwoAgreementResidual
open scoped BigOperators

abbrev Cell := Fin 3 × Fin 3

def reduce (a q : ℕ) : ℕ := a / a.gcd q

private theorem reduce_mul (a q : ℕ) : reduce a q * a.gcd q = a :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

private theorem complement_dvd {a b c d : ℕ} (bn : b ≠ 0) (cn : c ≠ 0)
    (e : a*b = c*d) : c ∣ a ↔ b ∣ d := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, mul_left_cancel₀ cn (by calc
      c*d = (c*k)*b := e.symm
      _ = c*(b*k) := by ring)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, mul_right_cancel₀ bn (by calc
      a*b = c*(b*k) := e
      _ = (c*k)*b := by ring)⟩

private theorem reduce_dvd_iff {a q k : ℕ} (ap : 0 < a) :
    reduce a q ∣ k ↔ a ∣ q*k := by
  let d := a.gcd q
  have dn : d ≠ 0 := (Nat.gcd_pos_of_pos_left _ ap).ne'
  have eq : (q/d)*d = q := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have eg : reduce a q*d = a := reduce_mul _ _
  have cop : (reduce a q).Coprime (q/d) := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero dn)
  constructor
  · intro h
    calc
      a ∣ (q/d*k)*d := by
        rw [← eg]
        exact mul_dvd_mul (dvd_mul_of_dvd_right h _) (dvd_refl d)
      _ = q*k := by rw [mul_right_comm, eq]
  · intro h
    have h' : (reduce a q)*d ∣ ((q/d)*k)*d := by
      rwa [← mul_right_comm, eg, eq]
    exact cop.dvd_of_dvd_mul_left ((Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero dn)) h')

theorem gcd_reduce (a : Cell → ℕ) (ap : ∀ x, 0 < a x) (q : ℕ) :
    Finset.univ.gcd (fun x => reduce (a x) q) = reduce (Finset.univ.gcd a) q := by
  have gp : 0 < Finset.univ.gcd a :=
    Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (f := a) (Finset.mem_univ (0,0))) (ap (0,0))
  let G := Finset.univ.gcd a
  let d := G.gcd q
  let H := Finset.univ.gcd (fun x => reduce (a x) q)
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ gp
  apply Nat.dvd_antisymm
  · have h : H*d ∣ G := by
      apply Finset.dvd_gcd
      intro x hx
      have hd : d ∣ (a x).gcd q :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left G q).trans (Finset.gcd_dvd hx)) (Nat.gcd_dvd_right _ _)
      exact (mul_dvd_mul (Finset.gcd_dvd hx) hd).trans
        (dvd_of_eq (reduce_mul (a x) q))
    exact Nat.dvd_of_mul_dvd_mul_right dp (h.trans (dvd_of_eq (reduce_mul G q).symm))
  · apply Finset.dvd_gcd
    intro x hx
    exact (reduce_dvd_iff gp).mpr
      ((Finset.gcd_dvd (f := a) hx).trans ((reduce_dvd_iff (ap x)).mp dvd_rfl))

theorem normalized_cards (a : Cell → ℕ) (ap : ∀ x, 0 < a x) (q : ℕ) :
    let G := Finset.univ.gcd a
    let d := G.gcd q
    (∀ x, reduce (a x) q = reduce G q * reduce (a x/G) (q/d)) ∧
      Finset.univ.gcd (fun x => reduce (a x/G) (q/d)) = 1 := by
  dsimp only
  let G := Finset.univ.gcd a
  let d := G.gcd q
  let E := reduce G q
  let q' := q/d
  let u := fun x => a x/G
  have gp : 0 < G :=
    Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (f := a) (Finset.mem_univ (0,0))) (ap (0,0))
  have gd : E*d = G := reduce_mul _ _
  have qd : q'*d = q := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have gu (x : Cell) : u x * G = a x := Nat.div_mul_cancel (Finset.gcd_dvd (Finset.mem_univ x))
  have ep : 0 < E := Nat.pos_of_dvd_of_pos ⟨d,gd.symm⟩ gp
  have cop : E.Coprime q' := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ gp)
  have one (x : Cell) : reduce (a x) q = E * reduce (u x) q' := by
    have gg : (E*u x).gcd q' = (u x).gcd q' := by
      apply Nat.dvd_antisymm
      · have c := cop.symm.coprime_dvd_left (Nat.gcd_dvd_right (E*u x) q')
        exact Nat.dvd_gcd (c.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
      · exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
    have ag : (E*u x)*d = a x := by rw [mul_comm E, mul_assoc, gd, gu]
    have eq : (a x).gcd q = (u x).gcd q' * d := by
      rw [← ag, ← qd, Nat.gcd_mul_right, gg]
    have pos : 0 < (a x).gcd q := Nat.gcd_pos_of_pos_left _ (ap x)
    apply mul_right_cancel₀ pos.ne'
    calc
      reduce (a x) q * (a x).gcd q = a x := reduce_mul _ _
      _ = (E * reduce (u x) q') * (a x).gcd q := by
        rw [eq, ← ag]
        calc
          _ = (E*(reduce (u x) q' * (u x).gcd q'))*d := by rw [reduce_mul]
          _ = _ := by ring
  refine ⟨one, ?_⟩
  have h := gcd_reduce a ap q
  simp_rw [one, Finset.gcd_mul_left, normalize_eq] at h
  exact mul_left_cancel₀ ep.ne' (h.trans (mul_one E).symm)

theorem normalized_product (a : Cell → ℕ) (ap : ∀ x, 0 < a x) (q : ℕ) :
    let G := Finset.univ.gcd a
    (∏ x, reduce (a x) q) =
      (reduce G q)^9 * ∏ x, reduce (a x/G) (q/(G.gcd q)) := by
  dsimp only
  rw [show (∏ x, reduce (a x) q) =
      ∏ x, reduce (Finset.univ.gcd a) q *
        reduce (a x/(Finset.univ.gcd a)) (q/((Finset.univ.gcd a).gcd q)) from
    Finset.prod_congr rfl (fun x _ => (normalized_cards a ap q).1 x)]
  simp [Finset.prod_mul_distrib]

private theorem gcd_mul_lcm {n : ℕ} (np : 0 < n) (a b : Cell → ℕ)
    (e : ∀ x, a x*b x=n) :
    Finset.univ.gcd a * Finset.univ.lcm b = n := by
  let G := Finset.univ.gcd a
  let L := Finset.univ.lcm b
  have az (x : Cell) : 0 < a x :=
    Nat.pos_of_dvd_of_pos ⟨b x, (e x).symm⟩ np
  have bz (x : Cell) : 0 < b x :=
    Nat.pos_of_dvd_of_pos ⟨a x, by rw [mul_comm, e x]⟩ np
  have gp : 0 < G :=
    Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (f := a) (Finset.mem_univ (0,0))) (az (0,0))
  have Ln : L ∣ n := Finset.lcm_dvd fun x _ => ⟨a x, by rw [mul_comm, e x]⟩
  have cL : (n/L)*L=n := Nat.div_mul_cancel Ln
  have cp : 0 < n/L := Nat.pos_of_dvd_of_pos ⟨L, cL.symm⟩ np
  have Gn : G ∣ n := (Finset.gcd_dvd (Finset.mem_univ (0,0))).trans ⟨b (0,0),(e (0,0)).symm⟩
  have Gd : G*(n/G)=n := by rw [mul_comm, Nat.div_mul_cancel Gn]
  have hcg : n/L ∣ G := by
    apply Finset.dvd_gcd
    intro x hx
    exact (complement_dvd (bz x).ne' cp.ne' ((e x).trans cL.symm)).mpr (Finset.dvd_lcm hx)
  have hld : L ∣ n/G := by
    apply Finset.lcm_dvd
    intro x hx
    exact (complement_dvd (bz x).ne' gp.ne' ((e x).trans Gd.symm)).mp (Finset.gcd_dvd hx)
  have hgc : G ∣ n/L :=
    (complement_dvd (Nat.pos_of_dvd_of_pos Ln np).ne' gp.ne' (cL.trans Gd.symm)).mpr hld
  change G*L=n
  rwa [← Nat.dvd_antisymm hcg hgc]

def weight (g : Grid ℤ) (x : Cell) : ℕ := (weighted g x.1 x.2).natAbs

def complement (g : Grid ℤ) (x : Cell) : ℕ :=
  (omitted g x.1 x.2 * diag (cof g) x.1 x.2 * anti (cof g) x.1 x.2).natAbs

def gapSquare (g : Grid ℤ) : ℕ := (SixGaps.gapProduct g).natAbs^2

def jointComplement (g : Grid ℤ) : ℕ := Finset.univ.lcm (complement g)

noncomputable def credit (g : Grid ℤ) (S : Finset ℕ) : ℕ :=
  (minorCommon g * previous g S).natAbs

theorem weight_complement {g : Grid ℤ} (hg : SortedRootGrid g) (x : Cell) :
    weight g x * complement g x = gapSquare g := by
  have e := omitted_times_gapBlock g x.1 x.2
  have key : weighted g x.1 x.2 *
      (omitted g x.1 x.2 * diag (cof g) x.1 x.2 * anti (cof g) x.1 x.2) =
      (SixGaps.gapProduct g)^2 := by
    rw [← e]
    unfold weighted normBlock gapBlock diag anti omitted
    calc
      _ = (vertical g x.1 * horizontal g x.2)^2 *
          ((cof g (next x.1) (next x.2) * faceNorm g (next x.1) (next x.2)) *
           (cof g (next x.1) (prev x.2) * faceNorm g (next x.1) (prev x.2)) *
           (cof g (prev x.1) (next x.2) * faceNorm g (prev x.1) (next x.2)) *
           (cof g (prev x.1) (prev x.2) * faceNorm g (prev x.1) (prev x.2))) := by ring
      _ = _ := by simp only [cof_norm hg]; ring
  simpa only [weight, complement, gapSquare, Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs key

private theorem gapSquare_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0 < gapSquare g := by
  unfold gapSquare
  exact pow_pos (Int.natAbs_pos.mpr (ResidualGapProduct.gapProduct_pos hg).ne') _

private theorem normCommon_natAbs (g : Grid ℤ) :
    (normCommon g).natAbs = Finset.univ.gcd (weight g) := by
  rfl

theorem joint_complement {g : Grid ℤ} (hg : SortedRootGrid g) :
    (normCommon g).natAbs * jointComplement g = gapSquare g := by
  rw [normCommon_natAbs]
  exact gcd_mul_lcm (gapSquare_pos hg) _ _ (weight_complement hg)

private theorem reduce_complement {a b q n : ℕ} (e : a*b=n) :
    reduce a q * n.gcd (q*b) = n := by
  rw [← e, Nat.gcd_mul_right, ← mul_assoc, reduce_mul]

private theorem cofactor_reduce {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    (cofactor g S).natAbs = reduce (normCommon g).natAbs (credit g S) := by
  rw [cofactor_exact hg S]
  simp [WholeSquareGapRemainder.remainder, reduce, credit, Int.gcd,
    Int.natAbs_ediv_of_nonneg (normCommon_pos hg).le]

theorem cofactor_card_gcd {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    Finset.univ.gcd (fun x => reduce (weight g x) (credit g S)) = (cofactor g S).natAbs := by
  rw [cofactor_reduce hg, normCommon_natAbs]
  exact gcd_reduce _ (fun x => Nat.pos_of_dvd_of_pos
    ⟨_,(weight_complement hg x).symm⟩ (gapSquare_pos hg)) _

theorem cofactor_complement {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    (cofactor g S).natAbs * (gapSquare g).gcd (credit g S * jointComplement g) = gapSquare g := by
  rw [cofactor_reduce hg]
  exact reduce_complement (joint_complement hg)

/-- The complementary block lcm and the pivot-minor gcd recover exactly
the ordinary determinant credit on the six gaps. -/
theorem complementary_credit_exact {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    (gapSquare g).gcd (credit g S * jointComplement g) =
      (SixGaps.gapProduct g).natAbs *
        (SixGaps.gapProduct g).natAbs.gcd (((Matrix.of g).det * previous g S).natAbs) := by
  let d := (SixGaps.gapProduct g).natAbs
  let D := (Matrix.of g).det.natAbs
  let G := (normCommon g).natAbs
  let T := (minorCommon g).natAbs
  let L := jointComplement g
  let J := (previous g S).natAbs
  have dp : 0 < d := Int.natAbs_pos.mpr (ResidualGapProduct.gapProduct_pos hg).ne'
  have e : D*G=d*T := by simpa only [Int.natAbs_mul] using congrArg Int.natAbs (gap_joint hg)
  have f : G*L=d^2 := joint_complement hg
  have tl : T*L=D*d := by
    apply mul_left_cancel₀ dp.ne'
    calc
      d*(T*L) = (d*T)*L := by ring
      _ = D*(d^2) := by rw [← e, mul_assoc, f]
      _ = d*(D*d) := by ring
  have q : credit g S * L = (D*J)*d := by
    change (minorCommon g * previous g S).natAbs * L = _
    rw [Int.natAbs_mul]
    change (T*J)*L = _
    calc
      _ = (T*L)*J := by ring
      _ = _ := by rw [tl]; ring
  rw [q, Int.natAbs_mul]
  change (d^2).gcd ((D*J)*d) = d*(d.gcd (D*J))
  rw [pow_two, Nat.gcd_mul_right, mul_comm]

theorem card_credit_lcm {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) :
    Finset.univ.lcm (fun x => (gapSquare g).gcd (credit g S * complement g x)) =
      (gapSquare g).gcd (credit g S * jointComplement g) := by
  have h := gcd_mul_lcm (gapSquare_pos hg) _ _
    (fun x : Cell => reduce_complement (q := credit g S) (weight_complement hg x))
  rw [cofactor_card_gcd hg S] at h
  exact mul_left_cancel₀ (Int.natAbs_pos.mpr (WholeSquareCubicCofactor.pos hg S).ne').ne'
    (h.trans (cofactor_complement hg S).symm)

theorem bound_iff {g : Grid ℤ} (hg : SortedRootGrid g) (S : Finset ℕ) (M : ℕ) :
    (cofactor g S).natAbs ≤ M ↔
      gapSquare g ≤ M * (gapSquare g).gcd (credit g S * jointComplement g) := by
  have gp : 0 < (gapSquare g).gcd (credit g S * jointComplement g) :=
    Nat.gcd_pos_of_pos_left _ (gapSquare_pos hg)
  constructor
  · intro h
    exact (cofactor_complement hg S).symm.le.trans (Nat.mul_le_mul_right _ h)
  · intro h
    exact Nat.le_of_mul_le_mul_right ((cofactor_complement hg S).le.trans h) gp

theorem normalized_complement {g : Grid ℤ} (hg : SortedRootGrid g) (x : Cell) :
    weight g x / (normCommon g).natAbs = jointComplement g / complement g x := by
  have hc : complement g x ∣ jointComplement g := Finset.dvd_lcm (Finset.mem_univ x)
  have hw : (normCommon g).natAbs ∣ weight g x := by
    rw [normCommon_natAbs]
    exact Finset.gcd_dvd (Finset.mem_univ x)
  have hd : (weight g x / (normCommon g).natAbs) * (normCommon g).natAbs = weight g x :=
    Nat.div_mul_cancel hw
  have bpos : 0 < complement g x :=
    Nat.pos_of_dvd_of_pos ⟨weight g x, by rw [mul_comm, weight_complement hg]⟩ (gapSquare_pos hg)
  have gp : 0 < (normCommon g).natAbs := Int.natAbs_pos.mpr (normCommon_pos hg).ne'
  apply mul_right_cancel₀ (mul_ne_zero gp.ne' bpos.ne')
  calc
    _ = gapSquare g := by rw [← mul_assoc, hd, weight_complement hg]
    _ = _ := by
      rw [mul_left_comm, Nat.div_mul_cancel hc]
      exact (joint_complement hg).symm

theorem maximal_credit_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) :
    DeterminantCredit.credit S g ∣
      DeterminantCredit.credit (WholeSquareUncreditedGap.maximalEligible g) g := by
  classical
  let d := SixGaps.gapProduct g
  let F := d.natAbs.primeFactors
  have pos : 0 < d := ResidualGapProduct.gapProduct_pos hg
  have eq : DeterminantCredit.credit S g =
      ∏ p ∈ S ∩ F, (p : ℤ)^padicValInt p d := by
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hx
    have nd : ¬ (p : ℤ) ∣ d := by
      intro pd
      have pn : p ∣ d.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr pd
      exact hx (Finset.mem_inter.mpr ⟨hp, Nat.mem_primeFactors.mpr
        ⟨(hs p hp).1, pn, Int.natAbs_ne_zero.mpr pos.ne'⟩⟩)
    rw [padicValInt.eq_zero_of_not_dvd nd, pow_zero]
  rw [eq]
  apply DeterminantCredit.combine_primes _ (fun p h => (hs p (Finset.mem_inter.mp h).1).1)
  intro p h
  obtain ⟨hp,hf⟩ := Finset.mem_inter.mp h
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hf, (hs p hp).2⟩)

theorem maximal_cofactor_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) :
    cofactor g (WholeSquareUncreditedGap.maximalEligible g) ∣ cofactor g S := by
  let S' := WholeSquareUncreditedGap.maximalEligible g
  have hd : credit g S ∣ credit g S' := by
    unfold credit previous
    apply Int.natAbs_dvd_natAbs.mpr
    exact mul_dvd_mul (dvd_refl _) (mul_dvd_mul (dvd_refl _)
      (mul_dvd_mul (dvd_refl _) (maximal_credit_dvd hg hs)))
  apply Int.natAbs_dvd_natAbs.mp
  rw [cofactor_reduce hg, cofactor_reduce hg]
  have gp : 0 < (normCommon g).natAbs := Int.natAbs_pos.mpr (normCommon_pos hg).ne'
  apply (reduce_dvd_iff gp).mpr
  exact ((reduce_dvd_iff gp).mp (dvd_refl (reduce (normCommon g).natAbs (credit g S)))).trans
    (mul_dvd_mul hd (dvd_refl _))

/-- On a full grid the signed transversal edge is the pivot cube times its
two complementary signed gaps. -/
theorem pivot_edge {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) :
    (g i j * diag g i j)^3 - (g i j * anti g i j)^3 =
      - (g i j)^3 * omitted g i j := by
  rw [mul_pow, mul_pow, ← mul_sub]
  have e : diag g i j ^ 3 - anti g i j ^ 3 = cof g i j * faceNorm g i j := by
    unfold cof faceNorm WholeSquareUncreditedGapNorm.quad
    ring
  rw [e, cof_norm hg, omitted, mul_neg, neg_mul]

theorem ninth_product {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∏ i, ∏ j, ((g i j * diag g i j)^3 - (g i j * anti g i j)^3)) =
      -((∏ i, ∏ j, g i j) * SixGaps.gapProduct g)^3 := by
  simp_rw [pivot_edge hg]
  rw [← omitted_times_gapBlock g 0 0]
  simp only [Fin.prod_univ_three, omitted, gapBlock, next_zero, prev_zero]
  ring

#print axioms gcd_reduce
#print axioms normalized_cards
#print axioms normalized_product
#print axioms weight_complement
#print axioms joint_complement
#print axioms cofactor_card_gcd
#print axioms cofactor_complement
#print axioms complementary_credit_exact
#print axioms card_credit_lcm
#print axioms bound_iff
#print axioms normalized_complement
#print axioms maximal_credit_dvd
#print axioms maximal_cofactor_dvd
#print axioms pivot_edge
#print axioms ninth_product

end OMA.SemiMagicCubes.WholeSquareFaceNormChartMinimum
