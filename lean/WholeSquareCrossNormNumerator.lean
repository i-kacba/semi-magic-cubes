import WholeSquareCrossNormLine
import WholeSquareCrossNormHeight
import WholeSquareRamifiedNumerator

/-! The two crossed axes sharpen the exact unscaled numerator. -/
namespace OMA.SemiMagicCubes.WholeSquareCrossNormHeight

open ResearchClaims WholeSquareCrossNormCoupling
open WholeSquareNumeratorNormMedian WholeSquareQuarticNumerator WholeSquarePhasePartition
open WholeSquareBlackboard (padicValInt_pow)
open SixGapSharpness (indexPair)
open scoped BigOperators

private abbrev I := Fin 3

private def stepDepth (g : Grid ℤ) (p : ℕ) (i : I) := padicValInt p (u g i:ℤ)
private def normDepth (g : Grid ℤ) (p : ℕ) (i : I) := padicValInt p (n g i:ℤ)

private def surplus (g : Grid ℤ) (p : ℕ) (i j : I) :=
  padicValInt p (boxMinor g i j) - stepDepth g p i - stepDepth (SixGaps.transpose g) p j

private theorem index_le (i : I) : (indexPair i).1 < (indexPair i).2 := by fin_cases i <;> decide

private theorem gcdThree_dvd (a : I → ℕ) (j : I) : gcdThree (a 0) (a 1) (a 2) ∣ a j := by
  unfold gcdThree
  fin_cases j
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  · exact Nat.gcd_dvd_right _ _

private theorem step_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime] (i j : I) :
    (p:ℤ)^stepDepth g p i ∣ g (indexPair i).2 j-g (indexPair i).1 j := by
  rw [←d_cast hg]
  exact (padicValInt_dvd _).trans (Int.ofNat_dvd.mpr (gcdThree_dvd (d g i) j))

private theorem norm_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime] (i j : I) :
    (p:ℤ)^normDepth g p i ∣ Q (g (indexPair i).1 j) (g (indexPair i).2 j) := by
  change _ ∣ g (indexPair i).1 j ^ 2 + g (indexPair i).1 j * g (indexPair i).2 j + g (indexPair i).2 j ^ 2
  rw [←q_cast hg]
  exact (padicValInt_dvd _).trans (Int.ofNat_dvd.mpr (gcdThree_dvd (q g i) j))

private theorem rectangle_balance {g : Grid ℤ} (hg : SortedRootGrid g) (i j : I) :
    g (indexPair i).1 (indexPair j).1 ^ 3 + g (indexPair i).2 (indexPair j).2 ^ 3 =
      g (indexPair i).1 (indexPair j).2 ^ 3 + g (indexPair i).2 (indexPair j).1 ^ 3 := by
  linarith only [AxialSearch.rectangle hg (indexPair i).1 (indexPair i).2 (indexPair j).1 (indexPair j).2]

private theorem boxMinor_le {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime] (i j : I) :
    stepDepth g p i+stepDepth (SixGaps.transpose g) p j ≤ padicValInt p (boxMinor g i j) := by
  let a := (indexPair i).1
  let b := (indexPair i).2
  let c := (indexPair j).1
  let d := (indexPair j).2
  have hn : X (g a c) (g a d) (g b c) (g b d) ≠ 0 := neg_ne_zero.mp (boxMinor_pos hg i j).ne'
  have one := common_step_credit (hg.2.1 a c).ne' (hg.2.1 a d).ne'
      (hg.2.1 b c).ne' (hg.2.1 b d).ne' hn
      (sub_pos.mpr (hg.2.2.1 a (index_le j))).ne' (sub_pos.mpr (hg.2.2.2.1 c (index_le i))).ne'
      (rectangle_balance hg i j)
      (step_dvd (g:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) p j a)
      (step_dvd (g:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) p j b)
      (step_dvd hg p i c) (step_dvd hg p i d)
  simpa only [add_comm, boxMinor, padicValInt, Int.natAbs_neg] using one

private theorem line_pay {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime]
    (away : p ≠ 3) (i : I) :
    normDepth g p i-2*stepDepth g p i ≤ ∑ j, surplus g p i j := by
  let a := (indexPair i).1
  let b := (indexPair i).2
  have mn (j : I) : X (g a (indexPair j).1) (g b (indexPair j).1)
      (g a (indexPair j).2) (g b (indexPair j).2) = -boxMinor g i j := by
    unfold boxMinor X
    dsimp [a,b]
    ring
  have nz (j : I) : X (g a (indexPair j).1) (g b (indexPair j).1)
      (g a (indexPair j).2) (g b (indexPair j).2) ≠ 0 :=
    (mn j).symm ▸ neg_ne_zero.mpr (boxMinor_pos hg i j).ne'
  have cb (j : I) : g a (indexPair j).1 ^ 3 + g b (indexPair j).2 ^ 3 =
      g b (indexPair j).1 ^ 3 + g a (indexPair j).2 ^ 3 :=
    (rectangle_balance hg i j).trans (add_comm _ _)
  simpa only [surplus,mn,padicValInt,Int.natAbs_neg] using
    reduced_line_credit away (g a) (g b) (stepDepth g p i) (normDepth g p i)
      (stepDepth (SixGaps.transpose g) p) (fun j => (hg.2.1 a j).ne') (fun j => (hg.2.1 b j).ne')
      (step_dvd hg p i) (norm_dvd hg p i) nz cb
      (fun j => step_dvd (g:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) p j a)
      (fun j => step_dvd (g:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) p j b)

private theorem transpose_surplus (g : Grid ℤ) (p : ℕ) (i j : I) :
    surplus (SixGaps.transpose g) p j i = surplus g p i j := by
  have eq : boxMinor (SixGaps.transpose g) j i = boxMinor g i j := by
    unfold boxMinor SixGaps.transpose X
    ring
  unfold surplus
  rw [eq]
  change _ - stepDepth (SixGaps.transpose g) p j - stepDepth g p i = _
  omega

private theorem val_prod {ι : Type*} {p : ℕ} [Fact p.Prime] (S : Finset ι) (f : ι → ℤ)
    (nz : ∀ i ∈ S, f i≠0) : padicValInt p (∏ i ∈ S, f i) = ∑ i ∈ S, padicValInt p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have nt : ∀ j ∈ T, f j≠0 := fun j hj => nz j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,padicValInt.mul (nz i (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr nt),ih nt]

private theorem u_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) : 0<(u g i:ℤ) :=
  Int.natCast_pos.mpr (Nat.pos_of_ne_zero (gcdThree_ne_zero (pair_nz hg i 0).1))

private theorem n_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : I) : 0<(n g i:ℤ) :=
  Int.natCast_pos.mpr (Nat.pos_of_ne_zero (gcdThree_ne_zero (pair_nz hg i 0).2))

private theorem both_pos {g : Grid ℤ} (hg : SortedRootGrid g) {f : Grid ℤ → I → ℤ}
    (fp : ∀ {g}, SortedRootGrid g → ∀ i, 0<f g i) : 0<both g f :=
  mul_pos (Finset.prod_pos fun i _ => fp hg i)
    (Finset.prod_pos fun i _ => fp (AxialSearch.transpose_grid hg) i)

private theorem norm_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<allNorms g :=
  both_pos hg fun hf i => Finset.prod_pos fun j _ =>
    Int.natCast_pos.mpr (Nat.pos_of_ne_zero (pair_nz hf i j).2)

private theorem val_both {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime]
    {f : Grid ℤ → I → ℤ} (nz : ∀ {g}, SortedRootGrid g → ∀ i, f g i≠0) :
    padicValInt p (both g f) = (∑ i, padicValInt p (f g i)) +
      ∑ i, padicValInt p (f (SixGaps.transpose g) i) := by
  have a := fun i (_ : i ∈ (Finset.univ : Finset I)) => nz hg i
  have b := fun i (_ : i ∈ (Finset.univ : Finset I)) => nz (g:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) i
  unfold both
  rw [padicValInt.mul (Finset.prod_ne_zero_iff.mpr a) (Finset.prod_ne_zero_iff.mpr b),
    val_prod Finset.univ _ a,val_prod Finset.univ _ b]

private def reducedDepth (g : Grid ℤ) (p : ℕ) : ℕ :=
  (∑ i, (normDepth g p i-2*stepDepth g p i)) +
    ∑ i, (normDepth (SixGaps.transpose g) p i-2*stepDepth (SixGaps.transpose g) p i)

private theorem depth_cover {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime] :
    padicValInt p (normGcds g) ≤ 2*padicValInt p (stepGcds g)+reducedDepth g p := by
  rw [normGcds,stepGcds,val_both hg p (fun hf i => (u_pos hf i).ne'),
    val_both hg p (fun hf i => (n_pos hf i).ne')]
  change _ ≤ 2*((∑ i, stepDepth g p i) + ∑ i, stepDepth (SixGaps.transpose g) p i)+reducedDepth g p
  change (∑ i, normDepth g p i) + (∑ i, normDepth (SixGaps.transpose g) p i) ≤ _
  simp only [reducedDepth,Fin.sum_univ_three]
  omega

private theorem depth_paid {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime] :
    6*padicValInt p (stepGcds g)+(if p=3 then 0 else reducedDepth g p) ≤
      2*padicValInt p (crossMinors g) := by
  let S := ∑ i, ∑ j, surplus g p i j
  have U : padicValInt p (stepGcds g) = (∑ i, stepDepth g p i) + ∑ j, stepDepth (SixGaps.transpose g) p j :=
    val_both hg p (fun hf i => (u_pos hf i).ne')
  have B : padicValInt p (crossMinors g) = ∑ i, ∑ j, padicValInt p (boxMinor g i j) := by
    unfold crossMinors
    rw [val_prod Finset.univ _ (fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => (boxMinor_pos hg i j).ne')]
    exact Finset.sum_congr rfl fun i _ => val_prod Finset.univ _ (fun j _ => (boxMinor_pos hg i j).ne')
  have point (i j : I) : padicValInt p (boxMinor g i j) =
      surplus g p i j + stepDepth g p i + stepDepth (SixGaps.transpose g) p j := by
    have le := boxMinor_le hg p i j
    unfold surplus
    omega
  have A : padicValInt p (crossMinors g)=S+3*padicValInt p (stepGcds g) := by
    rw [B,U]
    unfold S
    simp only [Fin.sum_univ_three,point]
    omega
  have h : (if p=3 then 0 else reducedDepth g p) ≤ 2*S := by
    by_cases ep : p=3
    · simp [ep]
    rw [if_neg ep]
    have v := Finset.sum_le_sum (s:=Finset.univ) fun i _ => line_pay hg p ep i
    have h := Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      line_pay (g:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) p ep j
    simp only [transpose_surplus] at h
    change (∑ j, (normDepth (SixGaps.transpose g) p j-2*stepDepth (SixGaps.transpose g) p j)) ≤ _ at h
    unfold reducedDepth S
    simp only [Fin.sum_univ_three] at v h ⊢
    omega
  omega

private theorem val_gcd {p : ℕ} [Fact p.Prime] {a b : ℤ} (an : a≠0) (bn : b≠0) :
    padicValInt p (Int.gcd a b:ℤ) = min (padicValInt p a) (padicValInt p b) := by
  rw [←factorization_natAbs,Int.natAbs_natCast,Int.gcd,
    Nat.factorization_gcd (Int.natAbs_ne_zero.mpr an) (Int.natAbs_ne_zero.mpr bn),
    Finsupp.inf_apply,factorization_natAbs,factorization_natAbs]

set_option maxHeartbeats 1300000 in
/-- The valuation of the exact numerator and the nine complementary norms
fit into seven copies of the original eighteen norm factors. -/
theorem weighted_whole_divisibility {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    (numerator g 1)^8 * (cancelled g 1)^6 * medianQuotient g * crossNorms g ^ 2 ∣ allNorms g ^ 7 := by
  let N := numerator g 1
  let C := cancelled g 1
  let F := packet g
  let G := normGcds g
  let U := stepGcds g
  let W := allNorms g
  let A := crossMinors g
  let P := crossNorms g
  let D := SixGaps.gapProduct g
  let M := medianQuotient g
  let H := charge g 1
  have posN : 0<N := WholeSquareOmittedGapNumerator.remainder_pos (pow_pos (ResidualGapProduct.gapProduct_pos hg) 2)
  have posF : 0<F := packet_pos hg
  have posG : 0<G := both_pos hg n_pos
  have posU : 0<U := both_pos hg u_pos
  have posW : 0<W := norm_pos hg
  have posA : 0<A := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => boxMinor_pos hg i j
  have posP : 0<P := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => boxNorm_pos hg i j
  have posD : 0<D := ResidualGapProduct.gapProduct_pos hg
  have hn : H≠0 := by
    have k := WholeSquareMixedMinor.minor_pos_int hg
    have d := RootDeterminant.det_pos_int hg
    unfold H charge
    exact mul_ne_zero posU.ne' (pow_ne_zero _ (mul_ne_zero (mul_ne_zero k.ne' d.ne') one_ne_zero))
  have posC : 0<C := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ posF.ne')
  have FNC : N*C=F := by
    have e := numerator_eq hg 1 (by decide)
    rw [one_pow] at e
    unfold N C cancelled F
    rw [e]
    exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have FM : F^2*M=W*G := (full_norm_balance hg).symm
  have mn : M≠0 := by
    intro e
    rw [e,mul_zero] at FM
    exact (mul_ne_zero posW.ne' posG.ne') FM.symm
  have FD : F*D=W*U := norm_step_identity hg
  have AP : A*P=D^3 := cube_budget hg
  have leftNZ : N^8*C^6*M*P^2≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ posN.ne') (pow_ne_zero _ posC.ne')) mn)
      (pow_ne_zero _ posP.ne')
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.factorization_le_iff_dvd
    (Int.natAbs_ne_zero.mpr leftNZ)
    (Int.natAbs_ne_zero.mpr (pow_ne_zero _ posW.ne'))).mp
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  let _ : Fact p.Prime := ⟨hp⟩
  rw [factorization_natAbs,factorization_natAbs,
    padicValInt.mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ posN.ne') (pow_ne_zero _ posC.ne')) mn)
      (pow_ne_zero _ posP.ne'),
    padicValInt.mul (mul_ne_zero (pow_ne_zero _ posN.ne') (pow_ne_zero _ posC.ne')) mn,
    padicValInt.mul (pow_ne_zero _ posN.ne') (pow_ne_zero _ posC.ne'),
    padicValInt_pow posN.ne',padicValInt_pow posC.ne',padicValInt_pow posP.ne',padicValInt_pow posW.ne']
  change 8*padicValInt p N+6*padicValInt p C+padicValInt p M+2*padicValInt p P ≤ 7*padicValInt p W
  have r₁ := congrArg (padicValInt p) FNC
  rw [padicValInt.mul posN.ne' posC.ne'] at r₁
  have r₂ := congrArg (padicValInt p) FM
  rw [padicValInt.mul (pow_ne_zero _ posF.ne') mn,padicValInt_pow posF.ne',
    padicValInt.mul posW.ne' posG.ne'] at r₂
  have r₃ := congrArg (padicValInt p) FD
  rw [padicValInt.mul posF.ne' posD.ne',padicValInt.mul posW.ne' posU.ne'] at r₃
  have r₄ := congrArg (padicValInt p) AP
  rw [padicValInt.mul posA.ne' posP.ne',padicValInt_pow posD.ne'] at r₄
  have uhp : padicValInt p U≤padicValInt p H := by
    unfold H charge
    simp only [mul_one]
    rw [padicValInt.mul posU.ne' (pow_ne_zero _ (mul_ne_zero
      (WholeSquareMixedMinor.minor_pos_int hg).ne' (RootDeterminant.det_pos_int hg).ne'))]
    omega
  have cdp : padicValInt p C=min (padicValInt p F) (padicValInt p H) := val_gcd posF.ne' hn
  have gf : padicValInt p G ≤ padicValInt p F := by
    have gd : G ∣ F := by
      unfold F packet
      exact (dvd_pow_self G (by decide : 2≠0)).mul_right _
    exact ((padicValInt_dvd_iff _ _).mp ((padicValInt_dvd G).trans gd)).resolve_left posF.ne'
  have depthA := depth_paid hg p
  change 6*padicValInt p U+(if p=3 then 0 else reducedDepth g p) ≤ 2*padicValInt p A at depthA
  by_cases e : p=3
  · rw [if_pos e] at depthA
    subst p
    have z : padicValInt 3 N=0 := WholeSquareRamifiedNumerator.valuation_zero hg prim
    omega
  rw [if_neg e] at depthA
  have depthG := depth_cover hg p
  change padicValInt p G≤2*padicValInt p U+reducedDepth g p at depthG
  omega

theorem whole_divisibility {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    (numerator g 1)^8 * crossNorms g ^ 2 ∣ allNorms g ^ 7 := by
  apply Dvd.dvd.trans _ (weighted_whole_divisibility hg prim)
  rw [show (numerator g 1)^8 * (cancelled g 1)^6 * medianQuotient g * crossNorms g ^ 2 =
    ((numerator g 1)^8 * crossNorms g ^ 2)*((cancelled g 1)^6 * medianQuotient g) by ring]
  exact dvd_mul_right _ _

theorem uniform_crossed_upper {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g) :
    (numerator g 1)^8 ≤ 3^126*g 2 2 ^ 180 := by
  have h := Int.le_of_dvd (pow_pos (norm_pos hg) 7) (whole_divisibility hg prim)
  exact height_of_budget hg (by positivity) h

theorem uniform_crossed_weighted_upper {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) :
    (numerator g 1)^8 * (cancelled g 1)^6 * medianQuotient g ≤ 3^126*g 2 2 ^ 180 := by
  apply height_of_budget hg
  · have m : 0 ≤ medianQuotient g := by
      unfold medianQuotient both
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => Int.natCast_nonneg _)
        (Finset.prod_nonneg fun _ _ => Int.natCast_nonneg _)
    positivity
  · exact Int.le_of_dvd (pow_pos (norm_pos hg) 7) (weighted_whole_divisibility hg prim)

#print axioms weighted_whole_divisibility
#print axioms whole_divisibility
#print axioms uniform_crossed_upper
#print axioms uniform_crossed_weighted_upper

end OMA.SemiMagicCubes.WholeSquareCrossNormHeight
