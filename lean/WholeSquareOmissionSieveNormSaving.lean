import WholeSquareOmissionSieve
import WholeSquareNumeratorNormMedian

/-! The common omission factor shares the primitive norm saving on both axes. -/
namespace OMA.SemiMagicCubes.WholeSquareOmissionSieveNormSaving

open ResearchClaims WholeSquareOmittedGapAxis WholeSquareOmittedGapNumerator
open WholeSquareOmissionSieve (common_exact)
open WholeSquareQuarticNumerator (weight)
open WholeSquareNumeratorNormMedian (u gap_balance norm_balance)
open WholeSquarePhasePartition (d q n s c N0)
open WholeSquarePairContentHeight (rootSteps)
open WholeSquareLineContentHeight (allRootSteps)
open scoped BigOperators

def gapPacket (g : Grid ℤ) (i : Fin 3) : ℤ := (n g i : ℤ)^2 * (s g i : ℤ)

def axisPacket (g : Grid ℤ) : ℤ := ∏ i, gapPacket g i

private theorem packet_pos {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    0 < gapPacket g i := by
  have gp := (ResidualGapProduct.gap_pos hg i).1
  have gd : u g i≠0 := WholeSquarePhasePartition.gcdThree_ne_zero (WholeSquarePhasePartition.pair_nz hg i 0).1
  have h := congrArg (fun z : ℕ => (z:ℤ)) (gap_balance hg i)
  push_cast at h
  rw [abs_of_nonneg gp.le] at h
  have pos : 0 < SixGaps.gap g i ^ 2 * (u g i : ℤ) :=
    mul_pos (pow_pos gp _) (by exact_mod_cast Nat.pos_of_ne_zero gd)
  have dn : 0 ≤ ∏ j, (d g i j : ℤ) := Finset.prod_nonneg (fun _ _ => Int.natCast_nonneg _)
  apply pos_of_mul_pos_right _ dn
  change 0 < (∏ j, (d g i j : ℤ)) * ((n g i:ℤ)^2*(s g i:ℤ))
  have hp : 0 < (∏ j, (d g i j : ℤ)) * (n g i:ℤ)^2 * (s g i:ℤ) := h ▸ pos
  simpa only [mul_assoc] using hp

private theorem axis_pos {g : Grid ℤ} (hg : SortedRootGrid g) : 0<axisPacket g :=
  Finset.prod_pos fun i _ => packet_pos hg i

private def groupSteps (g : Grid ℤ) (i : Fin 3) : ℤ := ∏ j, (d g i j : ℤ)

private theorem group_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    (SixGaps.gap g i)^2 ∣ groupSteps g i*gapPacket g i := by
  refine ⟨u g i, ?_⟩
  have e := congrArg (fun z : ℕ => (z:ℤ)) (gap_balance hg i)
  push_cast at e
  simpa only [abs_of_nonneg (ResidualGapProduct.gap_pos hg i).1.le,
    groupSteps,gapPacket,mul_assoc] using e.symm

private theorem steps_factor {g : Grid ℤ} (hg : SortedRootGrid g) :
    (∏ i, groupSteps g i)=allRootSteps g := by
  simp only [groupSteps,WholeSquarePhasePartition.d_cast hg]
  exact Fin.prod_univ_three _

/-- Either pair of distinct gaps on the omission axis pays for the fourth
power of its content. All three groups occur on the opposite axis. -/
theorem common_packet_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {i j : Fin 3} (ij : i≠j) :
    common g ∣ gapPacket g i*gapPacket g j*axisPacket (SixGaps.transpose g) := by
  let t := SixGaps.transpose g
  let A := axisContent g
  let B : ℤ := ∏ r, SixGaps.gap t r
  let C := gapPacket g i*gapPacket g j*axisPacket t
  let P := groupSteps g i*groupSteps g j*(∏ k, groupSteps t k)
  have ad (k : Fin 3) : A ∣ SixGaps.gap g k := ⟨axisPart g k,(axis_factor g k).symm⟩
  have q (k : Fin 3) : A^2∣groupSteps g k*gapPacket g k :=
    (pow_dvd_pow_of_dvd (ad k) 2).trans (group_dvd hg k)
  have a : ∏ k, groupSteps t k * gapPacket t k =
      (∏ k, groupSteps t k)*axisPacket t := Finset.prod_mul_distrib
  have bd : B^2∣(∏ k, groupSteps t k)*axisPacket t := by
    change (∏ k, SixGaps.gap t k)^2 ∣ _
    rw [←a,←Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun k _ => group_dvd (AxialSearch.transpose_grid hg) k
  have h : A^4*B^2 ∣ P*C := by
    rw [show A^4=A^2*A^2 by ring]
    calc
      _ ∣ ((groupSteps g i*gapPacket g i)*(groupSteps g j*gapPacket g j))*
          ((∏ k, groupSteps t k)*axisPacket t) := mul_dvd_mul (mul_dvd_mul (q i) (q j)) bd
      _ = _ := by dsimp [P,C]; ring
  have pp : P∣rootSteps g := by
    have d : groupSteps g i*groupSteps g j∣allRootSteps g := by
      rw [←steps_factor hg]
      have h := Finset.prod_sdiff (s₁:=({i,j}:Finset (Fin 3))) (f:=groupSteps g)
        (Finset.subset_univ _)
      rw [Finset.prod_pair ij] at h
      rw [←h]
      exact dvd_mul_left _ _
    exact mul_dvd_mul d (dvd_of_eq (steps_factor (AxialSearch.transpose_grid hg)))
  have ap : 0<A^4*B^2 := by
    have h : 0<A := Int.natCast_pos.mpr
      (Int.gcd_pos_of_ne_zero_left _ (ResidualGapProduct.gap_pos hg 0).1.ne')
    have q : 0<B := Finset.prod_pos fun k _ =>
      (ResidualGapProduct.gap_pos (AxialSearch.transpose_grid hg) k).1
    positivity
  rw [common_exact hg]
  apply (remainder_dvd ap).mpr
  exact h.trans (mul_dvd_mul (pp.trans (dvd_mul_left _ _)) (dvd_refl _))

theorem common_cubed_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    (common g)^3∣(axisPacket g)^2*(axisPacket (SixGaps.transpose g))^3 := by
  have a := common_packet_dvd hg (by decide : (0:Fin 3)≠1)
  have b := common_packet_dvd hg (by decide : (0:Fin 3)≠2)
  have c := common_packet_dvd hg (by decide : (1:Fin 3)≠2)
  let T := axisPacket (SixGaps.transpose g)
  calc
    _ = common g*common g*common g := by ring
    _ ∣ (gapPacket g 0*gapPacket g 1*T)*(gapPacket g 0*gapPacket g 2*T)*
        (gapPacket g 1*gapPacket g 2*T) := mul_dvd_mul (mul_dvd_mul a b) c
    _ = _ := by rw [show axisPacket g=gapPacket g 0*gapPacket g 1*gapPacket g 2 from
      Fin.prod_univ_three _]; ring

private theorem axis_upper {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) :
    (16*g 2 2)*(axisPacket g)^20<(3*(g 2 2)^2)^120 := by
  let Z := g 2 2
  let Q : ℤ := ∏ i, ∏ j, (q g i j : ℤ)
  let N : ℤ := ∏ i, (n g i : ℤ)
  let B := 3*Z^2
  let F := axisPacket g
  have zp : 0<Z := hg.2.1 2 2
  have top (i j : Fin 3) : g i j ≤ Z :=
    ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))
  have qc (i j : Fin 3) : (q g i j : ℤ) ≤ B := by
    rw [WholeSquarePhasePartition.q_cast hg]
    let a := (SixGapSharpness.indexPair i).1
    let b := (SixGapSharpness.indexPair i).2
    change g a j^2+g a j*g b j+g b j^2 ≤ 3*Z^2
    nlinarith only [pow_le_pow_left₀ (hg.2.1 a j).le (top a j) 2,
      pow_le_pow_left₀ (hg.2.1 b j).le (top b j) 2,
      mul_le_mul (top a j) (top b j) (hg.2.1 b j).le zp.le]
  have Qcap : Q ≤ B^9 := by
    calc
      _ ≤ ∏ _i : Fin 3, ∏ _j : Fin 3, B := Finset.prod_le_prod
        (fun i _ => Finset.prod_nonneg fun j _ => Int.natCast_nonneg _)
        (fun i _ => Finset.prod_le_prod (fun j _ => Int.natCast_nonneg _) (fun j _ => qc i j))
      _ = _ := by simp only [Fin.prod_univ_three]; ring
  have Fcap : F^2≤Q*N := by
    unfold F axisPacket Q N
    rw [←Finset.prod_pow,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun i _ => sq_nonneg _)
    intro i _
    have eq := congrArg (fun x : ℕ => (x:ℤ)) (norm_balance hg i)
    push_cast at eq
    change _ = (gapPacket g i)^2*((c g i / u g i : ℕ):ℤ) at eq
    have un : u g i≠0 := WholeSquarePhasePartition.gcdThree_ne_zero (WholeSquarePhasePartition.pair_nz hg i 0).1
    have uc : u g i∣c g i :=
      (Nat.gcd_dvd_left _ _).trans ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _))
    have co : u g i ≤ c g i := by
      have ab : (d g i 0).gcd (d g i 1)≠0 := Nat.gcd_ne_zero_left (WholeSquarePhasePartition.pair_nz hg i 0).1
      have ae : (d g i 0).gcd (d g i 2)≠0 := Nat.gcd_ne_zero_left (WholeSquarePhasePartition.pair_nz hg i 0).1
      have be : (d g i 1).gcd (d g i 2)≠0 := Nat.gcd_ne_zero_left (WholeSquarePhasePartition.pair_nz hg i 1).1
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero (WholeSquarePhasePartition.lcmThree_ne_zero ab ae be)) uc
    have low : 1≤c g i/u g i := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero un)).mpr
      (by simpa only [one_mul] using co)
    have one : (1:ℤ)≤((c g i / u g i:ℕ):ℤ) := by exact_mod_cast low
    calc
      _ = (gapPacket g i)^2*1 := by rw [mul_one]
      _ ≤ (gapPacket g i)^2*((c g i/u g i:ℕ):ℤ) := mul_le_mul_of_nonneg_left one (sq_nonneg _)
      _ = _ := eq.symm
  have Ng : N=WholeSquareRootPairSieve.axisNormPart g := by
    have h := WholeSquarePhaseSize.norm_certificate_eq g
    change (N0 g:ℤ)=WholeSquareRootPairSieve.axisNormPart g at h
    simpa only [N,N0,Nat.cast_prod] using h
  have Ncap : 16*Z*N^10 < B^30 := by
    rw [Ng]
    have h := WholeSquareRootPairSieve.axis_norm_height hg prim
    rwa [show (27*Z^6)^10=B^30 by dsimp [B]; ring] at h
  have nn : 0≤N := Finset.prod_nonneg fun _ _ => Int.natCast_nonneg _
  have Bp : 0<B := by dsimp [B]; positivity
  have p := pow_le_pow_left₀ (sq_nonneg F)
    (Fcap.trans (mul_le_mul_of_nonneg_right Qcap nn)) 10
  calc
    _ = 16*Z*(F^2)^10 := by dsimp [F,Z]; ring
    _ ≤ 16*Z*(B^9*N)^10 := mul_le_mul_of_nonneg_left p (by positivity)
    _ = (16*Z*N^10)*B^90 := by ring
    _ < B^30*B^90 := mul_lt_mul_of_pos_right Ncap (pow_pos Bp _)
    _ = _ := by dsimp [B,Z]; ring

/-- The arithmetic saving on each axis also applies to the common factor,
with no restriction on the support of the partial gap depths. -/
theorem primitive_common_height {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) :
    16^5*(common g)^60 < 3^600*(g 2 2)^1195 := by
  let Z := g 2 2
  let B := 3*Z^2
  let A := axisPacket g
  let T := axisPacket (SixGaps.transpose g)
  let C := common g
  have zp : 0<Z := hg.2.1 2 2
  have hgT := AxialSearch.transpose_grid hg
  have primT : PrimitiveRoots.Primitive (SixGaps.transpose g) :=
    fun p hp h => prim p hp (fun i j => h j i)
  have a : 16*Z*A^20 < B^120 := axis_upper hg prim
  have b : 16*Z*T^20 < B^120 := axis_upper hgT primT
  have ap := axis_pos hg
  have tp := axis_pos hgT
  have cp := common_pos hg
  have d : C^3≤A^2*T^3 :=
    Int.le_of_dvd (mul_pos (pow_pos ap _) (pow_pos tp _)) (common_cubed_dvd hg)
  have h : C^60≤A^40*T^60 := by
    simpa only [mul_pow,←pow_mul] using pow_le_pow_left₀ (pow_nonneg cp.le _) d 20
  have both : (16*Z*A^20)^2*(16*Z*T^20)^3 < (B^120)^2*(B^120)^3 := by
    exact mul_lt_mul_of_pos
      (pow_lt_pow_left₀ a (by positivity) (by decide))
      (pow_lt_pow_left₀ b (by positivity) (by decide)) (by positivity) (by positivity)
  apply (mul_lt_mul_iff_right₀ (pow_pos zp 5)).mp
  calc
    _ = (16*Z)^5*C^60 := by dsimp [C]; ring
    _ ≤ (16*Z)^5*(A^40*T^60) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (16*Z*A^20)^2*(16*Z*T^20)^3 := by ring
    _ < _ := both
    _ = B^600 := by rw [←pow_mul,←pow_mul,←pow_add]
    _ = (3:ℤ)^600*Z^1200 := by
      change ((3:ℤ)*Z^2)^600 = _
      rw [mul_pow,←pow_mul]
    _ = _ := by
      change _ = Z^5*((3:ℤ)^600*Z^1195)
      rw [mul_left_comm (Z^5) ((3:ℤ)^600),←pow_add]

#print axioms common_packet_dvd
#print axioms common_cubed_dvd
#print axioms primitive_common_height

end OMA.SemiMagicCubes.WholeSquareOmissionSieveNormSaving
