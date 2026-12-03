import WholeSquarePredictionWeights

/-! Moving integer nodes at the critical width, with nine large denominators. -/
namespace OMA.SemiMagicCubes.WholeSquarePredictionMoving

open ResearchClaims PrimitiveRoots WholeSquareMixedMinor WholeSquarePredictionFrames
  WholeSquarePredictionWeights
open scoped BigOperators

attribute [local simp] Matrix.cons_val_two Matrix.head_cons Matrix.tail_cons

def nodes (n : ℤ) : Grid ℤ :=
  ![![n^3, n^3+6*n^2+54*n+540, n^3+12*n^2+36*n-2700],
    ![n^3+2*n^2+6*n-70, n^3+8*n^2+36*n+470, n^3+14*n^2-6*n-2050],
    ![n^3+4*n^2+36*n-56, n^3+10*n^2+42*n+340, n^3+16*n^2-24*n-1604]]

private def lead (i j : Fin 3) : ℤ := 2*(i.val:ℤ)+6*(j.val:ℤ)

private theorem deviation {n : ℤ} (hn : 1000 ≤ n) (i j : Fin 3) :
    |nodes n i j - n^3 - lead i j*n^2| ≤ 100*n := by
  rw [abs_le]
  fin_cases i <;> fin_cases j <;> norm_num [nodes,lead]
  all_goals first | (constructor <;> nlinarith only [hn]) | omega

theorem nodes_order {n : ℤ} (hn : 1000 ≤ n) :
    (nodes n).Injective2 ∧ (∀ i j, 0 < nodes n i j) ∧
      (∀ i, StrictMono (nodes n i)) ∧ (∀ j, StrictMono fun i => nodes n i j) := by
  have strict {i j k l : Fin 3} (h : lead i j < lead k l) : nodes n i j < nodes n k l := by
    have a := (abs_le.mp (deviation hn i j)).2
    have b := (abs_le.mp (deviation hn k l)).1
    have diff : (lead i j+1)*n^2 ≤ lead k l*n^2 :=
      mul_le_mul_of_nonneg_right (by omega) (sq_nonneg n)
    nlinarith only [a,b,diff,mul_pos (show 0 < n by omega) (show 0 < n-200 by omega)]
  have pos (i j : Fin 3) : 0 < nodes n i j := by
    have a := (abs_le.mp (deviation hn i j)).1
    have p : 0 ≤ lead i j * n^2 := by unfold lead; positivity
    have nq : 0 < n := by omega
    have ns : 0 < n^2-100 := by
      have h := mul_pos nq (show 0 < n-100 by omega)
      nlinarith only [h,hn]
    have q := mul_pos nq ns
    nlinarith only [a,p,q]
  refine ⟨?_,pos,?_,?_⟩
  · intro i k j l e
    rcases lt_trichotomy (lead i j) (lead k l) with h | h | h
    · exact False.elim ((strict h).ne e)
    · have inj : ∀ i j k l, lead i j=lead k l → i=k ∧ j=l := by decide
      exact inj i j k l h
    · exact False.elim ((strict h).ne e.symm)
  · intro i j k h
    apply strict
    unfold lead
    have h' : (j.val:ℤ) < k.val := by exact_mod_cast h
    omega
  · intro j i k h
    apply strict
    unfold lead
    have h' : (i.val:ℤ) < k.val := by exact_mod_cast h
    omega

theorem nodes_primitive {n : ℤ} (odd : Odd n) : Primitive (nodes n) := by
  intro p hp all
  have prime := Nat.prime_iff_prime_int.mp hp
  have np : (p:ℤ) ∣ n := prime.dvd_of_dvd_pow (show (p:ℤ) ∣ n^3 from all 0 0)
  have h70 : (p:ℤ) ∣ (70:ℤ) := by
    have e : n*(n^2+2*n+6)-nodes n 1 0=70 := by norm_num [nodes]; ring
    rw [←e]
    exact dvd_sub (np.mul_right _) (all 1 0)
  have h56 : (p:ℤ) ∣ (56:ℤ) := by
    have e : n*(n^2+4*n+36)-nodes n 2 0=56 := by norm_num [nodes]; ring
    rw [←e]
    exact dvd_sub (np.mul_right _) (all 2 0)
  have h540 : (p:ℤ) ∣ (540:ℤ) := by
    have e : nodes n 0 1-n*(n^2+6*n+54)=540 := by norm_num [nodes]; ring
    rw [←e]
    exact dvd_sub (all 0 1) (np.mul_right _)
  have h14 : (p:ℤ) ∣ (14:ℤ) := dvd_sub h70 h56
  have h8 : (p:ℤ) ∣ (8:ℤ) := dvd_sub h540 (h14.mul_right 38)
  have h2 : (p:ℤ) ∣ (2:ℤ) := dvd_sub (h8.mul_right 2) h14
  obtain ⟨k,hk⟩ := odd
  exact prime.not_dvd_one (show (p:ℤ) ∣ (1:ℤ) from
    (show n-2*k=1 by omega) ▸ dvd_sub np (h2.mul_right k))

theorem nodes_minor (n : ℤ) : minor (nodes n)=103680 := by
  norm_num [minor,m,nodes]
  ring

def rowWidth (i : Fin 3) : ℤ := ![2,4,2] i
def colWidth (j : Fin 3) : ℤ := ![6,12,6] j

theorem nodes_coeff {n : ℤ} (hn : 1000 ≤ n) (i j : Fin 3) :
    18*rowWidth i*colWidth j*n ≤ 10*coeff (nodes n) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [coeff,WholeSquareMixedDivisors.rect,WholeSquareLocalGapContent.box,
      WholeSquareLocalGapContent.Corners.mixed,indexPair,nodes,rowWidth,colWidth] <;> nlinarith only [hn]

private theorem coeff_ge_n {n : ℤ} (hn : 1000 ≤ n) (i j : Fin 3) :
    n ≤ coeff (nodes n) i j := by
  have r := (show ∀ i, 2 ≤ rowWidth i by decide) i
  have c := (show ∀ j, 6 ≤ colWidth j by decide) j
  have product : 12 ≤ rowWidth i*colWidth j :=
    mul_le_mul r c (by decide) (by linarith only [r])
  have p := mul_le_mul_of_nonneg_right product (show 0 ≤ 18*n by omega)
  nlinarith only [nodes_coeff hn i j,p,hn]

private theorem nodes_le_den {n : ℤ} (hn : 1000 ≤ n) (i j : Fin 3) :
    coeff (nodes n) i j ≤ 103680*(den (nodes n) i j : ℤ) := by
  let T := coeff (nodes n) i j
  have tc : n ≤ T := coeff_ge_n hn i j
  have tp : 0 < T := by omega
  let G := Int.gcd T (minor (nodes n))
  let B := den (nodes n) i j
  have e : B*G=T.natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have gd : G ∣ (minor (nodes n)).natAbs := Nat.gcd_dvd_right _ _
  have gc : G ≤ 103680 := Nat.le_of_dvd (by decide) (by simpa [nodes_minor] using gd)
  have eq : (B:ℤ)*(G:ℤ)=T := by
    have ec := congrArg (fun x : ℕ => (x:ℤ)) e
    simp only [Nat.cast_mul] at ec
    rwa [Int.natAbs_of_nonneg tp.le] at ec
  have ge : (G:ℤ) ≤ 103680 := by exact_mod_cast gc
  change T ≤ 103680*(B:ℤ)
  calc
    T = (B:ℤ)*G := eq.symm
    _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left ge (Int.natCast_nonneg B)

theorem nodes_den {n : ℤ} (hn : 1000 ≤ n) (i j : Fin 3) :
    n ≤ 103680*(den (nodes n) i j : ℤ) := by
  exact (coeff_ge_n hn i j).trans (nodes_le_den hn i j)

theorem nodes_denominator_gcd {n : ℤ} (hn : 1000 ≤ n) :
    Finset.univ.gcd (fun p : Cell => den (nodes n) p.1 p.2)=1 := by
  apply denominator_gcd
  intro i j
  exact (show 0 < n by omega).trans_le (coeff_ge_n hn i j)

theorem nodes_span {n : ℤ} (hn : 1000 ≤ n) :
    15*n^2 ≤ nodes n 2 2-nodes n 0 0 ∧ nodes n 2 2-nodes n 0 0 ≤ 16*n^2 := by
  norm_num [nodes]
  constructor <;> nlinarith only [hn,mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-100 by omega)]

/-- All four cube defects lose the five highest powers of the parameter. -/
theorem nodes_cube_defect {n : ℤ} (hn : 1000 ≤ n) (i j : Fin 2) :
    |nodes n i.succ j.succ^3 + nodes n 0 0^3 - nodes n i.succ 0^3 -
      nodes n 0 j.succ^3| ≤ 17000000000*n^4 := by
  have one : 1 ≤ n := by omega
  have p0 : 1 ≤ n^4 := one_le_pow₀ one
  have p1 : n ≤ n^4 := by simpa using pow_le_pow_right₀ one (show 1 ≤ 4 by decide)
  have p2 : n^2 ≤ n^4 := pow_le_pow_right₀ one (by decide)
  have p3 : n^3 ≤ n^4 := pow_le_pow_right₀ one (by decide)
  have q2 : 0 ≤ n^2 := sq_nonneg n
  have q3 : 0 ≤ n^3 := pow_nonneg (by omega) _
  have q4 : 0 ≤ n^4 := pow_nonneg (by omega) _
  fin_cases i <;> fin_cases j <;> simp [nodes] <;> ring_nf <;> rw [abs_le] <;>
    constructor <;> linarith only [hn,p0,p1,p2,p3,q2,q3,q4]

/-- The first interior cubic defect is strictly negative. -/
theorem nodes_not_additive {n : ℤ} (hn : 1000 ≤ n) : ¬ SixGaps.AdditiveCubes (nodes n) := by
  intro h
  have e : nodes n 1 1^3+nodes n 0 0^3-nodes n 1 0^3-nodes n 0 1^3 =
      -(53298000+23470200*n+2865600*n^2+570384*n^3+59760*n^4) := by
    norm_num [nodes]
    ring
  have p : 0 < 53298000+23470200*n+2865600*n^2+570384*n^3+59760*n^4 := by
    have np : 0 < n := by omega
    positivity
  linarith only [e,p,h 1 1]

/-- The model is close to the exact real cube-root surface at every
interior node, with error of order at most the inverse square of the parameter. -/
theorem nodes_real_error {n : ℤ} (hn : 1000 ≤ n) (i j : Fin 2) {z : ℝ} (zp : 0 ≤ z)
    (cube : z^3=(nodes n i.succ 0 : ℝ)^3+(nodes n 0 j.succ : ℝ)^3-(n:ℝ)^9) :
    (n:ℝ)^2*|(nodes n i.succ j.succ : ℝ)-z| ≤ 17000000000 := by
  let v : ℝ := nodes n i.succ j.succ
  let t : ℝ := n
  have tp : 0 < t := by dsimp [t]; exact_mod_cast (show 0 < n by omega)
  obtain ⟨_,_,row,col⟩ := nodes_order hn
  have min : t^3 ≤ v := by
    have a := (col 0).monotone (Fin.zero_le i.succ)
    have b := (row i.succ).monotone (Fin.zero_le j.succ)
    have h : n^3 ≤ nodes n i.succ j.succ := a.trans b
    change (n:ℝ)^3 ≤ (nodes n i.succ j.succ : ℝ)
    exact_mod_cast h
  have vp : 0 ≤ v := (pow_nonneg tp.le 3).trans min
  have lim : |v^3-z^3| ≤ 17000000000*t^4 := by
    have old := nodes_cube_defect hn i j
    have cast : |v^3+(t^3)^3-(nodes n i.succ 0 : ℝ)^3-(nodes n 0 j.succ : ℝ)^3| ≤ 17000000000*t^4 := by
      unfold v t
      exact_mod_cast old
    have e : v^3-z^3 = v^3+(t^3)^3-(nodes n i.succ 0 : ℝ)^3-(nodes n 0 j.succ : ℝ)^3 := by
      rw [cube]
      dsimp [t]
      ring
    rwa [e]
  have sq := pow_le_pow_left₀ (pow_nonneg tp.le 3) min 2
  have bound : t^6 ≤ v^2+v*z+z^2 := by
    nlinarith only [sq,mul_nonneg vp zp,sq_nonneg z]
  have exact' : |v^3-z^3|=|v-z| *(v^2+v*z+z^2) := by
    have nn : 0 ≤ v^2+v*z+z^2 := (pow_nonneg tp.le 6).trans bound
    rw [show v^3-z^3=(v-z)*(v^2+v*z+z^2) by ring, abs_mul, abs_of_nonneg nn]
  have h := (mul_le_mul_of_nonneg_left bound (abs_nonneg (v-z))).trans (exact'.symm ▸ lim)
  change t^2*|v-z| ≤ 17000000000
  apply le_of_mul_le_mul_left _ (pow_pos tp 4)
  nlinarith only [h]

private theorem row_gap {n : ℤ} (hn : 1000 ≤ n) (i : Fin 3) :
    (27*n^8)*rowWidth i ≤ 10*SixGaps.gap (nodes n) i := by
  have np : 0 ≤ n := by omega
  have h : ∀ i, 9*rowWidth i*n^2 ≤ 10*(nodes n (indexPair i).2 0-nodes n (indexPair i).1 0) := by
    intro i
    fin_cases i <;> norm_num [rowWidth,indexPair,nodes] <;> nlinarith only
      [hn,mul_nonneg np (show 0 ≤ n-1000 by omega)]
  obtain ⟨_,_,_,col⟩ := nodes_order hn
  have ord : ∀ i : Fin 3, (indexPair i).1 < (indexPair i).2 := by decide
  have lo : n^3 ≤ nodes n (indexPair i).1 0 := (col 0).monotone (Fin.zero_le _)
  have c := cube_gap_ge (pow_nonneg np 3) lo ((col 0) (ord i)).le
  have t := mul_le_mul_of_nonneg_left (h i) (show 0 ≤ 3*n^6 by positivity)
  change (27*n^8)*rowWidth i ≤ 10*(nodes n (indexPair i).2 0^3-nodes n (indexPair i).1 0^3)
  nlinarith only [t,c]

private theorem col_gap {n : ℤ} (hn : 1000 ≤ n) (j : Fin 3) :
    (27*n^8)*colWidth j ≤ 10*SixGaps.gap (SixGaps.transpose (nodes n)) j := by
  have np : 0 ≤ n := by omega
  have h : ∀ j, 9*colWidth j*n^2 ≤ 10*(nodes n 0 (indexPair j).2-nodes n 0 (indexPair j).1) := by
    intro j
    fin_cases j <;> norm_num [colWidth,indexPair,nodes] <;> nlinarith only
      [hn,mul_nonneg np (show 0 ≤ n-1000 by omega)]
  obtain ⟨_,_,row,_⟩ := nodes_order hn
  have ord : ∀ j : Fin 3, (indexPair j).1 < (indexPair j).2 := by decide
  have lo : n^3 ≤ nodes n 0 (indexPair j).1 := (row 0).monotone (Fin.zero_le _)
  have c := cube_gap_ge (pow_nonneg np 3) lo ((row 0) (ord j)).le
  have t := mul_le_mul_of_nonneg_left (h j) (show 0 ≤ 3*n^6 by positivity)
  change (27*n^8)*colWidth j ≤ 10*(nodes n 0 (indexPair j).2^3-nodes n 0 (indexPair j).1^3)
  nlinarith only [t,c]

private theorem axis_prod {n : ℤ} (np : 0 ≤ n) (l u : Fin 3 → ℤ) (i : Fin 3)
    (p : ∀ k, 0 ≤ u k) (h : ∀ k, (27*n^8)*u k ≤ 10*l k) :
    (27*n^8)^2*(∏ k ∈ Finset.univ.erase i, u k) ≤ 10^2*(∏ k ∈ Finset.univ.erase i, l k) := by
  have cmp := Finset.prod_le_prod (s := Finset.univ.erase i)
    (fun k _ => mul_nonneg (mul_nonneg (by decide : (0:ℤ) ≤ 27) (pow_nonneg np 8)) (p k))
    (fun k _ => h k)
  have size : (Finset.univ.erase i).card=2 := by simp
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,size,mul_pow] using cmp

/-- The model satisfies every weighted lower bound even though the least
root grows cubically and the width grows only quadratically. -/
theorem nodes_weighted {n : ℤ} (hn : 1000 ≤ n) (i j : Fin 3) :
    162*(nodes n 0 0)^17 < 35*(nodes n 2 2)^6*(den (nodes n) i j : ℤ)*weight (nodes n) i j := by
  let U := ∏ k ∈ Finset.univ.erase i, rowWidth k
  let V := ∏ k ∈ Finset.univ.erase j, colWidth k
  let Z := nodes n 2 2
  let T := coeff (nodes n) i j
  let B : ℤ := den (nodes n) i j
  let Q := weight (nodes n) i j
  have np : 0 < n := by omega
  have up : ∀ k, 0 ≤ rowWidth k := by decide
  have vp : ∀ k, 0 ≤ colWidth k := by decide
  have U₁ : rowWidth i*U=16 := by
    dsimp [U]
    rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i),Fin.prod_univ_three]
    decide
  have V₁ : colWidth j*V=432 := by
    dsimp [V]
    rw [Finset.mul_prod_erase _ _ (Finset.mem_univ j),Fin.prod_univ_three]
    decide
  have qe := axis_prod np.le (SixGaps.gap (nodes n)) rowWidth i up (row_gap hn)
  have qf := axis_prod np.le (SixGaps.gap (SixGaps.transpose (nodes n))) colWidth j vp (col_gap hn)
  have qe0 : 0 ≤ (27*n^8)^2*U := mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun k _ => up k)
  have qf0 : 0 ≤ (27*n^8)^2*V := mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun k _ => vp k)
  have q₀ : (27*n^8)^4*U*V ≤ 10^4*Q := by
    have h := mul_le_mul qe qf qf0 (qe0.trans qe)
    unfold Q weight
    nlinarith only [h]
  have tp : 0 ≤ 18*rowWidth i*colWidth j*n :=
    mul_nonneg (mul_nonneg (mul_nonneg (by decide) (up i)) (vp j)) np.le
  have tc : 0 ≤ 10*T := tp.trans (nodes_coeff hn i j)
  have qp : 0 ≤ (27*n^8)^4*U*V := by
    have h := mul_nonneg qe0 qf0
    nlinarith only [h]
  have qpos : 0 ≤ Q := nonneg_of_mul_nonneg_right (qp.trans q₀) (by decide : (0:ℤ) < 10^4)
  have both : 18*27^4*16*432*n^33 ≤ 10^5*T*Q := calc
    _ = (18*rowWidth i*colWidth j*n)*((27*n^8)^4*U*V) := by rw [←U₁,←V₁]; ring
    _ ≤ (10*T)*(10^4*Q) := mul_le_mul (nodes_coeff hn i j) q₀ qp tc
    _ = _ := by ring
  have first : 18*27^4*16*432*n^33 ≤ 10^5*103680*B*Q := by
    exact both.trans (by
      have h := mul_le_mul_of_nonneg_right (nodes_le_den hn i j) qpos
      nlinarith only [h])
  have zx : n^3 ≤ Z := by
    have h := (nodes_span hn).1
    change 15*n^2 ≤ Z-n^3 at h
    nlinarith only [h,sq_nonneg n]
  have power : n^18 ≤ Z^6 := by
    have h := pow_le_pow_left₀ (pow_nonneg np.le 3) zx 6
    nlinarith only [h]
  have pos : 0 ≤ 10^5*103680*B*Q := mul_nonneg
    (mul_nonneg (by decide) (Int.natCast_nonneg (den (nodes n) i j))) qpos
  have final := mul_le_mul first power (pow_nonneg np.le 18) pos
  have num : (162:ℤ)*10^5*103680 < 35*(18*27^4*16*432) := by norm_num
  have gap := mul_lt_mul_of_pos_right num (pow_pos np 51)
  change 162*(n^3)^17 < 35*Z^6*B*Q
  apply lt_of_mul_lt_mul_left (a := (10:ℤ)^5*103680) _ (by decide)
  nlinarith only [final,gap]

/-- The control also passes the previous sixth-power narrow-width test. -/
theorem nodes_prior_floor {n : ℤ} (hn : 1000 ≤ n) :
    let m := nodes n 0 0
    let Z := nodes n 2 2
    let H := Z^3-m^3
    8*(Z-m) ≤ m ∧ 8957952*m^16+180*m^10*H^2 < 5*H^6 := by
  let m := nodes n 0 0
  let Z := nodes n 2 2
  let H := Z^3-m^3
  have hm : m=n^3 := rfl
  have np : 0 < n := by omega
  have mp : 0 < m := hm.symm ▸ pow_pos np 3
  have hz : m ≤ Z := by
    have lo := (nodes_span hn).1
    nlinarith only [lo,sq_nonneg n]
  have zp : 0 < Z := mp.trans_le hz
  have sh : 8*(Z-m) ≤ m := by
    have cap := (nodes_span hn).2
    change Z-m ≤ 16*n^2 at cap
    rw [hm] at cap ⊢
    nlinarith only [cap,mul_nonneg (sq_nonneg n) (show 0 ≤ n-128 by omega)]
  have hL : 45*n^8 ≤ H := by
    have e := cube_gap_ge mp.le le_rfl hz
    have lo : 15*n^2 ≤ Z-m := (nodes_span hn).1
    have q := mul_le_mul_of_nonneg_left lo (show 0 ≤ 3*m^2 by positivity)
    rw [hm] at e q
    dsimp [H]
    rw [hm]
    nlinarith only [e,q]
  have hp : 0 ≤ H := (show 0 ≤ 45*n^8 by positivity).trans hL
  have hU : H ≤ m^3 := by
    have p := pow_le_pow_left₀ (show 0 ≤ 8*Z by positivity) (show 8*Z ≤ 9*m by omega) 3
    change Z^3-m^3 ≤ m^3
    nlinarith only [p,pow_nonneg mp.le 3]
  have pow := pow_le_pow_left₀ (show 0 ≤ 45*n^8 by positivity) hL 6
  have fee := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hU 2)
    (show 0 ≤ 180*m^10 by positivity)
  rw [hm] at fee
  refine ⟨sh,?_⟩
  change 8957952*m^16+180*m^10*H^2 < 5*H^6
  rw [hm]
  nlinarith only [pow,fee,pow_pos np 48]

#print axioms nodes_order
#print axioms nodes_primitive
#print axioms nodes_minor
#print axioms nodes_coeff
#print axioms nodes_den
#print axioms nodes_denominator_gcd
#print axioms nodes_span
#print axioms nodes_cube_defect
#print axioms nodes_not_additive
#print axioms nodes_real_error
#print axioms nodes_weighted
#print axioms nodes_prior_floor

end OMA.SemiMagicCubes.WholeSquarePredictionMoving
