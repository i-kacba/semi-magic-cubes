import WholeSquareQuarticSquareCover
import WholeSquareUnramifiedWidthCover

/-! Integral crossed-gap carriers and the exact exceptional step credit. -/
namespace OMA.SemiMagicCubes.WholeSquareQuarticCrossedCredit

open ResearchClaims WholeSquareMixedMinor WholeSquarePairContentHeight
open WholeSquareQuarticSquareCover (chart least_cover)
open WholeSquareQuarticReadingDenominators (residual_depth)
open WholeSquareGapRemainder (remainder complementary_dvd)
open WholeSquarePhasePartition (factorization_natAbs)
open WholeSquareBlackboard (padicValInt_pow)

def starB (a b c d : ℤ) := (b-a)*(c-b)*(d-b)
def starC (a b c d : ℤ) := (c-a)*(c-b)*(d-c)
def starD (a b c d : ℤ) := (d-a)*(d-b)*(d-c)

def starLcm (a b c d : ℤ) :=
  (starB a b c d).natAbs.lcm ((starC a b c d).natAbs.lcm (starD a b c d).natAbs)

/-- Every common multiple of the three stars carries the perpendicular gap gcd. -/
theorem crossed_common_multiple {a b c d L : ℤ} (add : a^3+d^3=b^3+c^3)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d)
    (hb : starB a b c d ∣ L) (hc : starC a b c d ∣ L) (hd : starD a b c d ∣ L) :
    (Int.gcd (b^3-a^3) (c^3-a^3):ℤ) ∣ L := by
  let H := b^3-a^3
  let V := c^3-a^3
  let P := (b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c)
  let X := (c-a)*(d-a)*(d-c)
  let Y := (b-a)*(d-a)*(d-b)
  let Z := (b-a)*(c-a)*(c-b)
  let G := (Int.gcd H V:ℤ)
  have nz : P≠0 := by
    dsimp [P]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr ab.symm) (sub_ne_zero.mpr ac.symm)) (sub_ne_zero.mpr ad.symm))
      (sub_ne_zero.mpr bc.symm)) (sub_ne_zero.mpr bd.symm)) (sub_ne_zero.mpr cd.symm)
  have hx : starB a b c d * X = P := by dsimp [starB,X,P]; ring
  have hy : starC a b c d * Y = P := by dsimp [starC,Y,P]; ring
  have hz : starD a b c d * Z = P := by dsimp [starD,Z,P]; ring
  have e : P = H*X-V*Y+(H+V)*Z := by
    have eq : H+V=d^3-a^3 := by dsimp [H,V]; linear_combination -add
    rw [eq]
    dsimp [P,H,V,X,Y,Z]
    ring
  obtain ⟨x,xe⟩ := hb
  obtain ⟨y,ye⟩ := hc
  obtain ⟨z,ze⟩ := hd
  have xL : X*L=x*P := by rw [xe,←hx]; ring
  have yL : Y*L=y*P := by rw [ye,←hy]; ring
  have zL : Z*L=z*P := by rw [ze,←hz]; ring
  have f : L=H*x-V*y+(H+V)*z := by
    apply mul_right_cancel₀ nz
    calc
      L*P = (H*X-V*Y+(H+V)*Z)*L := by rw [←e]; ring
      _ = H*(X*L)-V*(Y*L)+(H+V)*(Z*L) := by ring
      _ = _ := by rw [xL,yL,zL]; ring
  have gh : G ∣ H := Int.gcd_dvd_left _ _
  have gv : G ∣ V := Int.gcd_dvd_right _ _
  rw [f]
  exact dvd_add (dvd_sub (gh.mul_right _) (gv.mul_right _)) ((dvd_add gh gv).mul_right _)

theorem crossed_star_lcm {a b c d : ℤ} (add : a^3+d^3=b^3+c^3)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    (Int.gcd (b^3-a^3) (c^3-a^3):ℤ) ∣ (starLcm a b c d:ℤ) := by
  apply crossed_common_multiple add ab ac ad bc bd cd
  all_goals
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast]
    unfold starLcm
  · exact Nat.dvd_lcm_left _ _
  · exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
  · exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)

abbrev Pair := Fin 3 × Fin 3

def pairGcd (g : Grid ℤ) (q : Pair) : ℕ :=
  Int.gcd (SixGaps.gap g q.1) (SixGaps.gap (SixGaps.transpose g) q.2)

def shared (g : Grid ℤ) : ℕ := Finset.univ.lcm (pairGcd g)

def rectLcm (g : Grid ℤ) (q : Pair) : ℕ :=
  let i := (indexPair q.1).1
  let k := (indexPair q.1).2
  let j := (indexPair q.2).1
  let l := (indexPair q.2).2
  starLcm (g i j) (g i l) (g k j) (g k l)

def pooled (g : Grid ℤ) : ℕ := Finset.univ.lcm (rectLcm g)

theorem shared_dvd_pooled {g : Grid ℤ} (hg : SortedRootGrid g) : shared g ∣ pooled g := by
  apply Finset.lcm_dvd
  intro q hq
  apply Dvd.dvd.trans _ (Finset.dvd_lcm hq : rectLcm g q ∣ pooled g)
  let i := (indexPair q.1).1
  let k := (indexPair q.1).2
  let j := (indexPair q.2).1
  let l := (indexPair q.2).2
  have pair_ne (t : Fin 3) : (indexPair t).1≠(indexPair t).2 := by fin_cases t <;> decide
  have ik : i≠k := pair_ne q.1
  have jl : j≠l := pair_ne q.2
  have H : g i l^3-g i j^3=SixGaps.gap (SixGaps.transpose g) q.2 := by
    change g i l^3-g i j^3=g 0 l^3-g 0 j^3
    linarith only [AxialSearch.rectangle hg i 0 j l]
  have V : g k j^3-g i j^3=SixGaps.gap g q.1 := by
    change g k j^3-g i j^3=g k 0^3-g i 0^3
    linarith only [AxialSearch.rectangle hg i k j 0]
  have d := crossed_star_lcm (a:=g i j) (b:=g i l) (c:=g k j) (d:=g k l)
    (by linarith only [AxialSearch.rectangle hg i k j l])
    (fun e => jl (hg.1 e).2) (fun e => ik (hg.1 e).1) (fun e => ik (hg.1 e).1)
    (fun e => ik (hg.1 e).1) (fun e => ik (hg.1 e).1) (fun e => jl (hg.1 e).2)
  rw [H,V,Int.gcd_comm] at d
  exact Int.ofNat_dvd.mp d

private theorem pair_pos {g : Grid ℤ} (hg : SortedRootGrid g) (q : Pair) : 0<pairGcd g q :=
  Int.gcd_pos_of_ne_zero_left _ (ResidualGapProduct.gap_pos hg q.1).1.ne'

theorem shared_positive {g : Grid ℤ} (hg : SortedRootGrid g) : 0<shared g :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun q _ => (pair_pos hg q).ne')

theorem shared_square_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    (shared g:ℤ)^2 ∣ SixGaps.gapProduct g := by
  let d := SixGaps.gapProduct g
  have dn := Int.natAbs_ne_zero.mpr (ResidualGapProduct.gapProduct_pos hg).ne'
  have two (q : Pair) : pairGcd g q ^ 2 ∣ d.natAbs := by
    have a : (pairGcd g q:ℤ) ∣ SixGaps.gap g q.1 := Int.gcd_dvd_left _ _
    have b : (pairGcd g q:ℤ) ∣ SixGaps.gap (SixGaps.transpose g) q.2 := Int.gcd_dvd_right _ _
    have x := a.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ q.1))
    have y := b.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ q.2))
    have z : ((pairGcd g q:ℤ)^2) ∣ d := by rw [pow_two]; exact mul_dvd_mul x y
    simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr z
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow,Int.natAbs_natCast]
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (shared_positive hg).ne') dn).mp
  intro p
  have h (q : Pair) : 2*(pairGcd g q).factorization p ≤ d.natAbs.factorization p := by
    have e := ((Nat.factorization_le_iff_dvd (pow_ne_zero _ (pair_pos hg q).ne') dn).mpr (two q)) p
    simpa only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] using e
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,shared,
    Finset.factorization_lcm (fun q _ => (pair_pos hg q).ne')]
  change 2*(Finset.univ.sup fun q : Pair => (pairGcd g q).factorization p) ≤ d.natAbs.factorization p
  have cap : (Finset.univ.sup fun q : Pair => (pairGcd g q).factorization p) ≤ d.natAbs.factorization p/2 :=
    Finset.sup_le fun q _ => by have e := h q; omega
  omega

theorem least_unscaled {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {h s : ℕ} (hh : 0<h) (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) :
    IsLeast {V : ℤ | 0<V ∧ WholeSquareQuarticNumerator.numerator g 1 ∣ V^2} (chart g h).num := by
  simpa only [WholeSquareQuarticReadingDenominators.splitNumerator,
    WholeSquareQuarticNumeratorWidth.remove_three hg prim 18] using least_cover hg hh sf J

theorem full_depth {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {h s : ℕ} (hh : 0<h) (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s)
    (p : ℕ) [pp : Fact p.Prime] :
    padicValInt p (chart g h).num = padicValInt p (SixGaps.gapProduct g) -
      (padicValInt p (minor g) + padicValInt p (Matrix.of g).det +
        padicValInt p (rootSteps g)/2) := by
  rw [WholeSquareQuarticSquareCover.depth hg hh sf J p]
  by_cases e : p=3
  · subst p
    have fit := WholeSquareRamifiedNumerator.full_fit hg prim
    change 2*padicValInt 3 (SixGaps.gapProduct g) ≤ padicValInt 3 (rootSteps g) +
      2*(padicValInt 3 (minor g)+padicValInt 3 (Matrix.of g).det) at fit
    omega
  · have u : ¬ (p:ℤ)∣3 := fun d =>
      e ((Nat.prime_dvd_prime_iff_eq pp.out Nat.prime_three).mp (by exact_mod_cast d))
    rw [padicValInt.eq_zero_of_not_dvd u, mul_zero, zero_add]

/-- The least correction needed in the cubed upper bound. -/
def correction (g : Grid ℤ) (h : ℕ) : ℤ :=
  remainder ((chart g h).num^3*rootSteps g) ((SixGaps.gapProduct g)^3)

private theorem num_pos {g : Grid ℤ} (hg : SortedRootGrid g) {h : ℕ} (hh : 0<h) :
    0 < (chart g h).num := by
  apply Rat.num_pos.mpr
  rw [chart,Rat.divInt_eq_div]
  exact div_pos (by exact_mod_cast ResidualGapProduct.gapProduct_pos hg)
    (by exact_mod_cast WholeSquareQuarticSquareCover.scale_pos hg hh)

/-- A prime contributes exactly once if the single step is unpaid, and
contributes zero in every other case, including primes off the cover. -/
theorem correction_depth {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {h s : ℕ} (hh : 0<h)
    (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) (p : ℕ) [pp : Fact p.Prime] :
    padicValInt p (correction g h) =
      if padicValInt p (rootSteps g)=1 ∧
        padicValInt p (minor g)+padicValInt p (Matrix.of g).det=0 then 1 else 0 := by
  let A := (chart g h).num
  let D := SixGaps.gapProduct g
  let j := rootSteps g
  have ap : 0<A := num_pos hg hh
  have dp : 0<D := ResidualGapProduct.gapProduct_pos hg
  have jp : 0<j := WholeSquareRamifiedCofactor.steps_pos hg
  have sc := WholeSquareQuarticSquareCover.upper_divisibility hg hh sf J
  have asc := full_depth hg prim hh sf J p
  change padicValInt p A = padicValInt p D - (_ + _ + padicValInt p j/2) at asc
  have gc : 0 < (Int.gcd A s : ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (s:ℤ) ap.ne'
  have dvd := ((Nat.factorization_le_iff_dvd
    (Int.natAbs_ne_zero.mpr (mul_pos (pow_pos ap 3) jp).ne')
    (Int.natAbs_ne_zero.mpr (mul_pos (pow_pos dp 3) gc).ne')).mpr
      (Int.natAbs_dvd_natAbs.mpr sc)) p
  rw [factorization_natAbs, factorization_natAbs,
    padicValInt.mul (pow_ne_zero _ ap.ne') jp.ne',
    padicValInt.mul (pow_ne_zero _ dp.ne') gc.ne',
    padicValInt_pow ap.ne',padicValInt_pow dp.ne'] at dvd
  have sn : (s:ℤ)≠0 := by exact_mod_cast sf.ne_zero
  have gs : padicValInt p (Int.gcd A s:ℤ) =
      min (padicValInt p A) (padicValInt p (s:ℤ)) := by
    rw [padicValInt.of_nat,←Nat.factorization_def _ pp.out]
    change (A.natAbs.gcd (s:ℤ).natAbs).factorization p = _
    rw [Nat.factorization_gcd (Int.natAbs_ne_zero.mpr ap.ne') (Int.natAbs_ne_zero.mpr sn),
      Finsupp.inf_apply,factorization_natAbs,factorization_natAbs]
  rw [gs] at dvd
  change 3*padicValInt p A+padicValInt p j ≤ 3*padicValInt p D+
    min (padicValInt p A) (padicValInt p (s:ℤ)) at dvd
  change padicValInt p (remainder (A^3*j) (D^3)) =
    if padicValInt p j=1 ∧
      padicValInt p (minor g)+padicValInt p (Matrix.of g).det=0 then 1 else 0
  rw [residual_depth (mul_pos (pow_pos ap 3) jp) (pow_ne_zero _ dp.ne'),
    padicValInt.mul (pow_ne_zero _ ap.ne') jp.ne',padicValInt_pow ap.ne',padicValInt_pow dp.ne']
  by_cases az : padicValInt p A=0
  · have off : ¬ (padicValInt p j=1 ∧
        padicValInt p (minor g)+padicValInt p (Matrix.of g).det=0) := by
      rintro ⟨j1,w0⟩
      omega
    rw [if_neg off]
    omega
  · split <;> omega

theorem corrected_budget {g : Grid ℤ} (hg : SortedRootGrid g) {h : ℕ} (hh : 0<h) {E : ℤ} :
    (chart g h).num^3*rootSteps g ∣ (SixGaps.gapProduct g)^3*E ↔ correction g h ∣ E := by
  let a := (chart g h).num^3*rootSteps g
  let b := (SixGaps.gapProduct g)^3
  have ap : 0<a := mul_pos (pow_pos (num_pos hg hh) 3) (WholeSquareRamifiedCofactor.steps_pos hg)
  change a ∣ b*E ↔ remainder a b ∣ E
  refine ⟨complementary_dvd ap,?_⟩
  intro d
  have e : remainder a b*(Int.gcd a b:ℤ)=a := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  rw [←e,mul_comm b E]
  exact mul_dvd_mul d (Int.gcd_dvd_right _ _)

/-- Allocate the determinant and step credit to the crossed factor first,
then charge its exact remainder to the other gaps. -/
theorem split_depth (x y t : ℕ) : x+y-t = (x-t)+(y-(t-x)) := by omega

private theorem remainder_pos {x t : ℤ} (xp : 0<x) : 0<remainder x t := by
  have f : remainder x t*(Int.gcd x t:ℤ)=x := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  exact pos_of_mul_pos_left (f.symm ▸ xp) (by positivity)

private theorem eq_of_depth {x y : ℤ} (xp : 0<x) (yp : 0<y)
    (e : ∀ p : ℕ, p.Prime → padicValInt p x = padicValInt p y) : x=y := by
  have f : x.natAbs.factorization=y.natAbs.factorization := by
    ext p
    by_cases pp : p.Prime
    · let : Fact p.Prime := ⟨pp⟩
      rw [factorization_natAbs,factorization_natAbs]
      exact e p pp
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
  have n := Nat.factorization_inj (Int.natAbs_ne_zero.mpr xp.ne')
    (Int.natAbs_ne_zero.mpr yp.ne') f
  have ee := congrArg (fun k : ℕ => (k:ℤ)) n
  simpa only [Int.natAbs_of_nonneg xp.le,Int.natAbs_of_nonneg yp.le] using ee

theorem exact_remainder_split {x y t : ℤ} (xp : 0<x) (yp : 0<y) (tp : 0<t) :
    remainder (x*y) t = remainder x t * remainder y (remainder t x) := by
  have fp : 0<remainder x t := remainder_pos xp
  have gp : 0<remainder t x := remainder_pos tp
  have rp : 0<remainder y (remainder t x) := remainder_pos yp
  apply eq_of_depth (remainder_pos (mul_pos xp yp)) (mul_pos fp rp)
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  rw [residual_depth (mul_pos xp yp) tp.ne',padicValInt.mul xp.ne' yp.ne',
    padicValInt.mul fp.ne' rp.ne',residual_depth xp tp.ne',residual_depth yp gp.ne',
    residual_depth tp xp.ne']
  exact split_depth ..

def unscaledCredit (g : Grid ℤ) (h : ℕ) : ℤ := minor g * (Matrix.of g).det * h

private theorem credit_pos {g : Grid ℤ} (hg : SortedRootGrid g) {h : ℕ} (hh : 0<h) :
    0<unscaledCredit g h :=
  mul_pos (mul_pos (minor_pos_int hg) (RootDeterminant.det_pos_int hg)) (by exact_mod_cast hh)

theorem full_remainder {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {h s : ℕ} (hh : 0<h) (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) :
    (chart g h).num = remainder (SixGaps.gapProduct g) (unscaledCredit g h) := by
  have dp := ResidualGapProduct.gapProduct_pos hg
  apply eq_of_depth (num_pos hg hh) (remainder_pos dp)
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  have hn : (h:ℤ)≠0 := by exact_mod_cast hh.ne'
  have sn : (s:ℤ)≠0 := by exact_mod_cast sf.ne_zero
  have sd : padicValInt p (s:ℤ)≤1 := by
    rw [padicValInt.of_nat,←Nat.factorization_def _ hp]
    exact sf.natFactorization_le_one p
  have d := congrArg (padicValInt p) J
  rw [padicValInt.mul (pow_ne_zero _ hn) sn,padicValInt_pow hn] at d
  rw [full_depth hg prim hh sf J p,residual_depth dp (credit_pos hg hh).ne']
  unfold unscaledCredit
  rw [padicValInt.mul (mul_ne_zero (minor_pos_int hg).ne' (RootDeterminant.det_pos_int hg).ne') hn,
    padicValInt.mul (minor_pos_int hg).ne' (RootDeterminant.det_pos_int hg).ne']
  omega

/-- Carry both the least exceptional correction and the exact crossed
cancellation to the residual axial product. -/
theorem combined_budget {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {h s : ℕ} (hh : 0<h) (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s)
    {C U : ℤ} (cp : 0<C) (up : 0<U) (fact : SixGaps.gapProduct g=C^2*U) :
    let T := unscaledCredit g h
    let F := remainder (C^2) T
    let R := remainder U (remainder T (C^2))
    (chart g h).num=F*R ∧
      R^3*rootSteps g ∣ U^3*(Int.gcd (C^2) T:ℤ)^3*correction g h := by
  dsimp only
  let T := unscaledCredit g h
  let F := remainder (C^2) T
  let R := remainder U (remainder T (C^2))
  let I := (Int.gcd (C^2) T:ℤ)
  have e : (chart g h).num=F*R := by
    rw [full_remainder hg prim hh sf J,fact]
    exact exact_remainder_split (pow_pos cp 2) up (credit_pos hg hh)
  refine ⟨e,?_⟩
  have fi : F*I=C^2 := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have q := (corrected_budget hg hh).mpr (dvd_refl (correction g h))
  rw [e,fact,←fi] at q
  have f : F^3*(R^3*rootSteps g) ∣ F^3*(U^3*I^3*correction g h) := by
    convert q using 1 <;> ring
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (remainder_pos (pow_pos cp 2)).ne')).mp f

theorem shared_budget {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {h s : ℕ} (hh : 0<h) (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) :
    let C : ℤ := shared g
    let U := SixGaps.gapProduct g/C^2
    let T := unscaledCredit g h
    let R := remainder U (remainder T (C^2))
    (chart g h).num = remainder (C^2) T*R ∧
      R^3*rootSteps g ∣ U^3*(Int.gcd (C^2) T:ℤ)^3*correction g h := by
  let C : ℤ := shared g
  let U := SixGaps.gapProduct g/C^2
  have cp : 0<C := by
    change (0:ℤ)<(shared g:ℤ)
    exact_mod_cast shared_positive hg
  have e : C^2*U=SixGaps.gapProduct g := Int.mul_ediv_cancel' (shared_square_dvd hg)
  have up : 0<U := pos_of_mul_pos_right (e.symm ▸ ResidualGapProduct.gapProduct_pos hg)
    (pow_nonneg cp.le _)
  exact combined_budget hg prim hh sf J cp up e.symm

theorem correction_dvd_old {g : Grid ℤ} (hg : SortedRootGrid g)
    {h s : ℕ} (hh : 0<h) (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) :
    correction g h ∣ (Int.gcd (chart g h).num s:ℤ) :=
  (corrected_budget hg hh).mp (WholeSquareQuarticSquareCover.upper_divisibility hg hh sf J)

theorem correction_dvd_steps {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {h s : ℕ} (hh : 0<h)
    (sf : Squarefree s) (J : rootSteps g = (h:ℤ)^2*s) :
    correction g h ∣ rootSteps g := by
  have a : (chart g h).num ∣ SixGaps.gapProduct g := by
    rw [full_remainder hg prim hh sf J]
    exact ⟨_,(Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)).symm⟩
  exact (corrected_budget hg hh).mp (mul_dvd_mul (pow_dvd_pow_of_dvd a 3) (dvd_refl _))

theorem corrected_upper {g : Grid ℤ} (hg : SortedRootGrid g) {h : ℕ} (hh : 0<h) :
    (chart g h).num^3*rootSteps g ≤ (SixGaps.gapProduct g)^3*correction g h := by
  have ap := mul_pos (pow_pos (num_pos hg hh) 3) (WholeSquareRamifiedCofactor.steps_pos hg)
  have ep : 0<correction g h := remainder_pos ap
  exact Int.le_of_dvd (mul_pos (pow_pos (ResidualGapProduct.gapProduct_pos hg) 3) ep)
    ((corrected_budget hg hh).mpr (dvd_refl _))

/-- The residual norm budget has exactly the original valuation slack. -/
theorem same_slack (x u t : ℕ) :
    u + min x t - (u - (t-x)) = min (x+u) t := by omega

#print axioms crossed_star_lcm
#print axioms shared_dvd_pooled
#print axioms shared_positive
#print axioms shared_square_dvd
#print axioms least_unscaled
#print axioms full_depth
#print axioms correction_depth
#print axioms corrected_budget
#print axioms split_depth
#print axioms exact_remainder_split
#print axioms full_remainder
#print axioms combined_budget
#print axioms shared_budget
#print axioms correction_dvd_old
#print axioms correction_dvd_steps
#print axioms corrected_upper
#print axioms same_slack

end OMA.SemiMagicCubes.WholeSquareQuarticCrossedCredit
