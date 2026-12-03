import WholeSquareNineCornerCharts
import WholeSquareRelativeContentIncidence
import WholeSquareXiaoHesseWeights
import WholeSquareRectangleFamily
import WholeSquareRarityCornerProduct
import WholeSquareAxialHeightBridge

/-! Rectangle heights from shared and private contents, and enumeration by
one axial cubefree twist. -/
namespace OMA.SemiMagicCubes.WholeSquareRectangleContents

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareNineCornerCharts
open WholeSquarePhysicalScale (rowScale colScale crossGcd cell_factors)
open WholeSquareProfileContentInverse (lcm3 rowLCM colLCM)
open WholeSquareXiaoHesseCharge (hesseExcess)
open WholeSquareXiaoHesseWeights (nonattacking weight cellCharge supportedProduct
  product_weights cell_charge_dvd)
open WholeSquareRelativeContentIncidence (sharedEndpoint shared_endpoint_factors rowPairGcd
  rowGapQuotient height_shared_endpoints)
open WholeSquareMixedCubicBand (transpose)
open ThreeRationalTranslates (CubeFree)
open scoped BigOperators

abbrev I := Fin 3
abbrev Cell := I × I

def height (g : Grid ℤ) := (g 2 2).natAbs

def bands (g : Grid ℤ) := (∏ i : I, rowBand g i) * ∏ j : I, colBand g j

def heightMin (g : Grid ℤ) :=
  Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset Cell).Nonempty)
    (fun p => normalizedHeight g p.1 p.2)

private theorem smallest (g : Grid ℤ) (i j : I) : heightMin g ≤ normalizedHeight g i j :=
  Finset.inf'_le _ (Finset.mem_univ (i,j))

private theorem abs_le_height {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    (g i j).natAbs ≤ height g := by
  have q : g i j ≤ g 2 2 :=
    ((hg.1.2.2.1 i).monotone (show j≤2 from Fin.le_last j)).trans
      ((hg.1.2.2.2.1 2).monotone (show i≤2 from Fin.le_last i))
  have p := hg.1.2.1 i j
  have b := hg.1.2.1 2 2
  exact_mod_cast (show ((g i j).natAbs:ℤ) ≤ ((g 2 2).natAbs:ℤ) by
    rwa [Int.natAbs_of_nonneg p.le,Int.natAbs_of_nonneg b.le])

private theorem raw_le_height {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    cornerHeight g i j ≤ height g := by
  unfold cornerHeight
  exact max_le (max_le (abs_le_height hg _ _) (abs_le_height hg _ _))
    (max_le (abs_le_height hg _ _) (abs_le_height hg _ _))

theorem rectangle_scale_weight {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    weight hg (i,j) ∣ (scale g i j)^3 := by
  have cell (r c : I) (hr : r ≠ i) (hc : c ≠ j) :
      weight hg (i,j) ∣ (g r c).natAbs^3 := by
    have mem : (i,j) ∈ Finset.univ.filter (nonattacking (r,c)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,hc⟩
    have dv : weight hg (i,j) ∣ supportedProduct hg (Finset.univ.filter (nonattacking (r,c))) :=
      Finset.dvd_prod_of_mem _ mem
    exact (dv.trans (dvd_mul_left _ _)).trans (cell_charge_dvd hg (r,c))
  have n (r : I) : left r ≠ r ∧ right r ≠ r := by fin_cases r <;> decide
  unfold scale
  rw [←Nat.pow_gcd_pow,←Nat.pow_gcd_pow,←Nat.pow_gcd_pow]
  simp only [Nat.dvd_gcd_iff]
  exact ⟨cell _ _ (n i).1 (n j).1,cell _ _ (n i).1 (n j).2,
    cell _ _ (n i).2 (n j).1,cell _ _ (n i).2 (n j).2⟩

theorem private_scale_weight {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    weight hg (i,j) ∣ (overlap g i j)^3 := by
  have h : weight hg (i,j) ∣ (g i j).natAbs^3 := by
    exact (show weight hg (i,j) ∣ cellCharge hg (i,j) from
      (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)).trans (cell_charge_dvd hg (i,j))
  have d : weight hg (i,j) ∣ (centerFactor g i j)^3 := by
    rw [centerFactor,←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (rectangle_scale_weight hg i j) h
  exact d.trans (pow_dvd_pow_of_dvd ((center_budget hg.1 hg.2 i j).1) 3)

theorem combined_content {g : Grid ℤ} (hg : g∈candidates) :
    hesseExcess hg * bands g ^ 9 ∣ ∏ p : Cell, (scale g p.1 p.2)^3 := by
  classical
  have d (p : Cell) :
      weight hg p * (rowBand g p.1 * colBand g p.2)^3 ∣ (scale g p.1 p.2)^3 := by
    obtain ⟨i,j⟩ := p
    change weight hg (i,j) * (rowBand g i * colBand g j)^3 ∣ scale g i j^3
    have eq : scale g i j^3 = overlap g i j^3 * (rowBand g i * colBand g j)^3 := by
      rw [←(scale_overlap hg.1 hg.2 i j).2,mul_pow,mul_comm]
    rw [eq]
    exact Nat.mul_dvd_mul (private_scale_weight hg i j) (dvd_refl _)
  have f : (∏ x : Cell, weight hg x * (rowBand g x.1*colBand g x.2)^3) ∣
      ∏ x : Cell, scale g x.1 x.2^3 :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => d p)
  rw [Finset.prod_mul_distrib] at f
  change (∏ x : Cell, weight hg x) * _ ∣ _ at f
  have hw : (∏ x : Cell, weight hg x) = hesseExcess hg := product_weights hg
  rw [hw] at f
  have hb : (∏ x : Cell, (rowBand g x.1*colBand g x.2)^3)=bands g^9 := by
    simp [Fintype.prod_prod_type,Fin.prod_univ_three,bands]
    ring
  rwa [hb] at f

theorem simultaneous_height {g : Grid ℤ} (hg : g∈candidates) :
    heightMin g ^ 27 * (hesseExcess hg * bands g^9) ≤ height g^27 := by
  classical
  have pos : 0 < ∏ p : Cell, (scale g p.1 p.2)^3 :=
    Finset.prod_pos fun p _ => pow_pos (scale_pos hg.1 _ _) _
  have bound := Nat.le_of_dvd pos (combined_content hg)
  have term (p : Cell) : (heightMin g)^3*(scale g p.1 p.2)^3 ≤ height g^3 := by
    rw [←mul_pow]
    apply Nat.pow_le_pow_left
    calc
      _ ≤ normalizedHeight g p.1 p.2 * scale g p.1 p.2 :=
        Nat.mul_le_mul_right _ (smallest g _ _)
      _ = cornerHeight g p.1 p.2 := height_restore g _ _
      _ ≤ height g := raw_le_height hg _ _
  have all := Finset.prod_le_prod' (fun p (_ : p ∈ (Finset.univ : Finset Cell)) => term p)
  rw [Finset.prod_mul_distrib,Finset.prod_const, Finset.prod_const] at all
  have sz : (Finset.univ : Finset Cell).card=9 := by decide
  rw [sz,←pow_mul,←pow_mul] at all
  exact (Nat.mul_le_mul_left _ bound).trans all

theorem saturated_height {g : Grid ℤ} (hg : g∈candidates)
    (large : height g^3 < hesseExcess hg) : heightMin g^9 < height g^8 := by
  have zp : 0 < height g := Int.natAbs_pos.mpr (hg.1.2.1 2 2).ne'
  have r (i : I) : 0 < rowBand g i := Nat.gcd_pos_of_pos_left _ (scale_pos hg.1 _ _)
  have ht := WholeSquareSixShiftShared.transposed hg
  have c (j : I) : 0 < colBand g j := Nat.gcd_pos_of_pos_left _ (scale_pos ht.1 _ _)
  have b : 0 < bands g := Nat.mul_pos
    (Finset.prod_pos fun i _ => r i) (Finset.prod_pos fun j _ => c j)
  by_cases zero : heightMin g=0
  · rw [zero,zero_pow (by decide : 9≠0)]
    exact pow_pos zp 8
  have hh : 0 < heightMin g := Nat.pos_of_ne_zero zero
  have l : height g^3 < hesseExcess hg * bands g^9 :=
    large.trans_le (Nat.le_mul_of_pos_right _ (pow_pos b 9))
  have m := (Nat.mul_lt_mul_of_pos_left l (pow_pos hh 27)).trans_le (simultaneous_height hg)
  have n : heightMin g^27 < height g^24 := by
    apply Nat.lt_of_mul_lt_mul_left (a := height g^3)
    calc
      _ = heightMin g^27*height g^3 := by ring
      _ < height g^27 := m
      _ = _ := by ring
  by_contra! h
  have a := Nat.pow_le_pow_left h 3
  rw [←pow_mul,←pow_mul] at a
  exact (not_le_of_gt n) a

def pairContent (g : Grid ℤ) (i k j : I) :=
  (g i j).natAbs.gcd (g k j).natAbs

def pairLCM (g : Grid ℤ) (i k : I) := lcm3 (pairContent g i k)

theorem pair_scale (g : Grid ℤ) (i j : I) :
    scale g i j =
      (pairContent g (left i) (right i) (left j)).gcd
        (pairContent g (left i) (right i) (right j)) := by
  simp only [scale,pairContent,Nat.gcd_assoc,Nat.gcd_left_comm]

theorem pair_lcm_dvd_gap {g : Grid ℤ} (hg : g∈candidates) (i k : I) :
    pairLCM g i k ^ 3 ∣ (g k 0^3-g i 0^3).natAbs := by
  have pair (j : I) : pairContent g i k j^3 ∣ (g k 0^3-g i 0^3).natAbs := by
    apply Int.ofNat_dvd_left.mp
    push_cast
    rw [show g k 0^3-g i 0^3=g k j^3-g i j^3 by linarith only [AxialSearch.rectangle hg.1 i k 0 j]]
    exact dvd_sub (pow_dvd_pow_of_dvd (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right ..)) _)
      (pow_dvd_pow_of_dvd (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left ..)) _)
  unfold pairLCM lcm3
  rw [←Nat.pow_lcm_pow,←Nat.pow_lcm_pow]
  exact Nat.lcm_dvd (pair 0) (Nat.lcm_dvd (pair 1) (pair 2))

theorem class_bound_from_cube_divisor {D d q L Z : ℕ} (d0 : 0<d) (q0 : 0<q)
    (free : CubeFree d) (gap : D=d*q^3) (charge : L^3 ∣ D) (size : D≤Z^3) :
    d * L^3 ≤ Z^3 := by
  have h : L ∣ q := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p n hp pn
    have x : p^(n*3) ∣ d*q^3 := by
      rw [pow_mul,←gap]
      exact (pow_dvd_pow_of_dvd pn 3).trans charge
    have v := (hp.pow_dvd_iff_le_factorization (mul_ne_zero d0.ne' (pow_ne_zero _ q0.ne'))).mp x
    rw [Nat.factorization_mul d0.ne' (pow_ne_zero _ q0.ne'),Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at v
    have f : d.factorization p < 3 := by
      by_contra ht
      exact free p hp.one_lt ((hp.pow_dvd_iff_le_factorization d0.ne').mpr (by omega))
    exact (hp.pow_dvd_iff_le_factorization q0.ne').mpr (by omega)
  exact (Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.le_of_dvd q0 h) 3)).trans (gap ▸ size)

theorem pair_scale_balance {a b c : ℕ} (a0 : 0<a) (b0 : 0<b) (c0 : 0<c) :
    (a.lcm (b.lcm c)) * ((a.gcd b)*(a.gcd c)*(b.gcd c)) =
      (a*b*c)*(a.gcd (b.gcd c)) := by
  have ga := (Nat.gcd_pos_of_pos_left b a0).ne'
  have gb := (Nat.gcd_pos_of_pos_left c a0).ne'
  have gc := (Nat.gcd_pos_of_pos_left c b0).ne'
  have gl := (Nat.gcd_pos_of_pos_left (b.gcd c) a0).ne'
  have ll := Nat.lcm_ne_zero b0.ne' c0.ne'
  apply Nat.eq_of_factorization_eq
    (mul_ne_zero (Nat.lcm_ne_zero a0.ne' ll) (mul_ne_zero (mul_ne_zero ga gb) gc))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero a0.ne' b0.ne') c0.ne') gl)
  intro p
  rw [Nat.factorization_mul (Nat.lcm_ne_zero a0.ne' ll) (mul_ne_zero (mul_ne_zero ga gb) gc),
    Finsupp.add_apply,Nat.factorization_lcm a0.ne' ll,Finsupp.sup_apply,
    Nat.factorization_lcm b0.ne' c0.ne',Finsupp.sup_apply,
    Nat.factorization_mul (mul_ne_zero ga gb) gc,Finsupp.add_apply,
    Nat.factorization_mul ga gb,Finsupp.add_apply,
    Nat.factorization_gcd a0.ne' b0.ne',Nat.factorization_gcd a0.ne' c0.ne',
    Nat.factorization_gcd b0.ne' c0.ne',Finsupp.inf_apply,Finsupp.inf_apply,Finsupp.inf_apply,
    Nat.factorization_mul (mul_ne_zero (mul_ne_zero a0.ne' b0.ne') c0.ne') gl,Finsupp.add_apply,
    Nat.factorization_mul (mul_ne_zero a0.ne' b0.ne') c0.ne',Finsupp.add_apply,
    Nat.factorization_mul a0.ne' b0.ne',Finsupp.add_apply,
    Nat.factorization_gcd a0.ne' gc,Finsupp.inf_apply,Nat.factorization_gcd b0.ne' c0.ne',
    Finsupp.inf_apply]
  omega

private theorem row_dvd (g : Grid ℤ) (i : I) (d : ℕ) :
    d ∣ rowScale g i ↔ ∀ j, d ∣ (g i j).natAbs := by
  simp only [rowScale,WholeSquareArrangementCross.lineContent,
    WholeSquareArrangementCross.row,Nat.dvd_gcd_iff]
  constructor
  · intro h j
    fin_cases j <;> first | exact h.1 | exact h.2.1 | exact h.2.2
  · intro h
    exact ⟨h 0,h 1,h 2⟩

private theorem rowBand_gcd (g : Grid ℤ) (i : I) :
    rowBand g i = (rowScale g (left i)).gcd (rowScale g (right i)) := by
  have n : left i ≠ i ∧ right i ≠ i := by fin_cases i <;> decide
  apply Nat.dvd_antisymm
  · have u := (rowBand_iff g i _).mp (dvd_refl _)
    rw [Nat.dvd_gcd_iff,row_dvd,row_dvd]
    exact ⟨fun j => Int.ofNat_dvd_left.mp (u _ j n.1),fun j => Int.ofNat_dvd_left.mp (u _ j n.2)⟩
  · apply (rowBand_iff g i _).mpr
    intro r j hr
    have a : r=left i ∨ r=right i := by fin_cases i <;> fin_cases r <;> simp_all [left,right,pairIndex,indexPair]
    obtain h|h := a
    · subst r
      exact Int.ofNat_dvd_left.mpr ((row_dvd g _ _).mp (Nat.gcd_dvd_left ..) j)
    · subst r
      exact Int.ofNat_dvd_left.mpr ((row_dvd g _ _).mp (Nat.gcd_dvd_right ..) j)

private theorem band_endpoint {g : Grid ℤ} (hg : g∈candidates) :
    sharedEndpoint g = rowBand g 0 * rowBand g 1 := by
  rw [shared_endpoint_factors hg,rowBand_gcd,rowBand_gcd]
  change (rowScale g 2).gcd (rowScale g 0)*(rowScale g 2).gcd (rowScale g 1) =
    (rowScale g 1).gcd (rowScale g 2)*(rowScale g 0).gcd (rowScale g 2)
  rw [Nat.gcd_comm (rowScale g 2) (rowScale g 0),
    Nat.gcd_comm (rowScale g 2) (rowScale g 1),mul_comm]

private theorem bands_le_scale {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    rowBand g i * colBand g j ≤ scale g i j := by
  apply Nat.le_of_dvd (scale_pos hg.1 i j)
  exact ⟨overlap g i j,(scale_overlap hg.1 hg.2 i j).2.symm⟩

def innerCores (g : Grid ℤ) := crossGcd g 2 2 * crossGcd g 0 1 * crossGcd g 1 0

theorem height_twist_tradeoff {g : Grid ℤ} (hg : g∈candidates) :
    heightMin g^6 * rowGapQuotient g 0 1 * rowGapQuotient (transpose g) 0 1 ≤
      height g^3 * innerCores g^3 := by
  let Z := height g
  let H := heightMin g
  let S := sharedEndpoint g * sharedEndpoint (transpose g)
  let C := innerCores g
  let L := rowGapQuotient g 0 1
  let M := rowGapQuotient (transpose g) 0 1
  have old : Z^3*L*M ≤ (S*C)^3 := by
    simpa [Z,L,M,S,C,height,innerCores,mul_assoc] using (height_shared_endpoints hg).le
  have b : S ≤ scale g 0 0 * scale g 1 1 := by
    dsimp [S]
    rw [band_endpoint hg,band_endpoint (WholeSquareSixShiftShared.transposed hg)]
    change (rowBand g 0*rowBand g 1)*(colBand g 0*colBand g 1) ≤ _
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul (bands_le_scale hg 0 0) (bands_le_scale hg 1 1)
  have h (i j : I) : H * scale g i j ≤ Z := by
    exact ((Nat.mul_le_mul_right _ (smallest g i j)).trans_eq (height_restore g i j)).trans
      (raw_le_height hg i j)
  have s : H^2*S ≤ Z^2 := by
    calc
      _ ≤ H^2*(scale g 0 0*scale g 1 1) := Nat.mul_le_mul_left _ b
      _ = (H*scale g 0 0)*(H*scale g 1 1) := by ring
      _ ≤ Z*Z := Nat.mul_le_mul (h 0 0) (h 1 1)
      _ = Z^2 := by ring
  have z0 : 0 < Z := Int.natAbs_pos.mpr (hg.1.2.1 2 2).ne'
  apply Nat.le_of_mul_le_mul_left _ (pow_pos z0 3)
  calc
    Z^3*(H^6*L*M) = H^6*(Z^3*L*M) := by ring
    _ ≤ H^6*(S*C)^3 := Nat.mul_le_mul_left _ old
    _ = (H^2*S)^3*C^3 := by ring
    _ ≤ (Z^2)^3*C^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left s 3)
    _ = Z^3*(Z^3*C^3) := by ring

section Corner

open WholeSquareXiaoMatching (cross cross_back cross_sums transversalTotal)
open WholeSquareTwistMenuDescent (commonRow commonCol)

def arms {K : Type} [CommRing K] (g : Grid K) (i j : I) : K :=
  g i (left j)*g i (right j)*g (left i) j*g (right i) j

private theorem cross_physical {g : Grid ℤ} (hg : g∈candidates) :
    WholeSquareRarityCornerProduct.Physical (cross g) (g 0 0^3+g 1 1^3+g 2 2^3) := by
  let a : Grid ℚ := fun i j => (g i j : ℚ)^3
  obtain ⟨r,c⟩ := cross_sums (a := a)
    (fun i j => by dsimp [a]; exact_mod_cast (hg.1.2.2.2.2 i j))
  refine ⟨fun i j => hg.1.2.1 _ _,?_,?_,?_⟩
  · intro i k j l h
    obtain ⟨u,v⟩ := hg.1.1 h
    have eqi (a b : I) : commonCol a b-commonRow a b=a := by
      fin_cases a <;> fin_cases b <;> rfl
    have eqj (a b : I) : commonCol a b+commonRow a b=b := by
      fin_cases a <;> fin_cases b <;> rfl
    exact ⟨(eqi i j).symm.trans ((congrArg₂ (· - ·) v u).trans (eqi k l)),
      (eqj i j).symm.trans ((congrArg₂ (· + ·) v u).trans (eqj k l))⟩
  · intro i
    have e : (∑ j : I, ((cross g i j : ℤ) : ℚ)^3)=
        (g 0 0 : ℚ)^3+(g 1 1 : ℚ)^3+(g 2 2 : ℚ)^3 := by
      simpa [cross,transversalTotal,a] using r i
    exact_mod_cast e
  · intro j
    have e : (∑ i : I, ((cross g i j : ℤ) : ℚ)^3)=
        (g 0 0 : ℚ)^3+(g 1 1 : ℚ)^3+(g 2 2 : ℚ)^3 := by
      simpa [cross,transversalTotal,a] using c j
    exact_mod_cast e

private def crossedPositions (i j : I) : Multiset Cell :=
  let r := pairIndex (j-i)
  let c := pairIndex (j+i)
  let a := WholeSquareUnitaryCubes.first
  let b := WholeSquareUnitaryCubes.second
  let loc := fun r c => (commonRow r c, commonCol r c)
  [loc (a r) (a c),loc (a r) (b c),loc (b r) (a c),loc (b r) (b c)]

private theorem cross_arm_positions : ∀ i j,
    crossedPositions i j =
      ([(i,left j),(i,right j),(left i,j),(right i,j)] : Multiset Cell) := by decide +kernel

theorem corner_arms {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    g 2 2^2 < arms g i j := by
  have p := WholeSquareRarityCornerProduct.root_square_lt_product (cross_physical hg)
    (2-2) (2+2) (pairIndex (j-i)) (pairIndex (j+i))
  rw [cross_back] at p
  have e := congrArg (fun s : Multiset Cell => (s.map (fun x => g x.1 x.2)).prod)
    (cross_arm_positions i j)
  have eq : WholeSquareRarityCornerProduct.product (cross g) (pairIndex (j-i)) (pairIndex (j+i)) =
      arms g i j := by
    simpa [crossedPositions,cross,WholeSquareRarityCornerProduct.product,arms,mul_assoc] using e
  rwa [eq] at p

theorem corner_core_arms {g : Grid ℤ} (hg : g∈candidates) (i j : I) :
    height g^2 <
      ((∏ x : I, rowScale g x) * ∏ x : I, colScale g x) *
        (rowScale g i * colScale g j) *
        (crossGcd g i (left j) * crossGcd g i (right j) *
          crossGcd g (left i) j * crossGcd g (right i) j) := by
  have z : height g^2 < (arms g i j).natAbs := by
    have g0 : 0 ≤ g 2 2 := (hg.1.2.1 2 2).le
    have a0 : 0 ≤ arms g i j := by
      unfold arms
      exact mul_nonneg (mul_nonneg (mul_nonneg (hg.1.2.1 _ _).le (hg.1.2.1 _ _).le)
        (hg.1.2.1 _ _).le) (hg.1.2.1 _ _).le
    exact_mod_cast (show ((height g : ℤ)^2) < ((arms g i j).natAbs : ℤ) by
      rw [height,Int.natAbs_of_nonneg g0,Int.natAbs_of_nonneg a0]
      exact corner_arms hg i j)
  refine z.trans_eq ?_
  simp only [arms,Int.natAbs_mul,cell_factors hg.1 hg.2,Fin.prod_univ_three]
  fin_cases i <;> fin_cases j <;> simp [left,right,pairIndex,indexPair] <;> ring

end Corner

section Counting

abbrev Mark := ℚ × ℚ
abbrev Key := WholeSquareRectangleFamily.Corner

def marks (d B : ℕ) : Set Mark :=
  {p | ∃ x y q : ℕ, 0<x ∧ x<y ∧ y≤B ∧ 0<q ∧
    y^3=x^3+d*q^3 ∧ p=((x:ℚ)/q,(y:ℚ)/q)}

def rectangleKey (i k j l : I) (g : Grid ℤ) : Key :=
  ((g i l : ℚ)/g i j,(g k j : ℚ)/g i j,(g k l : ℚ)/g i j)

def marksKey (p : Mark × Mark) : Key :=
  (p.2.1/p.1.1,p.1.2/p.1.1,p.2.2/p.1.1)

theorem rectangle_in_twist_catalogue {g : Grid ℤ} (hg : g∈candidates) {B d q : ℕ}
    (hB : height g≤B) (hq : 0<q) {i k : I} (ik : i<k) (j l : I)
    (gap : g k 0^3-g i 0^3 = (d:ℤ)*(q:ℤ)^3) :
    rectangleKey i k j l g ∈ marksKey '' (marks d B ×ˢ marks d B) := by
  have cast (i j : I) : ((g i j).natAbs:ℚ)=(g i j:ℚ) := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (hg.1.2.1 i j).le]
  have point (j : I) : ((g i j:ℚ)/q,(g k j:ℚ)/q) ∈ marks d B := by
    have x0 := hg.1.2.1 i j
    have y0 := hg.1.2.1 k j
    have xy := hg.1.2.2.2.1 j ik
    have v : g k j^3=g i j^3+(d:ℤ)*(q:ℤ)^3 := by
      linarith only [gap,AxialSearch.rectangle hg.1 i k 0 j]
    refine ⟨(g i j).natAbs,(g k j).natAbs,q,Int.natAbs_pos.mpr x0.ne',?_,
      (abs_le_height hg k j).trans hB,hq,?_,?_⟩
    · exact_mod_cast (show ((g i j).natAbs:ℤ)<((g k j).natAbs:ℤ) by
        rwa [Int.natAbs_of_nonneg x0.le,Int.natAbs_of_nonneg y0.le])
    · exact_mod_cast (show ((g k j).natAbs:ℤ)^3 =
        ((g i j).natAbs:ℤ)^3+(d:ℤ)*(q:ℤ)^3 by
        rwa [Int.natAbs_of_nonneg x0.le,Int.natAbs_of_nonneg y0.le])
    · rw [cast,cast]
  refine ⟨(((g i j:ℚ)/q,(g k j:ℚ)/q),((g i l:ℚ)/q,(g k l:ℚ)/q)),
    ⟨point j,point l⟩,?_⟩
  have nz : (q:ℚ)≠0 := by exact_mod_cast hq.ne'
  simp only [marksKey,rectangleKey,div_div_div_cancel_right₀ nz]

/-- The point-count input is needed on one twist at a time. The transfer
uses the finite catalogue of projective rectangles at any fixed placement. -/
theorem count_twist_keys {T : Set (Grid ℤ)} {B M : ℕ} (D : Finset ℕ)
    (hT : T⊆candidates) (hB : ∀ g∈T, height g≤B)
    {i k : I} (ik : i<k) (j l : I)
    (hg : ∀ g∈T, ∃ d∈D, ∃ q : ℕ, 0<q ∧ g k 0^3-g i 0^3=(d:ℤ)*(q:ℤ)^3)
    (hi : ∀ d∈D, (marks d B).Finite ∧ (marks d B).ncard≤M) :
    (rectangleKey i k j l '' T).Finite ∧
      (rectangleKey i k j l '' T).ncard ≤ D.card*M^2 := by
  classical
  let box (d : ℕ) := marksKey '' (marks d B ×ˢ marks d B)
  have finite (d : ℕ) (hd : d∈D) : (box d).Finite :=
    ((hi d hd).1.prod (hi d hd).1).image _
  have cover : rectangleKey i k j l '' T ⊆ ⋃ d∈D, box d := by
    rintro u ⟨g,gm,rfl⟩
    obtain ⟨d,hd,q,q0,qg⟩ := hg g gm
    exact Set.mem_iUnion₂.mpr ⟨d,hd,rectangle_in_twist_catalogue (hT gm) (hB g gm) q0 ik j l qg⟩
  have f := D.finite_toSet.biUnion fun d hd => finite d hd
  refine ⟨f.subset cover,(Set.ncard_le_ncard cover f).trans ?_⟩
  calc
    _ ≤ ∑ d∈D, (box d).ncard := D.set_ncard_biUnion_le box
    _ ≤ ∑ _d∈D, M^2 := by
      apply Finset.sum_le_sum
      intro d hd
      have e : (box d).ncard ≤ (marks d B ×ˢ marks d B).ncard :=
        Set.ncard_image_le (hs := (hi d hd).1.prod (hi d hd).1)
      rw [Set.ncard_prod] at e
      exact e.trans (by simpa only [pow_two] using Nat.mul_le_mul (hi d hd).2 (hi d hd).2)
    _ = _ := by simp

theorem count_grids_from_twist_keys {T : Set (Grid ℤ)} {B M F : ℕ} (D : Finset ℕ)
    (hT : T⊆candidates) (hB : ∀ g∈T, height g≤B)
    {i k : I} (ik : i<k) (j l : I)
    (hg : ∀ g∈T, ∃ d∈D, ∃ q : ℕ, 0<q ∧ g k 0^3-g i 0^3=(d:ℤ)*(q:ℤ)^3)
    (hi : ∀ d∈D, (marks d B).Finite ∧ (marks d B).ncard≤M)
    (hf : ∀ k₀ ∈ rectangleKey i k j l '' T,
      ({g∈T | rectangleKey i k j l g=k₀} : Set (Grid ℤ)).Finite ∧
      ({g∈T | rectangleKey i k j l g=k₀} : Set (Grid ℤ)).ncard≤F) :
    T.Finite ∧ T.ncard≤D.card*M^2*F := by
  classical
  let C := rectangleKey i k j l '' T
  let fiber (a : Key) : Set (Grid ℤ) := {g∈T | rectangleKey i k j l g=a}
  obtain ⟨cf,cb⟩ := count_twist_keys D hT hB ik j l hg hi
  change C.Finite at cf
  change C.ncard≤D.card*M^2 at cb
  have f : (⋃ a∈cf.toFinset, fiber a).Finite :=
    cf.toFinset.finite_toSet.biUnion fun a ha => (hf a (cf.mem_toFinset.mp ha)).1
  have cover : T ⊆ ⋃ a∈cf.toFinset, fiber a := by
    intro g hl
    exact Set.mem_iUnion₂.mpr ⟨rectangleKey i k j l g,
      cf.mem_toFinset.mpr ⟨g,hl,rfl⟩,hl,rfl⟩
  refine ⟨f.subset cover,(Set.ncard_le_ncard cover f).trans ?_⟩
  calc
    _ ≤ ∑ a∈cf.toFinset, (fiber a).ncard := cf.toFinset.set_ncard_biUnion_le fiber
    _ ≤ ∑ _a∈cf.toFinset, F := Finset.sum_le_sum fun a ha => (hf a (cf.mem_toFinset.mp ha)).2
    _ = C.ncard*F := by simp [←Set.ncard_eq_toFinset_card C cf]
    _ ≤ _ := Nat.mul_le_mul_right _ cb

end Counting

#print axioms rectangle_scale_weight
#print axioms private_scale_weight
#print axioms combined_content
#print axioms simultaneous_height
#print axioms saturated_height
#print axioms pair_scale
#print axioms pair_lcm_dvd_gap
#print axioms class_bound_from_cube_divisor
#print axioms pair_scale_balance
#print axioms height_twist_tradeoff
#print axioms corner_arms
#print axioms corner_core_arms
#print axioms rectangle_in_twist_catalogue
#print axioms count_twist_keys
#print axioms count_grids_from_twist_keys

end OMA.SemiMagicCubes.WholeSquareRectangleContents
