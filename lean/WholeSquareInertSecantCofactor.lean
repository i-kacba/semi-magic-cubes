import WholeSquareAllAxisSecantBudget
import WholeSquareDeterminantPaid
import WholeSquareIsolatedNonunits
import WholeSquareCofactorContentSplit

/-! The inert packet digits in the excess determinant numerator. -/
namespace OMA.SemiMagicCubes.WholeSquareInertSecantCofactor

open ResearchClaims WholeSquareMixedMinor
open SixGaps (gap gapProduct transpose)
open WholeSquareUncreditedGap (Q_pos Q_depth)
open WholeSquareDeterminantPaid (unused unused_depth quartic_unused)
open WholeSquareTwoAgreementResidual (Eligible)
open WholeSquareDoubleLineCofactorAspect (afterInert)
open WholeSquareIsolatedNonunits (Isolated)
open WholeSquarePhasePartition (determinantProduct)
open scoped BigOperators

local notation "Δ" => gapProduct
local notation "N" => unused
local notation "E" => afterInert

def inertPrimes (P : Finset ℕ) : Prop := ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p % 3 = 2

def axisDigit (g : Grid ℤ) (p : ℕ) (r : Fin 3) : ℕ :=
  padicValInt p (gap g r) % 3

def digit (g : Grid ℤ) (p : ℕ) : ℕ :=
  (∑ r, axisDigit g p r) + ∑ r, axisDigit (transpose g) p r

def packet (g : Grid ℤ) (P : Finset ℕ) (r : Fin 3) : ℤ :=
  ∏ p ∈ P, (p:ℤ)^axisDigit g p r

def packets (g : Grid ℤ) (P : Finset ℕ) : ℤ :=
  ∏ p ∈ P, (p:ℤ)^digit g p

def credited (g : Grid ℤ) (P : Finset ℕ) : ℤ :=
  ∏ p ∈ P, (p:ℤ)^min (digit g p) (padicValInt p (N g))

def lost (g : Grid ℤ) (P : Finset ℕ) : ℤ :=
  ∏ p ∈ P, (p:ℤ)^(digit g p - padicValInt p (N g))

private theorem product_pos (P : Finset ℕ) (hP : inertPrimes P) (e : ℕ → ℕ) :
    0 < ∏ p ∈ P, (p:ℤ)^e p :=
  Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (hP p hp).1.pos) _

private theorem product_depth (P : Finset ℕ) (hP : inertPrimes P) (e : ℕ → ℕ)
    {p : ℕ} [pr : Fact p.Prime] :
    padicValInt p (∏ q ∈ P, (q:ℤ)^e q) = if p ∈ P then e p else 0 := by
  classical
  have off (q : ℕ) (hq : q ∈ P) (ne : q ≠ p) :
      padicValInt p ((q:ℤ)^e q) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro hd
    have d : p ∣ q := by
      exact_mod_cast (Nat.prime_iff_prime_int.mp pr.out).dvd_of_dvd_pow hd
    exact ne ((Nat.prime_dvd_prime_iff_eq pr.out (hP q hq).1).mp d).symm
  have val (S : Finset ℕ) (subs : S ⊆ P) :
      padicValInt p (∏ q ∈ S, (q:ℤ)^e q) =
        ∑ q ∈ S, padicValInt p ((q:ℤ)^e q) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q S nq ih =>
        have qp : (q:ℤ) ≠ 0 := by exact_mod_cast (hP q (subs (Finset.mem_insert_self ..))).1.ne_zero
        have ss : S ⊆ P := fun t ht => subs (Finset.mem_insert_of_mem ht)
        have nz : (∏ t ∈ S, (t:ℤ)^e t) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t ht =>
          pow_ne_zero (e t) (by exact_mod_cast (hP t (ss ht)).1.ne_zero))
        rw [Finset.prod_insert nq,Finset.sum_insert nq,padicValInt.mul (pow_ne_zero _ qp) nz,ih ss]
  rw [val P (by intro q h; exact h)]
  by_cases mem : p ∈ P
  · rw [if_pos mem,Finset.sum_eq_single p off (fun hm => (hm mem).elim),
      WholeSquareBlackboard.padicValInt_pow (by exact_mod_cast pr.out.ne_zero),padicValInt_self,mul_one]
  · rw [if_neg mem]
    exact Finset.sum_eq_zero fun q hq => off q hq (fun eq => mem (eq ▸ hq))

theorem packets_factor (g : Grid ℤ) (P : Finset ℕ) :
    packets g P = credited g P * lost g P := by
  unfold packets credited lost
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [←pow_add]
  congr 1
  omega

theorem packets_axes (g : Grid ℤ) (P : Finset ℕ) :
    packets g P = (∏ r, packet g P r) * ∏ r, packet (transpose g) P r := by
  have move (f : Grid ℤ) :
      (∏ p ∈ P, (p:ℤ)^(∑ r, axisDigit f p r)) = ∏ r, packet f P r := by
    simp only [←Finset.prod_pow_eq_pow_sum,packet]
    exact Finset.prod_comm
  unfold packets digit
  simp only [pow_add,Finset.prod_mul_distrib]
  rw [move,move]

theorem digit_bound {g : Grid ℤ} (hg : SortedRootGrid g) (p : ℕ) [Fact p.Prime] :
    digit g p ≤ padicValInt p (Δ g) := by
  rw [ResidualGapProduct.val_gapProduct hg p]
  exact add_le_add
    (Finset.sum_le_sum fun r _ => Nat.mod_le _ _)
    (Finset.sum_le_sum fun r _ => Nat.mod_le _ _)

theorem credited_dvd (g : Grid ℤ) (P : Finset ℕ) (hP : inertPrimes P) :
    credited g P ∣ N g := by
  unfold credited
  apply DeterminantCredit.combine_primes _ (fun p hp => (hP p hp).1)
  exact fun p hp => (pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd _)

theorem loss_depth (g : Grid ℤ) (P : Finset ℕ) (hP : inertPrimes P) {p : ℕ}
    [Fact p.Prime] :
    padicValInt p (lost g P) = if p ∈ P then digit g p - padicValInt p (N g) else 0 :=
  product_depth P hP _

/-- All six digits transfer at an inert prime whose nonunits occupy a
partial matching. This includes the case of nine unit roots. -/
theorem isolated_transfer {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    [pr : Fact p.Prime] (hi : p % 3 = 2) (iso : Isolated p g) :
    digit g p ≤ padicValInt p (N g) := by
  obtain ⟨k,d⟩ := WholeSquareIsolatedNonunits.valuation_credit pr.out hi hg iso
  have tp : padicValInt p (determinantProduct g) =
      padicValInt p (Matrix.of g).det + padicValInt p (minor g) :=
    padicValInt.mul (RootDeterminant.det_pos_int hg).ne' (minor_pos_int hg).ne'
  rw [unused_depth hg,tp]
  have z := digit_bound hg p
  omega

theorem loss_requires_pair {g : Grid ℤ} (hg : SortedRootGrid g) (P : Finset ℕ)
    (hP : inertPrimes P) {p : ℕ} [pr : Fact p.Prime] (lp : (p:ℤ) ∣ lost g P) :
    (∃ i k j : Fin 3, i ≠ k ∧ (p:ℤ) ∣ g i j ∧ (p:ℤ) ∣ g k j) ∨
    (∃ i j l : Fin 3, j ≠ l ∧ (p:ℤ) ∣ g i j ∧ (p:ℤ) ∣ g i l) := by
  have v : 1 ≤ padicValInt p (lost g P) :=
    ((padicValInt_dvd_iff _ _).mp (by simpa only [pow_one] using lp :
      (p:ℤ)^1 ∣ lost g P)).resolve_left (product_pos P hP _).ne'
  rw [loss_depth g P hP] at v
  by_cases hp : p ∈ P
  · rw [if_pos hp] at v
    by_contra! h
    have iso : Isolated p g := by
      unfold Isolated
      exact ⟨fun i k j x y => by_contra fun ne => h.1 i k j ne x y,
        fun i j l x y => by_contra fun ne => h.2 i j l ne x y⟩
    have z := isolated_transfer hg (hP p hp).2.2 iso
    omega
  · simp [hp] at v

/-- The good part of the digits also divides the mixed minor itself. -/
theorem isolated_packets_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (P : Finset ℕ)
    (hP : inertPrimes P) (iso : ∀ p ∈ P, Isolated p g) :
    packets g P ∣ minor g ∧ packets g P ∣ N g := by
  unfold packets
  constructor
  · apply DeterminantCredit.combine_primes _ (fun p hp => (hP p hp).1)
    intro p hp
    let : Fact p.Prime := ⟨(hP p hp).1⟩
    obtain ⟨k,_⟩ := WholeSquareIsolatedNonunits.valuation_credit (hP p hp).1 (hP p hp).2.2 hg (iso p hp)
    exact (pow_dvd_pow _ ((digit_bound hg p).trans k)).trans (padicValInt_dvd _)
  · apply DeterminantCredit.combine_primes _ (fun p hp => (hP p hp).1)
    intro p hp
    let : Fact p.Prime := ⟨(hP p hp).1⟩
    exact (pow_dvd_pow _ (isolated_transfer hg (hP p hp).2.2 (iso p hp))).trans (padicValInt_dvd _)

theorem retained_packets_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) (P : Finset ℕ) (hP : inertPrimes P) :
    E g S * packets g P ∣ Δ g := by
  let V := Δ g / E g S
  have e : E g S * V = Δ g :=
    Int.mul_ediv_cancel' (WholeSquareCofactorContentSplit.cofactor_dvd hg hs)
  have vn : V ≠ 0 := fun h => (ResidualGapProduct.gapProduct_pos hg).ne' (by rw [← e,h,mul_zero])
  have d : packets g P ∣ V := by
    unfold packets
    apply DeterminantCredit.combine_primes _ (fun p hp => (hP p hp).1)
    intro p hp
    let : Fact p.Prime := ⟨(hP p hp).1⟩
    have h := congrArg (padicValInt p) e
    rw [padicValInt.mul (Q_pos hg S).ne' vn,Q_depth hg hs,
      if_neg (fun hi => hi.1 (hP p hp).2.2),zero_add] at h
    exact (pow_dvd_pow _ ((digit_bound hg p).trans_eq h.symm)).trans (padicValInt_dvd _)
  rw [←e]
  exact mul_dvd_mul (dvd_refl _) d

theorem combined_budget {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) (P : Finset ℕ) (hP : inertPrimes P) :
    4 * (g 2 2)^4 * (packets g P)^2 < Δ g * lost g P := by
  let I := packets g P
  let C := credited g P
  let L := lost g P
  have ip : 0 < I := product_pos P hP _
  have lp : 0 < L := product_pos P hP _
  have np : 0 < N g := by
    have t : 0 < determinantProduct g := mul_pos (RootDeterminant.det_pos_int hg) (minor_pos_int hg)
    have f : N g * WholeSquareDeterminantPaid.paid g = determinantProduct g :=
      Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
    exact pos_of_mul_pos_left (f.symm ▸ t) (by unfold WholeSquareDeterminantPaid.paid; positivity)
  have credit := Int.le_of_dvd np (credited_dvd g P hP)
  have lower : 4*(g 2 2)^4*C < E g S :=
    (mul_le_mul_of_nonneg_left credit (by positivity)).trans_lt (quartic_unused hg prim hs)
  have upper : E g S * I ≤ Δ g :=
    Int.le_of_dvd (ResidualGapProduct.gapProduct_pos hg) (retained_packets_dvd hg hs P hP)
  have joint := (mul_lt_mul_of_pos_right lower ip).trans_le upper
  calc
    _ = (4*(g 2 2)^4*C*I)*L := by
      have f : I = C*L := packets_factor g P
      linear_combination (4*(g 2 2)^4*I)*f
    _ < _ := mul_lt_mul_of_pos_right joint lp

/-- The class obstruction is measured by a lower bound over the three
pairs on each axis. These pair products keep their multiplicities. -/
theorem pair_product_bound {g : Grid ℤ} {P : Finset ℕ} {A B : ℤ}
    (ap : 0 ≤ A) (bp : 0 ≤ B)
    (v : ∀ i j : Fin 3, i < j → A ≤ packet g P i * packet g P j)
    (h : ∀ i j : Fin 3, i < j → B ≤ packet (transpose g) P i * packet (transpose g) P j) :
    (A*B)^3 ≤ (packets g P)^2 := by
  have axis (f : Grid ℤ) (L : ℤ) (lp : 0 ≤ L)
      (lo : ∀ i j : Fin 3, i < j → L ≤ packet f P i * packet f P j) :
      L^3 ≤ (∏ r, packet f P r)^2 := by
    let x := packet f P 0
    let y := packet f P 1
    let z := packet f P 2
    have p : 0 ≤ x*y := lp.trans (lo 0 1 (by decide))
    have q : 0 ≤ x*z := lp.trans (lo 0 2 (by decide))
    have t : 0 ≤ y*z := lp.trans (lo 1 2 (by decide))
    rw [Fin.prod_univ_three]
    change L^3 ≤ (x*y*z)^2
    calc
      _ = (L*L)*L := by ring
      _ ≤ ((x*y)*(x*z))*(y*z) :=
        mul_le_mul (mul_le_mul (lo 0 1 (by decide)) (lo 0 2 (by decide)) lp p)
          (lo 1 2 (by decide)) lp (mul_nonneg p q)
      _ = _ := by ring
  rw [mul_pow,packets_axes,mul_pow]
  exact mul_le_mul (axis g A ap v) (axis (transpose g) B bp h) (pow_nonneg bp _) (sq_nonneg _)

theorem two_axis_cut_condition {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S)
    {P : Finset ℕ} (hP : inertPrimes P) {A B U : ℤ}
    (ap : 0 ≤ A) (bp : 0 ≤ B)
    (v : ∀ i j : Fin 3, i < j → A ≤ packet g P i * packet g P j)
    (h : ∀ i j : Fin 3, i < j → B ≤ packet (transpose g) P i * packet (transpose g) P j)
    (cap : E g S ≤ U) :
    16*(g 2 2)^8*(A*B)^3 < U^2*(lost g P)^2 := by
  let C := credited g P
  let I := packets g P
  let L := lost g P
  let Z := g 2 2
  have cp : 0 < C := product_pos P hP _
  have ip : 0 < I := product_pos P hP _
  have lp : 0 < L := product_pos P hP _
  have zp : 0 < Z := hg.2.1 2 2
  have np : 0 < N g := by
    have t : 0 < determinantProduct g := mul_pos (RootDeterminant.det_pos_int hg) (minor_pos_int hg)
    have f : N g * WholeSquareDeterminantPaid.paid g = determinantProduct g :=
      Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
    exact pos_of_mul_pos_left (f.symm ▸ t) (by unfold WholeSquareDeterminantPaid.paid; positivity)
  have cu := (mul_le_mul_of_nonneg_left (Int.le_of_dvd np (credited_dvd g P hP))
    (mul_nonneg (by decide : (0:ℤ) ≤ 4) (pow_nonneg zp.le 4))).trans_lt (quartic_unused hg prim hs)
  have low : 4*Z^4*I < U*L := by
    rw [show I = C*L from packets_factor g P]
    calc
      _ = (4*Z^4*C)*L := by ring
      _ < E g S*L := mul_lt_mul_of_pos_right cu lp
      _ ≤ _ := mul_le_mul_of_nonneg_right cap lp.le
  have sq := pow_lt_pow_left₀ low (by positivity : 0 ≤ 4*Z^4*I) (by decide : 2 ≠ 0)
  calc
    _ ≤ 16*Z^8*I^2 := mul_le_mul_of_nonneg_left (pair_product_bound ap bp v h) (by positivity)
    _ = (4*Z^4*I)^2 := by ring
    _ < _ := sq.trans_eq (by ring)

/-- The far more extreme branch on the isolated support is already
excluded by the ordinary mixed minor. -/
theorem isolated_pair_ceiling {g : Grid ℤ} (hg : SortedRootGrid g)
    {P : Finset ℕ} (hP : inertPrimes P) (iso : ∀ p ∈ P, Isolated p g) {A B : ℤ}
    (ap : 0 ≤ A) (bp : 0 ≤ B)
    (v : ∀ i j : Fin 3, i < j → A ≤ packet g P i * packet g P j)
    (h : ∀ i j : Fin 3, i < j → B ≤ packet (transpose g) P i * packet (transpose g) P j) :
    (A*B)^3 < (g 2 2)^4 := by
  let Z := g 2 2
  have zp : 0 < Z := hg.2.1 2 2
  have az : 0 < g 0 0 := hg.2.1 0 0
  have wz : 0 ≤ Z-g 0 0 :=
    sub_nonneg.mpr (((hg.2.2.1 0).monotone (by decide : (0:Fin 3)≤2)).trans
      ((hg.2.2.2.1 2).monotone (by decide : (0:Fin 3)≤2)))
  have width := WholeSquareAffineMinorResidual.minor_width hg
  have upper : minor g < Z^2 := by
    have l := pow_lt_pow_left₀ (sub_lt_self Z az) wz (by decide : 6≠0)
    apply lt_of_mul_lt_mul_right (a:=Z^4) _ (pow_nonneg zp.le _)
    exact (width.trans l).trans_eq (by ring)
  have ik := Int.le_of_dvd (minor_pos_int hg) (isolated_packets_dvd hg P hP iso).1
  have power := pow_lt_pow_left₀ (ik.trans_lt upper) (product_pos P hP (digit g)).le
    (by decide : 2≠0)
  exact (pair_product_bound ap bp v h).trans_lt (power.trans_eq (by ring))

theorem remaining_part {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) {P : Finset ℕ} (hP : inertPrimes P)
    {A V U : ℤ} (vf : 0 ≤ V) (fac : E g S = A*V) (cap : A ≤ U) :
    4*(g 2 2)^4*packets g P < U*V*lost g P := by
  let C := credited g P
  let L := lost g P
  have lp : 0 < L := product_pos P hP _
  have np : 0 < N g := by
    have t : 0 < determinantProduct g := mul_pos (RootDeterminant.det_pos_int hg) (minor_pos_int hg)
    have f : N g * WholeSquareDeterminantPaid.paid g = determinantProduct g :=
      Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
    exact pos_of_mul_pos_left (f.symm ▸ t) (by unfold WholeSquareDeterminantPaid.paid; positivity)
  have lower := (mul_le_mul_of_nonneg_left (Int.le_of_dvd np (credited_dvd g P hP))
    (mul_nonneg (by decide : (0:ℤ) ≤ 4) (pow_nonneg (hg.2.1 2 2).le 4))).trans_lt
    (quartic_unused hg prim hs)
  rw [packets_factor]
  calc
    _ = (4*(g 2 2)^4*C)*L := by ring
    _ < E g S*L := mul_lt_mul_of_pos_right lower lp
    _ ≤ _ := by rw [fac]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap vf) lp.le

/- A nonunit loss with a nonzero cube-free digit at the same prime. -/

private def residueRoot (x : ℤ) : ℤ := (((x : ZMod 3125)^1667).val : ℤ)
private def rowMark (i : Fin 3) : ℤ := if i=0 then 1 else if i=1 then 6 else 8

def exceptionalValues (i j : Fin 3) : ℤ :=
  125*rowMark i + if j=0 then 0 else if j=1 then 125 else 1

def exceptionalRoots (i j : Fin 3) : ℤ :=
  if j=2 then residueRoot (exceptionalValues i j)
  else 5 * residueRoot (rowMark i + if j=0 then 0 else 1)

theorem exceptional_cubes (i j : Fin 3) :
    (5:ℤ)^5 ∣ exceptionalRoots i j^3-exceptionalValues i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem exceptional_digit :
    digit exceptionalRoots 5 = 1 ∧ padicValInt 5 (Δ exceptionalRoots) = 13 ∧
      padicValInt 5 ((Matrix.of exceptionalRoots).det) = 3 ∧
      padicValInt 5 (minor exceptionalRoots) = 3 := by
  rw [Matrix.det_fin_three]
  decide +kernel

/- The leading ordinary and mixed determinants of a double nonunit column. -/

def doubleRoots {R : Type} [CommRing R] (t : R) (a b w : Fin 3 → R) : Grid R :=
  fun i j => if j=0 then t*a i else if j=1 then t*b i else 1+t^3*w i

def leading {R : Type*} [CommRing R] (a b : Fin 3 → R) : R :=
  (a 1-a 0)*(b 2-b 1)-(a 2-a 1)*(b 1-b 0)

theorem double_leading {R : Type} [CommRing R] (t : R) (a b w : Fin 3 → R) :
    t^3 ∣ (Matrix.of (doubleRoots t a b w)).det - t^2*leading a b ∧
      t^3 ∣ minor (doubleRoots t a b w) - t^2*leading a b := by
  constructor
  · refine ⟨t^2* (a 0*(b 1*w 2-b 2*w 1)-a 1*(b 0*w 2-b 2*w 0)+a 2*(b 0*w 1-b 1*w 0)),?_⟩
    simp [Matrix.det_fin_three,doubleRoots,leading]
    ring
  · refine ⟨t*((a 2-a 1-(b 2-b 1))*(w 1-w 0)-
      (a 1-a 0-(b 1-b 0))*(w 2-w 1)),?_⟩
    simp [minor,m,doubleRoots,leading]
    ring

private def doublePrime (r : Fin 6) : ℕ := ![5,11,17,29,41,47] r
private def doubleResidues (r : Fin 6) : Fin 3 → ℤ :=
  ![![3,4,2],![7,4,8],![8,15,12],![26,5,28],![5,32,26],![21,32,6]] r

/-- Distinct inert primes supply all three double-column and all three
double-row positions with a unit leading coefficient. -/
theorem six_double_residues (r : Fin 6) :
    (doublePrime r).Prime ∧ doublePrime r % 3 = 2 ∧
    (∀ i : Fin 3, (doubleResidues r i)^3 % (doublePrime r : ℤ) =
      (((i.val:ℤ)+1)^3+1) % (doublePrime r : ℤ)) ∧
    leading (fun i => (i.val:ℤ)+1) (doubleResidues r) % (doublePrime r : ℤ) ≠ 0 := by
  fin_cases r <;> decide +kernel

/- A fixed integer strip for the single-collision phase choices.
Its determinant coefficients vary polynomially with the phase. -/

private def stripLow : Fin 3 → ℤ := ![14329251,143292510,384234031]
private def stripHigh : Fin 3 → ℤ := ![128963259,171951012,389010439]
private def derivativeNumerator (j : Fin 3) : ℤ :=
  (stripLow (j+1) * stripLow (j+2))^2

private def pencil (a b c : Fin 3 → ℤ) : Grid ℤ :=
  fun i j => if i=0 then a j else if i=1 then b j else c j

theorem single_collision_seed :
    (∀ j, stripHigh j^3-stripLow j^3=stripHigh 0^3-stripLow 0^3) ∧
    (Matrix.of (pencil stripLow derivativeNumerator stripHigh)).det ≠ 0 ∧
    (Matrix.of (pencil (fun j => stripLow j+1) derivativeNumerator
      (fun j => stripHigh j+1))).det ≠ (Matrix.of (pencil stripLow derivativeNumerator stripHigh)).det := by
  simp only [Matrix.det_fin_three,Matrix.of_apply]
  decide +kernel

private def splitSeed (same : Bool) (w : ℤ) : Grid ℤ :=
  pencil stripLow (fun j => stripLow j * (if j=0 then (if same then w else 1)
    else if j=1 then w else w^2)) stripHigh

theorem split_seed_nonzero (same : Bool) :
    (6^2+6+1:ℤ) % 43 = 0 ∧
    (Matrix.of (splitSeed same 6)).det % 43 ≠ 0 ∧ minor (splitSeed same 6) % 43 ≠ 0 := by
  cases same <;> simp only [Matrix.det_fin_three,Matrix.of_apply] <;> decide +kernel

/- A logarithmic feasibility certificate for the arithmetic comparison.
All sizes are exponents of the largest root. -/

namespace LogProfile

def line : ℚ := 1/8
def mark : ℚ := 1/20

def inertGap (r : Fin 3) : ℚ :=
  (∑ c : Fin 3, (3*line + (if r=c then 3*line else 0))) + mark

def inertStep (r j : Fin 3) : ℚ :=
  (∑ c : Fin 3, ((if j=c then 3*line else line) + (if r=c then line else 0))) + mark

def ordinaryPhase : ℚ := 1-(6*line+mark)
def nonordinaryPhase : ℚ := 3-(12*line+mark)-3*ordinaryPhase
def retained : ℚ := 6*(nonordinaryPhase+3*ordinaryPhase)
def determinantCredit : ℚ := 6*(4*line+mark)
def discarded : ℚ := 6*(8*line)
def numerator : ℚ := 5-determinantCredit

/-- Each gap and each step has the size of the fixed comparable real
chamber. The split carriers use disjoint single-collision places. -/
theorem per_gap (r j : Fin 3) :
    inertGap r + nonordinaryPhase + 3*ordinaryPhase = 3 ∧
    inertStep r j + ordinaryPhase = 1 ∧
    0 < ordinaryPhase ∧ 0 < nonordinaryPhase ∧ 2*nonordinaryPhase < 2 := by
  fin_cases r <;> fin_cases j <;> decide +kernel

/-- Every pair on either axis has two private cube-free digits of the
same size. These fail both secant tests even before slope denominators. -/
theorem six_layouts_fail (rho : ℚ) (hr : rho ≤ 1) :
    (8/3:ℚ) < 108*(2*mark) ∧ rho*(8/3) < 1161*(2*mark) := by
  norm_num [mark]
  linarith

/-- The measured cofactor respects the individual three-phase and
no-trivial upper envelopes, the cleaned row secants, the transversal
joint bound, the full-gap upper bound and the exact paid budget. -/
theorem meets_both_budgets :
    6*(2*line+mark) < 2 ∧
    0 < numerator ∧ 4+numerator < retained ∧
    retained+determinantCredit+discarded=18 ∧ retained+discarded-numerator=13 ∧
    2*discarded < 18 ∧ 2*discarded+2*(6*line) < 18 ∧
    19+numerator < retained+15 ∧ retained+6*mark < 18 ∧
    3*(3*ordinaryPhase)<9 ∧ 4*(3*(3*ordinaryPhase))<27*3 ∧
    3*nonordinaryPhase<6 ∧ 3*(2*(3*nonordinaryPhase))<6+13*3 ∧
    3*(3*ordinaryPhase)+6*(4*line+2*mark)<6 ∧
    nonordinaryPhase+8*line+2*mark<2 ∧ retained < 18 := by
  decide +kernel

end LogProfile

#print axioms product_pos
#print axioms product_depth
#print axioms packets_factor
#print axioms packets_axes
#print axioms digit_bound
#print axioms credited_dvd
#print axioms loss_depth
#print axioms isolated_transfer
#print axioms loss_requires_pair
#print axioms isolated_packets_dvd
#print axioms retained_packets_dvd
#print axioms combined_budget
#print axioms pair_product_bound
#print axioms two_axis_cut_condition
#print axioms remaining_part
#print axioms isolated_pair_ceiling
#print axioms exceptional_cubes
#print axioms exceptional_digit
#print axioms double_leading
#print axioms six_double_residues
#print axioms single_collision_seed
#print axioms split_seed_nonzero
#print axioms LogProfile.per_gap
#print axioms LogProfile.six_layouts_fail
#print axioms LogProfile.meets_both_budgets

end OMA.SemiMagicCubes.WholeSquareInertSecantCofactor
