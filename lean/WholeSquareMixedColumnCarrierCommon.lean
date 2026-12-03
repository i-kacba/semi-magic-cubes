import WholeSquareMixedColumnCarrier

/-! Common content of the three mixed-column determinant pairs. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedColumnCarrier

open ResearchClaims WholeSquareSplitPhase
open WholeSquarePartialPencil (detRows)
open WholeSquareRectangleContent (blockPair)
open WholeSquareRepeatedPhase (crossMinor)
open scoped BigOperators

def commonContent (g : Grid ℤ) : ℤ :=
  Int.gcd (content g 0) (Int.gcd (content g 1) (content g 2) : ℤ)

theorem common_dvd_content (g : Grid ℤ) (c : Fin 3) : commonContent g ∣ content g c := by
  fin_cases c
  · exact Int.gcd_dvd_left _ _
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)

private theorem cramer {R : Type*} [CommRing R] (x u v y : Fin 3 → R) (i : Fin 3) :
    detRows x u v*y i =
      detRows y u v*x i+detRows x y v*u i+detRows x u y*v i := by
  fin_cases i
  · change detRows x u v*y 0 = detRows y u v*x 0+detRows x y v*u 0+detRows x u y*v 0
    unfold detRows
    ring
  · change detRows x u v*y 1 = detRows y u v*x 1+detRows x y v*u 1+detRows x u y*v 1
    unfold detRows
    ring
  · change detRows x u v*y 2 = detRows y u v*x 2+detRows x y v*u 2+detRows x u y*v 2
    unfold detRows
    ring

private theorem zmod_unit {p h : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    IsUnit (a : ZMod (p^h)) := by
  obtain ⟨b,c,e⟩ := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).pow_left (m := h)
  have ce := congrArg (fun x : ℤ => (x : ZMod (p^h))) e
  have z : (((p : ℤ)^h : ℤ) : ZMod (p^h)) = 0 := by exact_mod_cast ZMod.natCast_self (p^h)
  simp only [Int.cast_add,Int.cast_mul,Int.cast_one,z,mul_zero,zero_add] at ce
  exact isUnit_iff_exists_inv.mpr ⟨(c : ZMod (p^h)),by simpa only [mul_comm] using ce⟩

private theorem recover_product {p d h : ℕ} (hp : p.Prime)
    (x u v : Fin 3 → ℤ) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a)
    (he : detRows x u v = (p : ℤ)^d*a)
    (huv : ¬ (p : ℤ) ∣ v 0)
    (dx : (p : ℤ)^(d+h) ∣ detRows (fun i => x i*u i) u v)
    (du : (p : ℤ)^(d+h) ∣ detRows x (fun i => x i*u i) v) :
    ∃ t : ZMod (p^h), ∀ i,
      (x i : ZMod (p^h))*(u i : ZMod (p^h)) = t*(v i : ZMod (p^h)) := by
  let y (i : Fin 3) := x i*u i
  let b := detRows y u v
  let c := detRows x y v
  let f := detRows x u y
  have eq (i : Fin 3) : (p : ℤ)^d*a*y i = b*x i+c*u i+f*v i := by
    rw [← he]
    exact cramer x u v y i
  have low : (p : ℤ)^d ∣ f := by
    apply (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr huv).pow_left).dvd_of_dvd_mul_right
    have t : f*v 0 = (p : ℤ)^d*a*y 0-(b*x 0+c*u 0) := by linarith only [eq 0]
    rw [t]
    have skip : (p : ℤ)^d ∣ b*x 0+c*u 0 :=
      (pow_dvd_pow _ (Nat.le_add_right d h)).trans
        (dvd_add (dvd_mul_of_dvd_left dx _) (dvd_mul_of_dvd_left du _))
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) skip
  obtain ⟨k,hk⟩ := low
  have cng (i : Fin 3) : (p : ℤ)^h ∣ a*y i-k*v i := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero d (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0))).mp
    rw [← pow_add]
    have e : (p : ℤ)^d*(a*y i-k*v i) = b*x i+c*u i := by
      linear_combination eq i + v i*hk
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left dx _) (dvd_mul_of_dvd_left du _)
  obtain ⟨ainv,hainv⟩ := isUnit_iff_exists_inv.mp (zmod_unit (h := h) hp ha)
  refine ⟨ainv*(k : ZMod (p^h)),fun i => ?_⟩
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (cng i)
  push_cast at e
  have id : (a : ZMod (p^h)) * (x i : ZMod (p^h))*(u i : ZMod (p^h)) =
      (k : ZMod (p^h))*(v i : ZMod (p^h)) := by
    dsimp [y] at e
    rw [Int.cast_mul] at e
    linear_combination e
  linear_combination ainv*id - ((x i : ZMod (p^h))*(u i : ZMod (p^h)))*hainv

private theorem det_columns {R : Type} [CommRing R] (g : Grid R) :
    (Matrix.of g).det = detRows (fun i => g i 0) (fun i => g i 1) (fun i => g i 2) := by
  simp only [Matrix.det_fin_three,Matrix.of_apply,detRows] <;> ring

private theorem cube_det_zero {R : Type} [CommRing R] {f : Grid R}
    (h : ∀ i j, f i j^3+f 0 0^3=f i 0^3+f 0 j^3) :
    detRows (fun i => f i 0^3) (fun i => f i 1^3) (fun i => f i 2^3) = 0 := by
  have e (i j) : f i j^3 = f i 0^3+f 0 j^3-f 0 0^3 := by linear_combination h i j
  unfold detRows
  dsimp only
  rw [e 1 1,e 1 2,e 2 1,e 2 2]
  ring

private theorem square_constant {R : Type*} [CommRing R] {x y z a b : R} (uy : IsUnit y)
    (hxy : x*y=a*z) (hzx : z*x=b*y) : x^2=a*b := by
  obtain ⟨i,hi⟩ := isUnit_iff_exists_inv.mp uy
  have eq : x^2*y=(a*b)*y := by
    calc
      _ = (x*y)*x := by ring
      _ = a*(z*x) := by rw [hxy]; ring
      _ = _ := by rw [hzx]; ring
  linear_combination i*eq - (x^2-a*b)*hi

/-- At any prime for which the nine entries are units, the common
determinant content has at most twice the depth of the root determinant. -/
theorem common_valuation {p : ℕ} (hp : p.Prime) {g : Grid ℤ} (hg : SortedRootGrid g)
    (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j) :
    padicValInt p (commonContent g) ≤ 2*padicValInt p (Matrix.of g).det := by
  let : Fact p.Prime := ⟨hp⟩
  let D := (Matrix.of g).det
  let d := padicValInt p D
  let e := padicValInt p (commonContent g)
  let h := e-d
  have dn : D ≠ 0 := (RootDeterminant.det_pos_int hg).ne'
  by_cases small : e ≤ d
  · change e ≤ 2*d
    omega
  have depth : d+h = e := by dsimp [h]; omega
  obtain ⟨a,fac⟩ := padicValInt_dvd (p := p) D
  have au : ¬ (p : ℤ) ∣ a := by
    intro dv
    have q : (p : ℤ)^(d+1) ∣ D := by
      rw [pow_succ,fac]
      exact mul_dvd_mul_left _ dv
    have bad : d+1 ≤ d := ((padicValInt_dvd_iff _ _).mp q).resolve_left dn
    omega
  let x (i : Fin 3) := g i 0
  let y (i : Fin 3) := g i 1
  let z (i : Fin 3) := g i 2
  have dxyz : detRows x y z = (p : ℤ)^d*a := (det_columns g).symm.trans fac
  have dyzx : detRows y z x = (p : ℤ)^d*a := by
    rw [← dxyz]
    unfold detRows
    ring
  have dzxy : detRows z x y = (p : ℤ)^d*a := by
    rw [← dxyz]
    unfold detRows
    ring
  have cd (c : Fin 3) :
      (p : ℤ)^(d+h) ∣ A (ordinary g c) (lower g c) (upper g c) ∧
      (p : ℤ)^(d+h) ∣ B (ordinary g c) (lower g c) (upper g c) := by
    have dd : (p : ℤ)^(d+h) ∣ content g c := by
      rw [depth]
      exact (padicValInt_dvd _).trans (common_dvd_content g c)
    exact ⟨dd.trans (Int.gcd_dvd_left _ _),dd.trans (Int.gcd_dvd_right _ _)⟩
  obtain ⟨v,hxy⟩ := recover_product hp x y z a au dxyz (hu 0 2)
    (by
      have eq : detRows (fun i => x i*y i) y z = A x y z := by unfold A detRows; ring
      rw [eq]
      exact (cd 0).1)
    (by
      have eq : detRows x (fun i => x i*y i) z = -A y x z := by unfold A detRows; ring
      rw [eq,dvd_neg]
      exact (cd 1).1)
  obtain ⟨s,hyz⟩ := recover_product hp y z x a au dyzx (hu 0 0)
    (by
      have eq : detRows (fun i => y i*z i) z x = -B y x z := by unfold B detRows; ring
      rw [eq,dvd_neg]
      exact (cd 1).2)
    (by
      have eq : detRows y (fun i => y i*z i) x = B z x y := by unfold B detRows; ring
      rw [eq]
      exact (cd 2).2)
  obtain ⟨t,hzx⟩ := recover_product hp z x y a au dzxy (hu 0 1)
    (by
      have eq : detRows (fun i => z i*x i) x y = A z x y := by unfold A detRows; ring
      rw [eq]
      exact (cd 2).1)
    (by
      have eq : detRows z (fun i => z i*x i) y = B x y z := by unfold B detRows; ring
      rw [eq]
      exact (cd 0).2)
  let f : Grid (ZMod (p^h)) := fun i j => g i j
  have unit (i j) : IsUnit (f i j) := zmod_unit hp (hu i j)
  have cast_xy (i) : f i 0*f i 1=v*f i 2 := hxy i
  have cast_yz (i) : f i 1*f i 2=s*f i 0 := hyz i
  have cast_zx (i) : f i 2*f i 0=t*f i 1 := hzx i
  have units {a b c : ZMod (p^h)} (ua : IsUnit a) (ub : IsUnit b) (eq : a*b=t*c) :
      IsUnit t := ((Commute.all _ _).isUnit_mul_iff.mp (eq ▸ ua.mul ub)).1
  have tu : IsUnit t := units (unit 0 2) (unit 0 0) (cast_zx 0)
  have su : IsUnit s := ((Commute.all _ _).isUnit_mul_iff.mp
    (cast_yz 0 ▸ (unit 0 1).mul (unit 0 2))).1
  have vu : IsUnit v := ((Commute.all _ _).isUnit_mul_iff.mp
    (cast_xy 0 ▸ (unit 0 0).mul (unit 0 1))).1
  have xx (i) : f i 0^2=v*t := square_constant (unit i 1) (cast_xy i) (cast_zx i)
  have yy (i) : f i 1^2=s*v := square_constant (unit i 2) (cast_yz i) (cast_xy i)
  have zz (i) : f i 2^2=t*s := square_constant (unit i 0) (cast_zx i) (cast_yz i)
  have id (i j) : f i j^3+f 0 0^3=f i 0^3+f 0 j^3 := by
    have w := congrArg (fun a : ℤ => (a : ZMod (p^h))) (hg.2.2.2.2 i j)
    push_cast at w
    exact w
  have e0 := cube_det_zero id
  have e1 : detRows (fun i => f i 0^3) (fun i => f i 1^3) (fun i => f i 2^3) =
      ((v*t)*(s*v)*(t*s)) * (Matrix.of f).det := by
    rw [det_columns]
    unfold detRows
    dsimp only
    simp only [pow_succ (n := 2),xx,yy,zz]
    ring
  have ud := ((vu.mul tu).mul (su.mul vu)).mul (tu.mul su)
  obtain ⟨inv,hinv⟩ := isUnit_iff_exists_inv.mp ud
  have df : (Matrix.of f).det = 0 := by
    rw [e1] at e0
    linear_combination inv*e0 - (Matrix.of f).det*hinv
  have d0 : (D : ZMod (p^h)) = 0 := by
    simpa only [D,Matrix.det_fin_three,Matrix.of_apply,Int.cast_add,Int.cast_sub,Int.cast_mul,f]
      using df
  have ddiv : (p : ℤ)^h ∣ D := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd D (p^h)).mp d0
  have hd : h ≤ d := ((padicValInt_dvd_iff _ _).mp ddiv).resolve_left dn
  change e ≤ 2*d
  omega

def allEntries (g : Grid ℤ) : ℤ := ∏ i : Fin 3, ∏ j : Fin 3, g i j

/-- Remove the full prime powers at primes dividing an entry before taking
the common-content divisor of the squared root determinant. -/
theorem common_prime_to_entries_dvd {g : Grid ℤ} (hg : SortedRootGrid g) :
    selectedPart (commonContent g)
      ((commonContent g).natAbs.primeFactors.filter (fun p => ¬ (p : ℤ) ∣ allEntries g)) ∣
        (Matrix.of g).det^2 := by
  apply DeterminantCredit.combine_primes _
  · exact fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  intro p h
  have hp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  let : Fact p.Prime := ⟨hp⟩
  have units (i j : Fin 3) : ¬ (p : ℤ) ∣ g i j := by
    intro d
    apply (Finset.mem_filter.mp h).2
    exact (d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  rw [pow_two]
  have dd : (p : ℤ)^(padicValInt p (Matrix.of g).det) ∣ (Matrix.of g).det := padicValInt_dvd _
  have dd2 := mul_dvd_mul dd dd
  rw [← pow_add] at dd2
  exact (pow_dvd_pow _ (by have q := common_valuation hp hg units; omega)).trans dd2

private theorem cyclic_step_dvd (d : ℤ) (g : Grid ℤ) (c i : Fin 3) :
    (d ∣ ordinary g c (i+1)-ordinary g c (i+2)) ↔ d ∣ verticalStep g (blockPair i) c := by
  fin_cases i
  · change (d ∣ g 1 c-g 2 c) ↔ d ∣ g 2 c-g 1 c
    rw [show g 1 c-g 2 c = -(g 2 c-g 1 c) by ring,dvd_neg]
  · rfl
  · change (d ∣ g 0 c-g 1 c) ↔ d ∣ g 1 c-g 0 c
    rw [show g 0 c-g 1 c = -(g 1 c-g 0 c) by ring,dvd_neg]

theorem actual_content_power_iff {p : ℕ} (hp : p.Prime) {g : Grid ℤ} (hg : SortedRootGrid g)
    (c i : Fin 3) (hit : SingleRowCollision p g (blockPair i)) (n : ℕ) :
    ((p : ℤ)^n ∣ content g c) ↔
      ((p : ℤ)^n ∣ crossMinor g (blockPair i) (blockPair c)) ∧
      ((p : ℤ)^n ∣ verticalStep g (blockPair i) c) := by
  have hgcd : ((p : ℤ)^n ∣ content g c) ↔
      ((p : ℤ)^n ∣ A (ordinary g c) (lower g c) (upper g c)) ∧
      ((p : ℤ)^n ∣ B (ordinary g c) (lower g c) (upper g c)) :=
    ⟨fun d => ⟨d.trans (Int.gcd_dvd_left _ _),d.trans (Int.gcd_dvd_right _ _)⟩,
      fun d => Int.dvd_coe_gcd d.1 d.2⟩
  obtain ⟨hj,hk,hx⟩ := actual_units hp hg c i hit
  rw [hgcd,joint_power_iff hp _ _ _ i hj hk hx n,cyclic_step_dvd,cofactor_sign]
  split <;> simp only [dvd_neg]

/-- In the single-collision case each nontrivial ordinary-column label
has zero content at the prime. -/
theorem other_column_unit {p : ℕ} (hp : p.Prime) {g : Grid ℤ} (hg : SortedRootGrid g)
    (c i : Fin 3) (hit : SingleRowCollision p g (blockPair i))
    (h : ¬ (p : ℤ) ∣ verticalStep g (blockPair i) c) :
    ¬ (p : ℤ) ∣ content g c := by
  intro d
  have dc := (actual_content_power_iff hp hg c i hit 1).mp (by simpa only [pow_one] using d)
  exact h (by simpa only [pow_one] using dc.2)

/-- The indicated determinant pair has the exact gap depth. This uses the
unit ordinary branch and the repeated phase, and allows all three labels. -/
theorem actual_content_valuation {p : ℕ} [pr : Fact p.Prime] (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (c i : Fin 3) (hit : SingleRowCollision p g (blockPair i))
    (trivial : (p : ℤ) ∣ verticalStep g (blockPair i) c)
    (rep : ratio p g (blockPair i) (indexPair (blockPair c)).1 =
      ratio p g (blockPair i) (indexPair (blockPair c)).2) :
    padicValInt p (content g c) = padicValInt p (SixGaps.gap g (blockPair i)) := by
  have gap (r : Fin 3) :
      SixGaps.gap g r = g (indexPair r).2 c^3-g (indexPair r).1 c^3 := by
    unfold SixGaps.gap
    linarith only [AxialSearch.rectangle hg (indexPair r).1 (indexPair r).2 0 c]
  apply le_antisymm
  · have d := ((actual_content_power_iff pr.out hg c i hit _).mp (padicValInt_dvd (content g c))).2
    have dg : (p : ℤ)^padicValInt p (content g c) ∣ SixGaps.gap g (blockPair i) := by
      rw [gap,← CompatibleGap.sub_mul_q]
      exact dvd_mul_of_dvd_left d _
    exact ((padicValInt_dvd_iff _ _).mp dg).resolve_left
      (ResidualGapProduct.gap_pos hg (blockPair i)).1.ne'
  · obtain ⟨a,b⟩ := actual_joint_power hp3 hg hu c i hit trivial rep
    have d : (p : ℤ)^padicValInt p (SixGaps.gap g (blockPair i)) ∣ content g c :=
      Int.dvd_coe_gcd a b
    exact ((padicValInt_dvd_iff _ _).mp d).resolve_left (content_pos hg c).ne'

private theorem cross_transpose (g : Grid ℤ) (r s : Fin 3) :
    crossMinor (SixGaps.transpose g) r s = crossMinor g s r := by
  unfold crossMinor
  cases (indexPair r)
  cases (indexPair s)
  dsimp only [SixGaps.transpose]
  ring

theorem column_product_dvd (g : Grid ℤ) (c : Fin 3) :
    content g c^3 ∣ (∏ r : Fin 3, crossMinor g r (blockPair c))^2 *
      columnVandermonde g c := by
  let x := ordinary g c
  let u := lower g c
  let v := upper g c
  have da : content g c ∣ A x u v := Int.gcd_dvd_left _ _
  have db : content g c ∣ B x u v := Int.gcd_dvd_right _ _
  have d (i : Fin 3) : content g c ∣ w u v (i+1)*w u v (i+2)*(x (i+1)-x (i+2)) := by
    rw [← cancel_columns]
    exact dvd_sub (dvd_mul_of_dvd_right db _) (dvd_mul_of_dvd_right da _)
  have d0 := d 0
  have d1 := d 1
  have d2 := d 2
  change _ ∣ w u v 1*w u v 2*(x 1-x 2) at d0
  change _ ∣ w u v 2*w u v 0*(x 2-x 0) at d1
  change _ ∣ w u v 0*w u v 1*(x 0-x 1) at d2
  have mul := mul_dvd_mul (mul_dvd_mul d0 d1) d2
  have eq :
      (w u v 1*w u v 2*(x 1-x 2))*(w u v 2*w u v 0*(x 2-x 0))*
        (w u v 0*w u v 1*(x 0-x 1)) =
          (∏ r : Fin 3, crossMinor g r (blockPair c))^2 * columnVandermonde g c := by
    dsimp only [u,v]
    simp only [cofactor_sign,if_true,
      if_neg (by decide : (0 : Fin 3) ≠ 1), if_neg (by decide : (2 : Fin 3) ≠ 1)]
    rw [Fin.prod_univ_three]
    change _ = _^2*((x 1-x 0)*(x 2-x 1)*(x 2-x 0))
    have a : blockPair 0 = 2 := rfl
    have b : blockPair 1 = 1 := rfl
    have c : blockPair 2 = 0 := rfl
    rw [a,b,c]
    ring
  rw [← eq,show content g c^3 = content g c*content g c*content g c by ring]
  exact mul

def allContents (g : Grid ℤ) : ℤ :=
  (∏ c : Fin 3, content g c)*(∏ c : Fin 3, content (SixGaps.transpose g) c)

def allCrossMinors (g : Grid ℤ) : ℤ := ∏ r : Fin 3, ∏ s : Fin 3, crossMinor g r s

open WholeSquareLineContentHeight (allRootSteps rootStepProduct)
open WholeSquarePairContentHeight (rootSteps)

/-- This holds for the six raw NWDs, with no phase or primality hypothesis. -/
theorem product_cube_dvd (g : Grid ℤ) :
    (allContents g)^3 ∣ (allCrossMinors g)^4*rootSteps g := by
  have axis (f : Grid ℤ) :
      (∏ c : Fin 3, content f c)^3 ∣ (allCrossMinors f)^2*allRootSteps f := by
    have q := mul_dvd_mul (mul_dvd_mul (column_product_dvd f 0) (column_product_dvd f 1))
      (column_product_dvd f 2)
    have l : (∏ c : Fin 3, content f c)^3 = content f 0^3*content f 1^3*content f 2^3 := by
      rw [Fin.prod_univ_three]
      ring
    have r : (allCrossMinors f)^2*allRootSteps f =
        ((∏ r : Fin 3, crossMinor f r (blockPair 0))^2*columnVandermonde f 0)*
        ((∏ r : Fin 3, crossMinor f r (blockPair 1))^2*columnVandermonde f 1)*
        ((∏ r : Fin 3, crossMinor f r (blockPair 2))^2*columnVandermonde f 2) := by
      unfold allCrossMinors allRootSteps rootStepProduct columnVandermonde
      simp only [Fin.prod_univ_three]
      have a : blockPair 0 = 2 := rfl
      have b : blockPair 1 = 1 := rfl
      have c : blockPair 2 = 0 := rfl
      rw [a,b,c]
      ring
    rw [l,r]
    exact q
  let t := SixGaps.transpose g
  have cross : allCrossMinors t = allCrossMinors g := by
    simp only [t,allCrossMinors,cross_transpose]
    exact Finset.prod_comm
  have d := mul_dvd_mul (axis g) (axis t)
  rw [cross] at d
  unfold allContents rootSteps
  change ((∏ c : Fin 3, content g c)*(∏ c : Fin 3, content t c))^3 ∣
    (allCrossMinors g)^4*(allRootSteps g*allRootSteps t)
  rw [mul_pow,show (allCrossMinors g)^4*(allRootSteps g*allRootSteps t) =
    ((allCrossMinors g)^2*allRootSteps g)*((allCrossMinors g)^2*allRootSteps t) by ring]
  exact d

#print axioms common_valuation
#print axioms common_prime_to_entries_dvd
#print axioms actual_content_power_iff
#print axioms other_column_unit
#print axioms actual_content_valuation
#print axioms product_cube_dvd

end OMA.SemiMagicCubes.WholeSquareMixedColumnCarrier
