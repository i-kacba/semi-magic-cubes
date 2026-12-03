import WholeSquareConnectedDenominators
import WholeSquareRootStepProduct
import WholeSquareBlackboard
import WholeSquareRootPairSieveIsolation

/-! Collect full powers of primes dividing the largest root when the far
line also vanishes at those powers. -/
namespace OMA.SemiMagicCubes.WholeSquareDenominatorLineBudget

open ResearchClaims PrimitiveRoots
open RationalGapDenominator (Q)
open scoped BigOperators

private theorem norm_unit {p : ℕ} (hp : p.Prime) (hi : p % 3=2) {x y : ℤ}
    (hu : ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y)) : ¬ (p:ℤ) ∣ Q x y := by
  let : Fact p.Prime := ⟨hp⟩
  intro d
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr d
  unfold Q at e
  push_cast at e
  obtain ⟨ex,ey⟩ := WholeSquareBlackboard.inert_norm_zero hi e
  exact hu ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ex,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ey⟩

private theorem cube_fact (x y : ℤ) : x^3-y^3 = (x-y)*Q x y := by unfold Q; ring

private theorem full_step {p m : ℕ} (hp : p.Prime) (hi : p % 3=2) {x y : ℤ}
    (hu : ¬ ((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y)) (d : (p:ℤ)^m ∣ x^3-y^3) : (p:ℤ)^m ∣ x-y := by
  rw [cube_fact] at d
  exact (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    (norm_unit hp hi hu)).pow_left).dvd_of_dvd_mul_right d

/-- At an inert prime a cubed modulus on cube differences always gives the
uncubed modulus on root differences, including at nonunit roots. -/
theorem inert_step {p n : ℕ} (hp : p.Prime) (hi : p % 3=2) {x y : ℤ}
    (hd : (p:ℤ)^(3*n) ∣ x^3-y^3) : (p:ℤ)^n ∣ x-y := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    by_cases h : (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y
    · obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
      have pn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [ha,hb,mul_pow,mul_pow,← mul_sub,show 3*(n+1)=3+3*n by omega,pow_add] at hd
      have d := (mul_dvd_mul_iff_left (pow_ne_zero 3 pn)).mp hd
      rw [ha,hb,← mul_sub,show n+1=1+n by omega,pow_add,pow_one]
      exact mul_dvd_mul_left _ (ih d)
    · exact (pow_dvd_pow _ (show n+1≤3*(n+1) by omega)).trans (full_step hp hi h hd)

private theorem far_cube_dvd {g : Grid ℤ} (hg : SortedRootGrid g) {d : ℤ}
    (row : ∀ j, d ∣ g 2 j) (i j k : Fin 3) : d^3 ∣ g i k^3-g i j^3 := by
  have e : g i k^3-g i j^3=g 2 k^3-g 2 j^3 := by
    linarith only [AxialSearch.rectangle hg i 2 j k]
  rw [e]
  exact dvd_sub (pow_dvd_pow_of_dvd (row k) _) (pow_dvd_pow_of_dvd (row j) _)

private theorem far_unit_row {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {p n : ℕ} (hp : p.Prime) (np : 0<n) (row : ∀ j, (p:ℤ)^n ∣ g 2 j) :
    ∃ i : Fin 3, i≠2 ∧ ∀ j, ¬ (p:ℤ) ∣ g i j := by
  have far i j k : (p:ℤ)^(3*n) ∣ g i k^3-g i j^3 := by
    simpa only [← pow_mul,mul_comm n 3] using far_cube_dvd hg row i j k
  obtain ⟨i,l,un⟩ : ∃ i l, ¬ (p:ℤ) ∣ g i l := by
    by_contra! h
    exact prim p hp h
  have allunit (s : Fin 3) : ¬ (p:ℤ) ∣ g i s := by
    intro d
    apply un
    apply RationalGapDenominator.prime_dvd_of_dvd_cube hp
    have c := (pow_dvd_pow (p:ℤ) (show 1≤3*n by omega)).trans (far i s l)
    simp only [pow_one] at c
    simpa using dvd_add c (dvd_pow d (by decide : (3:ℕ)≠0))
  have i2 : i≠2 := by
    intro e
    apply un
    rw [e]
    exact (by simpa only [pow_one] using (pow_dvd_pow (p:ℤ) (show 1≤n by omega)) :
      (p:ℤ) ∣ (p:ℤ)^n).trans (row l)
  exact ⟨i,i2,allunit⟩

/-- Among the other two rows there is a row of units. Every row pays one
copy of the prime power in each step, and a unit row pays three. -/
theorem inert_fourth_local {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {p n : ℕ} (hp : p.Prime) (hi : p % 3=2) (np : 0<n)
    (row : ∀ j, (p:ℤ)^n ∣ g 2 j) (j k : Fin 3) :
    (p:ℤ)^(4*n) ∣ (g 0 k-g 0 j)*(g 1 k-g 1 j) := by
  have far i j k : (p:ℤ)^(3*n) ∣ g i k^3-g i j^3 := by
    simpa only [← pow_mul,mul_comm n 3] using far_cube_dvd hg row i j k
  obtain ⟨i,i2,allunit⟩ := far_unit_row hg prim hp np row
  have extra : (p:ℤ)^(3*n) ∣ g i k-g i j :=
    full_step hp hi (fun h => allunit k h.1) (far i j k)
  have four : 4*n=3*n+n := by omega
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [four,pow_add]
    exact mul_dvd_mul extra (inert_step hp hi (far 1 j k))
  · rw [four,pow_add,mul_comm ((p:ℤ)^(3*n))]
    exact mul_dvd_mul (inert_step hp hi (far 0 j k)) extra

def part (S : Finset ℕ) (e : ℕ → ℕ) : ℤ := ∏ p ∈ S, (p:ℤ)^e p

theorem inert_fourth_budget {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (S : Finset ℕ) (e : ℕ → ℕ) (hp : ∀ p ∈ S, p.Prime) (hi : ∀ p ∈ S, p % 3=2)
    (row : ∀ p ∈ S, ∀ j, (p:ℤ)^e p ∣ g 2 j) (j k : Fin 3) :
    (part S e)^4 ∣ (g 0 k-g 0 j)*(g 1 k-g 1 j) := by
  unfold part
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro p pm q qm ne
    exact ((((Nat.coprime_primes (hp p pm) (hp q qm)).mpr ne).isCoprime.pow).pow)
  · intro p pm
    rw [← pow_mul,mul_comm]
    by_cases z : e p=0
    · simp [z]
    · exact inert_fourth_local hg prim (hp p pm) (hi p pm) (Nat.pos_of_ne_zero z) (row p pm) j k

/-- One orientation's entire eligible contribution to the largest root is
at most its square root, without a cap on the number of primes. -/
theorem inert_far_line_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (S : Finset ℕ) (e : ℕ → ℕ) (hp : ∀ p ∈ S, p.Prime) (hi : ∀ p ∈ S, p % 3=2)
    (row : ∀ p ∈ S, ∀ j, (p:ℤ)^e p ∣ g 2 j) {j k : Fin 3} (jk : j<k) :
    (part S e)^2 < g 2 2 := by
  let Z := g 2 2
  let x := g 0 k-g 0 j
  let y := g 1 k-g 1 j
  have xp : 0<x := sub_pos.mpr (hg.2.2.1 0 jk)
  have yp : 0<y := sub_pos.mpr (hg.2.2.1 1 jk)
  have zp : 0<Z := hg.2.1 2 2
  have top (i : Fin 3) : g i k≤Z :=
    ((hg.2.2.1 i).monotone (Fin.le_last k)).trans ((hg.2.2.2.1 2).monotone (Fin.le_last i))
  have xz : x<Z := by dsimp [x]; linarith only [top 0,hg.2.1 0 j]
  have yz : y<Z := by dsimp [y]; linarith only [top 1,hg.2.1 1 j]
  have a : (part S e)^4 ≤ x*y :=
    Int.le_of_dvd (mul_pos xp yp) (inert_fourth_budget hg prim S e hp hi row j k)
  have b : x*y < Z^2 := by
    rw [pow_two]
    exact mul_lt_mul'' xz yz xp.le yp.le
  have c : ((part S e)^2)^2 < Z^2 := by simpa only [←pow_mul] using a.trans_lt b
  exact (pow_lt_pow_iff_left₀ (sq_nonneg _) zp.le (by decide : (2:ℕ)≠0)).mp c

theorem height_of_bounded_complement {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (S : Finset ℕ) (e : ℕ → ℕ) (hp : ∀ p ∈ S, p.Prime) (hi : ∀ p ∈ S, p % 3=2)
    (row : ∀ p ∈ S, ∀ j, (p:ℤ)^e p ∣ g 2 j) {m : ℤ}
    (factor : g 2 2=part S e*m) : g 2 2 < m^2 := by
  have ap : 0<part S e := by
    exact Finset.prod_pos (fun p h => pow_pos (by exact_mod_cast (hp p h).pos) _)
  have h := inert_far_line_height hg prim S e hp hi row (show (0:Fin 3)<1 by decide)
  rw [factor,pow_two] at h
  have le : part S e < m := (mul_lt_mul_iff_right₀ ap).mp h
  rw [factor,pow_two]
  exact mul_lt_mul_of_pos_right le (ap.trans le)

/-- The selected primes carry their exact depth in the largest root. -/
def fullFarInertPrimes (g : Grid ℤ) : Finset ℕ := by
  classical
  exact (g 2 2).natAbs.primeFactors.filter (fun p => p % 3=2 ∧
    ∀ j, (p:ℤ)^padicValInt p (g 2 2) ∣ g 2 j)

def fullFarInertPart (g : Grid ℤ) : ℤ :=
  part (fullFarInertPrimes g) (fun p => padicValInt p (g 2 2))

theorem full_far_inert_height {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    (fullFarInertPart g)^2 < g 2 2 := by
  have mem {p : ℕ} (h : p∈fullFarInertPrimes g) := Finset.mem_filter.mp h
  apply inert_far_line_height hg prim (fullFarInertPrimes g) (fun p => padicValInt p (g 2 2))
  · exact fun _ h => Nat.prime_of_mem_primeFactors (mem h).1
  · exact fun _ h => (mem h).2.1
  · exact fun _ h => (mem h).2.2
  · exact (show (0:Fin 3)<1 by decide)

private theorem equal_cube_sum {p m : ℕ} (hp : p.Prime) {x y z : ℤ}
    (nx : ¬ (p:ℤ) ∣ x-y) (ny : ¬ (p:ℤ) ∣ x-z) (nz : ¬ (p:ℤ) ∣ y-z)
    (xy : (p:ℤ)^m ∣ x^3-y^3) (xz : (p:ℤ)^m ∣ x^3-z^3) :
    (p:ℤ)^m ∣ x+y+z := by
  have cancel {a b : ℤ} (na : ¬ (p:ℤ) ∣ a) (d : (p:ℤ)^m∣a*b) : (p:ℤ)^m∣b :=
    (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr na).pow_left).dvd_of_dvd_mul_left d
  have q₁ := cancel nx (cube_fact x y ▸ xy)
  have q₂ := cancel ny (cube_fact x z ▸ xz)
  apply cancel nz
  rw [show (y-z)*(x+y+z)=Q x y-Q x z by unfold Q; ring]
  exact dvd_sub q₁ q₂

/-- This pointwise bound applies to split primes, inert primes, and 3. -/
theorem far_line_full_power_limit {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {p n : ℕ} (hp : p.Prime) (np : 0<n) (line : ∀ j, (p:ℤ)^n ∣ g 2 j) :
    (p:ℤ)^(3*n) < 3*g 2 2 := by
  let Z := g 2 2
  have zp : 0<Z := hg.2.1 _ _
  have far i j k : (p:ℤ)^(3*n) ∣ g i k^3-g i j^3 := by
    simpa only [← pow_mul,mul_comm n 3] using far_cube_dvd hg line i j k
  obtain ⟨i,it,un⟩ := far_unit_row hg prim hp np line
  have px j : 0<g i j := hg.2.1 _ _
  have top j : g i j<Z := (((hg.2.2.1 i).monotone (Fin.le_last j)).trans_lt
    (hg.2.2.2.1 2 (lt_of_le_of_ne (Fin.le_last i) it)))
  by_cases p3 : p=3
  · subst p
    let x := g i 1
    let y := g i 0
    have d : (3:ℤ)^(3*n) ∣ x^3-y^3 := far i 0 1
    have a : (3:ℤ) ∣ x-y := RationalGapDenominator.root_congr_three (by
      simpa only [pow_one] using (pow_dvd_pow (3:ℤ) (show 1≤3*n by omega)).trans d)
    obtain ⟨u,eu,nu⟩ := RationalGapDenominator.Q_three (un 1) a
    rw [cube_fact,eu,← mul_left_comm,show 3*n=1+(3*n-1) by omega,pow_add,pow_one] at d
    have d₁ := (mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)).mp d
    have cp : IsCoprime ((3:ℤ)^(3*n-1)) u := ((Nat.prime_iff_prime_int.mp Nat.prime_three).coprime_iff_not_dvd.mpr nu).pow_left
    have d₂ : (3:ℤ)^(3*n-1)∣x-y := cp.dvd_of_dvd_mul_right d₁
    have pos : 0<x-y := sub_pos.mpr (hg.2.2.1 i (by decide))
    have q := Int.le_of_dvd pos d₂
    have t : x-y<Z := by dsimp [x,y]; linarith only [top 1,px 0]
    rw [show 3*n=1+(3*n-1) by omega,pow_add,pow_one]
    exact mul_lt_mul_of_pos_left (q.trans_lt t) (by decide)
  · rcases lt_or_ge ((p:ℤ)^(3*n)) Z with small|large
    · exact small.trans (by omega)
    have sep {a b : Fin 3} (ab : a < b) : ¬ (p:ℤ) ∣ g i a-g i b :=
      WholeSquareRootPairSieve.ordinary_difference_unit hp p3 (px a) (px b)
        (top a).le (top b).le (hg.2.2.1 i ab).ne (un a) large (far i b a)
    have d := equal_cube_sum hp (sep (show (0:Fin 3)<1 by decide))
      (sep (show (0:Fin 3)<2 by decide)) (sep (show (1:Fin 3)<2 by decide))
      (far i 1 0) (far i 2 0)
    exact (Int.le_of_dvd (add_pos (add_pos (px 0) (px 1)) (px 2)) d).trans_lt (by
      linarith only [top 0,top 1,top 2])

private theorem full_far_mem {g : Grid ℤ} {p : ℕ} (h : p∈fullFarInertPrimes g) :
    p.Prime ∧ (p:ℤ) ∣ g 2 2 ∧ p % 3=2 ∧ ∀ j, (p:ℤ)^padicValInt p (g 2 2) ∣ g 2 j := by
  obtain ⟨hp0, h⟩ := Finset.mem_filter.mp h
  obtain ⟨hp,dp,_⟩ := Nat.mem_primeFactors.mp hp0
  exact ⟨hp,Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using dp),h⟩

private theorem full_far_pos (g : Grid ℤ) : 0<fullFarInertPart g := by
  unfold fullFarInertPart part
  exact Finset.prod_pos (fun p h => pow_pos (by exact_mod_cast (full_far_mem h).1.pos) _)

theorem full_far_row_steps {g : Grid ℤ} (hg : SortedRootGrid g) :
    WholeSquareRootStepProduct.RowSteps g (fullFarInertPart g) := by
  intro i j k
  unfold fullFarInertPart part
  apply Finset.prod_dvd_of_coprime
  · intro p pm q qm ne
    exact (((Nat.coprime_primes (full_far_mem pm).1 (full_far_mem qm).1).mpr ne).isCoprime.pow)
  · intro p pm
    obtain ⟨hp,_,hi,row⟩ := full_far_mem pm
    apply inert_step hp hi
    simpa only [← pow_mul,mul_comm (padicValInt p (g 2 2)) 3] using far_cube_dvd hg row i j k

/-- The two far lines select disjoint full supports in a primitive grid. -/
theorem full_far_parts_dvd {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    fullFarInertPart g*fullFarInertPart (SixGaps.transpose g) ∣ g 2 2 := by
  classical
  let S := fullFarInertPrimes g
  let T := fullFarInertPrimes (SixGaps.transpose g)
  let f (p : ℕ) := (p:ℤ)^padicValInt p (g 2 2)
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro p pm qm
    obtain ⟨hp,pZ,_,r⟩ := full_far_mem pm
    obtain ⟨_,_,_,c⟩ := full_far_mem qm
    let : Fact p.Prime := ⟨hp⟩
    have e : 1≤padicValInt p (g 2 2) := ((padicValInt_dvd_iff _ _).mp
      (by simpa only [pow_one] using pZ)).resolve_left (hg.2.1 2 2).ne'
    have h : (p:ℤ) ∣ f p := by simpa only [f,pow_one] using pow_dvd_pow (p:ℤ) e
    refine prim p hp (fun i j => RationalGapDenominator.prime_dvd_of_dvd_cube hp ?_)
    rw [show g i j^3=g i 2^3+g 2 j^3-g 2 2^3 by linarith only [AxialSearch.rectangle hg i 2 j 2]]
    exact dvd_sub (dvd_add (dvd_pow (h.trans (c i)) (by decide : (3:ℕ)≠0))
      (dvd_pow (h.trans (r j)) (by decide : (3:ℕ)≠0))) (dvd_pow pZ (by decide : (3:ℕ)≠0))
  have hp (p : ℕ) (h : p∈S∪T) : p.Prime := by
    rcases Finset.mem_union.mp h with x|x
    · exact (full_far_mem x).1
    · exact (full_far_mem x).1
  change (∏ p ∈ S, f p)*(∏ p ∈ T, f p) ∣ g 2 2
  rw [←Finset.prod_union dis]
  apply Finset.prod_dvd_of_coprime
  · intro p pm q qm ne
    exact (((Nat.coprime_primes (hp p pm) (hp q qm)).mpr ne).isCoprime.pow)
  · intro p pm
    let : Fact p.Prime := ⟨hp p pm⟩
    exact padicValInt_dvd _

private theorem three_not_dvd_far (g : Grid ℤ) : ¬ (3:ℤ) ∣ fullFarInertPart g := by
  intro d
  unfold fullFarInertPart part at d
  have hp := Nat.prime_iff_prime_int.mp Nat.prime_three
  obtain ⟨p,pm,dp⟩ := (hp.dvd_finsetProd_iff _).mp d
  have h := full_far_mem pm
  have dp' : (3:ℤ) ∣ p := hp.dvd_of_dvd_pow dp
  have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h.1).mp (by exact_mod_cast dp')
  have bad := h.2.2.1
  rw [← e] at bad
  norm_num at bad

/-- The two oriented contributions leave a complementary factor at least
thirteen. The extra three uses the universal mixed-difference divisibility. -/
theorem full_far_complement {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    ∃ m : ℤ, 13 ≤ m ∧ g 2 2=fullFarInertPart g*fullFarInertPart (SixGaps.transpose g)*m := by
  let T := SixGaps.transpose g
  let A := fullFarInertPart g
  let B := fullFarInertPart T
  have pp : 0<A*B := mul_pos (full_far_pos g) (full_far_pos T)
  have row := full_far_row_steps hg
  have col : WholeSquareRootStepProduct.ColSteps g B := full_far_row_steps (AxialSearch.transpose_grid hg)
  have cp : IsCoprime (3:ℤ) (A*B) := by
    apply (Nat.prime_iff_prime_int.mp Nat.prime_three).coprime_iff_not_dvd.mpr
    exact fun h => ((Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_or_dvd h).elim
      (three_not_dvd_far g) (three_not_dvd_far T)
  have rect {i k j l : Fin 3} (ik : i<k) (jl : j<l) :
      3*(A*B) ≤ g i l+g k j-g i j-g k l := by
    have h := AxialSearch.rectangle hg i k j l
    apply Int.le_of_dvd (mixed_difference_pos _ _ _ _ (hg.2.1 i j) (hg.2.2.1 i jl) (hg.2.2.2.1 j ik)
      (by linarith only [h]))
    apply cp.mul_dvd
    · exact (show (3:ℤ)∣6 by decide).trans (six_dvd_mixed_difference _ _ _ _ (by linarith only [h]))
    · exact WholeSquareRootStepProduct.grid_product hg prim row col i k j l
  have outer : 12*(A*B) ≤ g 0 2+g 2 0-g 0 0-g 2 2 := by
    linarith only [rect (show (0:Fin 3)<1 by decide) (show (0:Fin 3)<1 by decide),
      rect (show (0:Fin 3)<1 by decide) (show (1:Fin 3)<2 by decide),
      rect (show (1:Fin 3)<2 by decide) (show (0:Fin 3)<1 by decide),
      rect (show (1:Fin 3)<2 by decide) (show (1:Fin 3)<2 by decide)]
  have h : 12*(A*B)<g 2 2 := by
    linarith only [outer,hg.2.1 0 0,hg.2.2.1 2 (show (0:Fin 3)<2 by decide),
      hg.2.2.2.1 2 (show (0:Fin 3)<2 by decide)]
  obtain ⟨m,hm⟩ := full_far_parts_dvd hg prim
  have hm' : g 2 2=(A*B)*m := hm
  rw [hm',mul_comm (A*B) m] at h
  exact ⟨m,by have := (mul_lt_mul_iff_left₀ pp).mp h; omega,hm⟩

#print axioms inert_step
#print axioms inert_fourth_local
#print axioms inert_fourth_budget
#print axioms inert_far_line_height
#print axioms height_of_bounded_complement
#print axioms full_far_inert_height
#print axioms far_line_full_power_limit
#print axioms full_far_row_steps
#print axioms full_far_parts_dvd
#print axioms full_far_complement

end OMA.SemiMagicCubes.WholeSquareDenominatorLineBudget
