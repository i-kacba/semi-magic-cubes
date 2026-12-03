import WholeSquareMomentNumerator

/-! A parity readout covers the equal-depth binary phases with balanced transversals. -/
namespace OMA.SemiMagicCubes.WholeSquareParityNumerator

open ResearchClaims
open WholeSquareOrdinaryTransversals (even odd ordinary strict_cross_order)
open WholeSquareCofactorCenterCRT (total)
open WholeSquareMomentNumerator (energy covered_at)
open WholeSquareQuarticNumeratorWidth (uncovered)
open scoped BigOperators

def reading (b : Bool) (g : Grid ℤ) := if b then even g else odd g

def cut (b : Bool) (g : Grid ℤ) :=
  if b then even g 1-even g 0 else odd g 2-odd g 0

def carrier (b : Bool) (g : Grid ℤ) (r : ℤ) := energy (reading b g) r*cut b g

def variance (L : Fin 3 → ℤ) :=
  (L 0-L 1)^2+(L 1-L 2)^2+(L 2-L 0)^2

theorem parity_sum (b : Bool) (g : Grid ℤ) :
    reading b g 0 + reading b g 1 + reading b g 2=total g := by
  cases b <;> simp [reading,even,odd,ordinary,total,Fin.sum_univ_three,Matrix.cons_val_two] <;> ring

theorem energy_formula (b : Bool) {g : Grid ℤ} {r : ℤ} (hr : total g=3*r) :
    3*energy (reading b g) r = variance (reading b g) := by
  have h := (parity_sum b g).trans hr
  simp only [energy,Fin.sum_univ_three,variance]
  linear_combination (reading b g 0+reading b g 1+reading b g 2-3*r)*h

private theorem count_test {p : ℕ} [f : Fact p.Prime] (p7 : 7<p)
    {c : Fin 3 → Fin 4} :
    (variance (fun i => (c i).val) : ZMod p)=0 ↔ c 0=c 1 ∧ c 1=c 2 := by
  let N (a b c : Fin 4) := variance ![(a.val:ℤ),(b.val:ℤ),(c.val:ℤ)]
  have table : ∀ a b c : Fin 4, N a b c=0 ∧ a=b ∧ b=c ∨
      (N a b c=2 ∨ N a b c=6 ∨ N a b c=8 ∨ N a b c=14 ∨ N a b c=18) ∧ ¬ (a=b ∧ b=c) := by
    decide +kernel
  have eq : (fun i => ((c i).val : ℤ)) = ![((c 0).val:ℤ),((c 1).val:ℤ),((c 2).val:ℤ)] := by
    funext i
    fin_cases i <;> rfl
  have p8 : ¬ p∣8 := by
    intro h
    have d := f.out.dvd_of_dvd_pow (n:=3) (by simpa using h : p∣2^3)
    exact (not_le_of_gt (show p>2 by omega)) (Nat.le_of_dvd (by decide) d)
  have p14 : ¬ p∣14 := by
    intro h
    have d := f.out.dvd_mul.mp (show p∣2*7 from h)
    rcases d with d|d
    · exact (not_le_of_gt (show p>2 by omega)) (Nat.le_of_dvd (by decide) d)
    · exact (not_le_of_gt p7) (Nat.le_of_dvd (by decide) d)
  have p18 : ¬ p∣18 := by
    intro h
    have d := f.out.dvd_mul.mp (show p∣2*9 from h)
    rcases d with d|d
    · exact (not_le_of_gt (show p>2 by omega)) (Nat.le_of_dvd (by decide) d)
    · have dd := f.out.dvd_of_dvd_pow (n:=2) (show p∣3^2 from d)
      exact (not_le_of_gt (show p>3 by omega)) (Nat.le_of_dvd (by decide) dd)
  have unit : ∀ n : ℕ, (n=2 ∨ n=6 ∨ n=8 ∨ n=14 ∨ n=18) → ((n:ℤ):ZMod p)≠0 := by
    intro n hn h
    have dvd : p∣n := by exact_mod_cast ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    rcases hn with rfl|rfl|rfl|rfl|rfl
    · exact (not_le_of_gt (show p>2 by omega)) (Nat.le_of_dvd (by decide) dvd)
    · exact (not_le_of_gt (show p>6 by omega)) (Nat.le_of_dvd (by decide) dvd)
    · exact p8 dvd
    · exact p14 dvd
    · exact p18 dvd
  rw [eq]
  have casesN := table (c 0) (c 1) (c 2)
  dsimp only [N] at casesN
  rcases casesN with ⟨h,hab,hbc⟩|⟨h,ne⟩
  · exact ⟨fun _ => ⟨hab,hbc⟩,fun _ => by rw [h,Int.cast_zero]⟩
  · have u : ((variance (![↑(c 0).val,↑(c 1).val,↑(c 2).val] : Fin 3 → ℤ) : ℤ) : ZMod p)≠0 := by
      rcases h with h|h|h|h|h <;> rw [h] <;> apply unit <;> simp
    simp [u,ne]

/-- At split primes greater than seven, the three binary intersection counts
must agree for the associated quadratic readout to have any depth. -/
theorem binary_energy_iff {p : ℕ} [Fact p.Prime] (p7 : 7<p)
    (b : Bool) {g : Grid ℤ} {r : ℤ} (hr : total g=3*r)
    {a d : ZMod p} (hd : d≠0) {c : Fin 3 → Fin 4}
    (phase : ∀ i, (reading b g i : ZMod p)=a+d*(c i).val) :
    (p:ℤ) ∣ energy (reading b g) r ↔ c 0=c 1 ∧ c 1=c 2 := by
  have identity : (3:ZMod p)*(energy (reading b g) r : ZMod p)=
      d^2*(variance (fun i => ↑(c i).val) : ZMod p) := by
    calc
      _ = (variance (reading b g) : ZMod p) := by
        have e := congrArg (Int.castRingHom (ZMod p)) (energy_formula b hr)
        simpa only [map_mul,map_ofNat,Int.coe_castRingHom] using e
      _ = _ := by
        simp only [variance,Int.cast_add,Int.cast_sub,Int.cast_pow,phase,Int.cast_natCast]
        ring
  have h3 : (3:ZMod p)≠0 := by
    intro e
    have pp : (p:ℤ)∣3 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp (by exact_mod_cast e)
    have q : p∣3 := by exact_mod_cast pp
    exact (not_le_of_gt (show p>3 by omega)) (Nat.le_of_dvd (by decide) q)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  calc
    _ ↔ (3:ZMod p)*(energy (reading b g) r : ZMod p)=0 := by
      rw [mul_eq_zero,or_iff_right h3]
    _ ↔ _ := by rw [identity,mul_eq_zero,or_iff_right (pow_ne_zero _ hd),count_test p7]

/-- A common congruence with the ordinary center on one parity supplies
three copies of its modulus on that parity's cubic carrier. -/
theorem carrier_dvd (b : Bool) {g : Grid ℤ} {r q : ℤ}
    (h : ∀ i, q∣reading b g i-r) : q^3∣carrier b g r := by
  have energy_dvd : q^2 ∣ energy (reading b g) r :=
    Finset.dvd_sum fun i _ => pow_dvd_pow_of_dvd (h i) _
  have gap (i j : Fin 3) : q∣reading b g i-reading b g j := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (h i) (h j)
  have cut_dvd : q∣cut b g := by
    cases b
    · exact gap 2 0
    · exact gap 1 0
  rw [pow_succ]
  exact mul_dvd_mul energy_dvd cut_dvd

theorem positive_carrier {g : Grid ℤ} (hg : SortedRootGrid g) (b : Bool) (r : ℤ) :
    0 < carrier b g r := by
  obtain ⟨a,_,c,_,_,_,_,d,_⟩ := strict_cross_order hg
  have h : 0 < cut b g := by
    cases b
    · exact sub_pos.mpr d
    · exact sub_pos.mpr (a.trans c)
  have e : 0 < energy (reading b g) r := by
    by_contra! h0
    have x := sq_nonneg (reading b g 0-r)
    have y := sq_nonneg (reading b g 1-r)
    have z := sq_nonneg (reading b g 2-r)
    simp only [energy,Fin.sum_univ_three] at h0
    have zero0 : (reading b g 0-r)^2=0 := by linarith only [x,y,z,h0]
    have zero1 : (reading b g 1-r)^2=0 := by linarith only [x,y,z,h0]
    have zero2 : (reading b g 2-r)^2=0 := by linarith only [x,y,z,h0]
    have x0 : reading b g 0=r := by
      rw [pow_two,mul_self_eq_zero] at zero0
      exact sub_eq_zero.mp zero0
    have y0 : reading b g 1=r := by
      rw [pow_two,mul_self_eq_zero] at zero1
      exact sub_eq_zero.mp zero1
    have z0 : reading b g 2=r := by
      rw [pow_two,mul_self_eq_zero] at zero2
      exact sub_eq_zero.mp zero2
    cases b <;> simp [reading] at x0 y0 z0 <;> simp [cut,x0,y0,z0] at h
  exact mul_pos e h

theorem carrier_height {g : Grid ℤ} (hg : SortedRootGrid g) {r : ℤ}
    (hr : total g=3*r) (b : Bool) : carrier b g r ≤ 81*(g 2 2)^3 := by
  let Z := g 2 2
  have zp : 0<Z := hg.2.1 2 2
  have cell (i j : Fin 3) : g i j≤Z :=
    ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))
  have trans (b : Bool) (i : Fin 3) : 0≤reading b g i ∧ reading b g i≤3*Z := by
    have low (σ : Fin 3 → Fin 3) : 0≤ordinary g σ := by
      unfold ordinary
      linarith only [hg.2.1 0 (σ 0),hg.2.1 1 (σ 1),hg.2.1 2 (σ 2)]
    have high (σ : Fin 3 → Fin 3) : ordinary g σ≤3*Z := by
      unfold ordinary
      linarith only [cell 0 (σ 0),cell 1 (σ 1),cell 2 (σ 2)]
    cases b <;> fin_cases i <;> exact ⟨low _,high _⟩
  have rr := (parity_sum b g).trans hr
  have range : 0≤r ∧ r≤3*Z := by
    constructor <;> linarith only [rr,(trans b 0).1,(trans b 1).1,(trans b 2).1,
      (trans b 0).2,(trans b 1).2,(trans b 2).2]
  have sq (i : Fin 3) : (reading b g i-r)^2≤(3*Z)^2 := by
    have h : |reading b g i-r|≤3*Z := by
      rw [abs_le]
      constructor <;> linarith only [range.1,range.2,(trans b i).1,(trans b i).2]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have en : energy (reading b g) r≤27*Z^2 := by
    simp only [energy,Fin.sum_univ_three]
    nlinarith only [sq 0,sq 1,sq 2]
  have c : cut b g≤3*Z := by
    cases b
    · exact (sub_le_self _ (trans false 0).1).trans (trans false 2).2
    · exact (sub_le_self _ (trans true 0).1).trans (trans true 1).2
  have ep : 0≤energy (reading b g) r :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    carrier b g r ≤ energy (reading b g) r*(3*Z) := mul_le_mul_of_nonneg_left c ep
    _ ≤ (27*Z^2)*(3*Z) := mul_le_mul_of_nonneg_right en (by positivity)
    _ = _ := by ring

def permutationMask (π : Equiv.Perm (Fin 3)) : Grid ℤ :=
  fun i j => if π i=j then 1 else 0

private theorem permutation_balance :
    ∀ π : Equiv.Perm (Fin 3), ∃ b : Bool, ∀ i, reading b (permutationMask π) i=1 := by
  decide +kernel

/-- A binary phase whose minority cells are a permutation reaches the
ordinary center on every transversal of one parity. -/
theorem permutation_center_dvd {n : ℕ} (three : IsUnit (3:ZMod n))
    {g : Grid ℤ} {r : ℤ} (hr : total g=3*r)
    (π : Equiv.Perm (Fin 3)) {a d : ZMod n}
    (h : ∀ i j, (g i j : ZMod n)=a+d*(permutationMask π i j : ZMod n)) :
    ∃ b : Bool, ∀ i, (n:ℤ) ∣ reading b g i-r := by
  obtain ⟨b,hb⟩ := permutation_balance π
  have read (i : Fin 3) : (reading b g i : ZMod n)=3*a+d := by
    have sum : (reading b g i : ZMod n)=3*a+d*(reading b (permutationMask π) i : ZMod n) := by
      cases b <;> fin_cases i <;> simp [reading,even,odd,ordinary,Matrix.cons_val_two,h] <;> ring
    rw [sum,hb,Int.cast_one,mul_one]
  have sum : (3:ZMod n)*(r:ZMod n)=3*(3*a+d) := by
    have e := congrArg (Int.castRingHom (ZMod n)) ((parity_sum b g).trans hr)
    simp only [map_add,map_mul,Int.coe_castRingHom,read,Int.cast_ofNat] at e
    linear_combination -e
  have rmod := three.mul_left_cancel sum
  exact ⟨b,fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    simp only [Int.cast_sub,read,rmod,sub_self])⟩

theorem parity_cover {p : ℕ} [Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    {s : ℕ} (b : Bool) (r : ℤ)
    (hΔ : padicValInt p (SixGaps.gapProduct g) ≤ 6*s)
    (hJ : 6*s ≤ padicValInt p (WholeSquarePairContentHeight.rootSteps g))
    (h : ∀ i, (p:ℤ)^s∣reading b g i-r) :
    padicValInt p (uncovered g (carrier b g r))=0 := by
  have pos := positive_carrier hg b r
  have d := carrier_dvd b h
  rw [←pow_mul,Nat.mul_comm] at d
  have deep := (padicValInt_dvd_iff (p:=p) _ _).mp d
  exact covered_at hg pos.ne' hΔ hJ (deep.resolve_left pos.ne')

/-- Partitioning a finite set of primes by its chosen parity gives one
divisor for each of the two carriers. -/
theorem parity_products (g : Grid ℤ) (r : ℤ) (T : Finset ℕ) (s : ℕ → ℕ)
    (b : ℕ → Bool) (prime : ∀ p∈T, p.Prime)
    (h : ∀ p∈T, ∀ i, (p:ℤ)^s p∣reading (b p) g i-r) (B : Bool) :
    (∏ p ∈ T.filter (fun p => b p=B), (p:ℤ)^(3*s p)) ∣ carrier B g r := by
  apply DeterminantCredit.combine_primes
  · intro p hp
    exact prime p (Finset.mem_filter.mp hp).1
  · intro p hp
    obtain ⟨pt,hb⟩ := Finset.mem_filter.mp hp
    rw [Nat.mul_comm,pow_mul]
    exact carrier_dvd B (by simpa only [hb] using h p pt)

#print axioms parity_sum
#print axioms energy_formula
#print axioms binary_energy_iff
#print axioms carrier_dvd
#print axioms positive_carrier
#print axioms carrier_height
#print axioms permutation_center_dvd
#print axioms parity_cover
#print axioms parity_products

end OMA.SemiMagicCubes.WholeSquareParityNumerator
