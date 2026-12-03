import WholeSquareRarityCusp
import WholeSquareDeterminantCount
import Mathlib.Data.Finset.Powerset

/-! A finite count in a height window from the actual outer row and
the two small-row gap divisors. Only the first row needs the height cap. -/
namespace OMA.SemiMagicCubes.WholeSquareRarityCuspCount

open ResearchClaims AxialSearch PrimitiveRoots
open scoped BigOperators

private theorem cube_mono : StrictMono (fun x : ℤ => x^3) :=
  Odd.strictMono_pow (by decide : Odd 3)

def stepL (g : Grid ℤ) := g 2 1-g 2 0
def stepR (g : Grid ℤ) := g 2 2-g 2 1
def firstGap (g : Grid ℤ) := g 2 1^3-g 2 0^3

theorem span_bound {g : Grid ℤ} (hg : SortedRootGrid g) :
    (stepL g+stepR g)*g 2 2^2 < g 0 2^3-g 0 0^3 := by
  let x := g 2 0
  let z := g 2 2
  have xp : 0<x := hg.2.1 2 0
  have xz : x<z := hg.2.2.1 2 (by decide)
  have zg : 0<z := xp.trans xz
  calc
    (stepL g+stepR g)*g 2 2^2 = (z-x)*z^2 := by dsimp [stepL,stepR,x,z]; ring
    _ < (z-x)*(z^2+z*x+x^2) := mul_lt_mul_of_pos_left
      (by linarith only [mul_pos zg xp,sq_nonneg x]) (sub_pos.mpr xz)
    _ = z^3-x^3 := by ring
    _ = g 0 2^3-g 0 0^3 := by
      dsimp [x,z]
      linarith only [rectangle hg 2 0 2 0]

/-- Two positive steps of size at least M require the entire two-step
cube span. The first row supplies that very same span. -/
theorem exact_minimum_span {g : Grid ℤ} (hg : SortedRootGrid g) {M : ℤ}
    (l : M ≤ stepL g) (r : M ≤ stepR g) :
    0 < g 2 2-2*M ∧
      g 2 2^3-(g 2 2-2*M)^3 ≤ g 0 2^3-g 0 0^3 := by
  have e : g 2 0≤g 2 2-2*M := by
    unfold stepL at l
    unfold stepR at r
    omega
  have b := cube_mono.monotone e
  refine ⟨(hg.2.1 2 0).trans_le e,?_⟩
  linarith only [b,rectangle hg 0 2 0 2]

theorem inert_gaps {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (S : Finset ℕ) (k : ℕ → ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p % 3 = 2 ∧ 0 < k p)
    (small : ∀ p ∈ S, ∀ i j : Fin 3, i < 2 → (p : ℤ)^(k p) ∣ g i j) :
    let D := ∏ p ∈ S, (p:ℤ)^k p
    D^3 ∣ stepL g ∧ D^3 ∣ stepR g ∧
      2*D^3*g 2 2^2 < g 0 2^3-g 0 0^3 := by
  dsimp only
  have power : (∏ p ∈ S, (p:ℤ)^k p)^3 = ∏ p ∈ S, (p:ℤ)^(3*k p) := by
    rw [← Finset.prod_pow]
    simp only [← pow_mul,Nat.mul_comm]
  rw [power]
  have pair (j l : Fin 3) : (∏ p ∈ S, (p:ℤ)^(3*k p)) ∣ g 2 l-g 2 j := by
    apply DeterminantCredit.combine_primes (fun p => 3*k p) (fun p h => (hs p h).1)
    exact fun p h => WholeSquareRarityCusp.inert_spacing hg prim (hs p h).1
      (hs p h).2.1 (hs p h).2.2 (small p h) j l
  exact ⟨pair 0 1,pair 1 2,WholeSquareRarityCusp.joint_cutoff hg prim S k hs small⟩

/-- A bound from the first row alone, with an explicit loss at nonunit
heights. It is the same modulus for both consecutive bottom steps. -/
theorem first_row_modulus {g : Grid ℤ} (hg : SortedRootGrid g) {p k : ℕ}
    [Fact p.Prime] (hi : p % 3=2)
    (small : ∀ j, (p:ℤ)^k∣g 0 j) (j : Fin 3) :
    (p:ℤ)^(3*k-2*min k (padicValInt p (g 2 2))) ∣ g 2 2-g 2 j := by
  by_cases same : j=2
  · subst j
    rw [sub_self]
    exact dvd_zero _
  have lt : g 2 j<g 2 2 := hg.2.2.1 2 (by omega)
  have e : g 2 2^3-g 2 j^3=g 0 2^3-g 0 j^3 := by
    linarith only [rectangle hg 0 2 j 2]
  have div : (p:ℤ)^(3*k) ∣ g 2 2^3-g 2 j^3 := by
    rw [e,Nat.mul_comm 3 k,pow_mul]
    exact dvd_sub (pow_dvd_pow_of_dvd (small 2) 3) (pow_dvd_pow_of_dvd (small j) 3)
  have w := ((padicValInt_dvd_iff (p:=p) _ _).mp div).resolve_left
    (sub_ne_zero.mpr (cube_mono lt).ne')
  have jn := (hg.2.1 2 j).ne'
  have zn := (hg.2.1 2 2).ne'
  have a := NonunitGapDeterminant.diff_val (p:=p) hi jn zn lt.ne
  have b := NonunitGapDeterminant.min_le_diff (p:=p) lt.ne
  apply (padicValInt_dvd_iff _ _).mpr
  exact Or.inr (by omega)

def limit (X T D : ℕ) := (T^3-D^3-1)/(D^3*X^2)

abbrev RowCusp (Z T D : ℕ) :=
  {g : Grid ℤ // SortedRootGrid g ∧ (Z:ℤ)≤g 2 2 ∧ g 2 2<2*(Z:ℤ) ∧
    g 0 2≤(T:ℤ) ∧ (D:ℤ)∣g 0 0 ∧ (D:ℤ)^3∣stepL g ∧ (D:ℤ)^3∣stepR g}

private theorem exact_steps {Z T D : ℕ} (dp : 0<D) (g : RowCusp Z T D) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧
      stepL g.val=(D:ℤ)^3*(a:ℤ) ∧ stepR g.val=(D:ℤ)^3*(b:ℤ) ∧
      a+b≤limit (g.val 2 2).toNat T D := by
  have hg := g.property.1
  have lp : 0<stepL g.val := sub_pos.mpr (hg.2.2.1 2 (by decide))
  have rp : 0<stepR g.val := sub_pos.mpr (hg.2.2.1 2 (by decide))
  have Xp : 0<g.val 2 2 := hg.2.1 2 2
  obtain ⟨a,ha⟩ := g.property.2.2.2.2.2.1
  obtain ⟨b,hb⟩ := g.property.2.2.2.2.2.2
  have Dp : (0:ℤ)<(D:ℤ)^3 := by positivity
  have ap : 0<a := pos_of_mul_pos_right (ha ▸ lp) Dp.le
  have bp : 0<b := pos_of_mul_pos_right (hb ▸ rp) Dp.le
  have d0 := Int.le_of_dvd (hg.2.1 0 0) g.property.2.2.2.2.1
  have first : g.val 0 2^3-g.val 0 0^3 ≤ (T:ℤ)^3-(D:ℤ)^3 := sub_le_sub
    (cube_mono.monotone g.property.2.2.2.1) (cube_mono.monotone d0)
  have h := (span_bound hg).trans_le first
  rw [ha,hb,←mul_add] at h
  have h' : (D:ℤ)^3*g.val 2 2^2*(a+b)+((D:ℤ)^3+1)≤(T:ℤ)^3 := by
    rw [mul_right_comm]
    omega
  have hn : D^3*((g.val 2 2).toNat)^2*(a.toNat+b.toNat)+(D^3+1)≤T^3 := by
    exact_mod_cast (show (D:ℤ)^3*((g.val 2 2).toNat:ℤ)^2*((a.toNat:ℤ)+(b.toNat:ℤ))+
        ((D:ℤ)^3+1)≤(T:ℤ)^3 by
      simpa only [Int.toNat_of_nonneg Xp.le,Int.toNat_of_nonneg ap.le,
        Int.toNat_of_nonneg bp.le] using h')
  have dx : 0<D^3*((g.val 2 2).toNat)^2 := by
    exact Nat.mul_pos (pow_pos dp 3) (pow_pos (by omega) 2)
  refine ⟨a.toNat,b.toNat,by omega,by omega,by simpa [Int.toNat_of_nonneg ap.le] using ha,
    by simpa [Int.toNat_of_nonneg bp.le] using hb,?_⟩
  apply (Nat.le_div_iff_mul_le dx).mpr
  rw [mul_comm]
  omega

private theorem ordered_pair_inj {a b c d : ℕ} (ab : a<b) (cd : c<d)
    (e : ({a,b} : Finset ℕ)={c,d}) : a=c ∧ b=d := by
  have ha : a=c ∨ a=d := by
    have m : a∈({a,b}:Finset ℕ) := by simp
    rwa [e,Finset.mem_insert,Finset.mem_singleton] at m
  have hb : b=c ∨ b=d := by
    have m : b∈({a,b}:Finset ℕ) := by simp
    rwa [e,Finset.mem_insert,Finset.mem_singleton] at m
  omega

abbrev HeightSteps (Z T D : ℕ) :=
  Σ h : Fin Z, ↥((Finset.range (limit (Z+h.val) T D)).powersetCard 2)

private def heightCode {Z T D : ℕ} (g : RowCusp Z T D) : Fin Z :=
  ⟨(g.val 2 2).toNat-Z,by
    have h := g.property.2.1
    have j := g.property.2.2.1
    omega⟩

private theorem height_val {Z T D : ℕ} (g : RowCusp Z T D) :
    Z+(heightCode g).val=(g.val 2 2).toNat := by
  have h := g.property.2.1
  dsimp [heightCode]
  omega

private noncomputable def stepsCode {Z T D : ℕ} (dp : 0<D) (g : RowCusp Z T D) :
    HeightSteps Z T D := by
  classical
  let a := (exact_steps dp g).choose
  let b := (exact_steps dp g).choose_spec.choose
  have h : 0<a ∧ 0<b ∧ _ := (exact_steps dp g).choose_spec.choose_spec
  refine ⟨heightCode g,⟨{a-1,a+b-1},?_⟩⟩
  rw [height_val,Finset.mem_powersetCard]
  refine ⟨?_,?_⟩
  · intro j hj
    have t : j=a-1 ∨ j=a+b-1 := by simpa using hj
    have m := h.2.2.2.2
    rw [Finset.mem_range]
    omega
  · apply Finset.card_eq_two.mpr
    exact ⟨_,_,by have := h.2.1; omega,rfl⟩

private theorem outer_of_code {Z T D : ℕ} (dp : 0<D) {g h : RowCusp Z T D}
    (eq : stepsCode dp g=stepsCode dp h) : g.val 2=h.val 2 := by
  have eh := congrArg (fun z : HeightSteps Z T D => Z+z.1.val) eq
  change Z+(heightCode g).val=Z+(heightCode h).val at eh
  rw [height_val,height_val] at eh
  have he : g.val 2 2=h.val 2 2 := by
    have gp := g.property.1.2.1 2 2
    have hp := h.property.1.2.1 2 2
    omega
  let a := (exact_steps dp g).choose
  let b := (exact_steps dp g).choose_spec.choose
  let c := (exact_steps dp h).choose
  let d := (exact_steps dp h).choose_spec.choose
  have G : 0<a ∧ 0<b ∧ stepL g.val=(D:ℤ)^3*(a:ℤ) ∧
      stepR g.val=(D:ℤ)^3*(b:ℤ) ∧ a+b≤limit (g.val 2 2).toNat T D :=
    (exact_steps dp g).choose_spec.choose_spec
  have H : 0<c ∧ 0<d ∧ stepL h.val=(D:ℤ)^3*(c:ℤ) ∧
      stepR h.val=(D:ℤ)^3*(d:ℤ) ∧ c+d≤limit (h.val 2 2).toNat T D :=
    (exact_steps dp h).choose_spec.choose_spec
  have ec := congrArg (fun z : HeightSteps Z T D => z.2.val) eq
  change ({a-1,a+b-1}:Finset ℕ)={c-1,c+d-1} at ec
  obtain ⟨ea,eb⟩ := ordered_pair_inj (by have := G.2.1; omega) (by have := H.2.1; omega) ec
  have aa : a=c := by have := G.1; have := H.1; omega
  have bb : b=d := by have := G.1; have := H.1; omega
  have le : stepL g.val=stepL h.val := by rw [G.2.2.1,H.2.2.1,aa]
  have re : stepR g.val=stepR h.val := by rw [G.2.2.2.1,H.2.2.2.1,bb]
  unfold stepL stepR at le re
  have e0 : g.val 2 0=h.val 2 0 := by omega
  have e1 : g.val 2 1=h.val 2 1 := by omega
  funext j
  fin_cases j
  · exact e0
  · exact e1
  · exact he

private theorem gap_at {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    g i 1^3-g i 0^3=firstGap g := by
  unfold firstGap
  linarith only [rectangle hg i 2 1 0]

private theorem gap_range {Z T D : ℕ} (g : RowCusp Z T D) :
    (firstGap g.val).toNat ∈ Finset.Icc 1 (T^3) := by
  have eq := gap_at g.property.1 0
  have h : 0<firstGap g.val := eq ▸ sub_pos.mpr (cube_mono (g.property.1.2.2.1 0 (by decide)))
  have cap := cube_mono.monotone ((g.property.1.2.2.1 0).monotone (by decide : (1:Fin 3)≤2))
  have t := cube_mono.monotone g.property.2.2.2.1
  have p := pow_pos (g.property.1.2.1 0 0) 3
  have bound : firstGap g.val≤(T:ℤ)^3 := by linarith only [eq,cap,t,p]
  refine Finset.mem_Icc.mpr ⟨by omega,?_⟩
  exact_mod_cast (show ((firstGap g.val).toNat:ℤ)≤(T:ℤ)^3 by simpa [Int.toNat_of_nonneg h.le] using bound)

private def digitVal {g : Grid ℤ} (hg : SortedRootGrid g) (i : Fin 3) :
    ↥((firstGap g).toNat.divisors) := by
  let d := g i 1-g i 0
  have p : 0<d := sub_pos.mpr (hg.2.2.1 i (by decide))
  have G := gap_at hg i
  have Q : 0<firstGap g := G ▸ sub_pos.mpr (cube_mono (hg.2.2.1 i (by decide)))
  have div : d ∣ firstGap g := by
    have e : g i 0+d=g i 1 := by dsimp [d]; omega
    have t := (WholeSquareSumsetAmplification.gap_step_injective
      (hg.2.1 i 0) (hg.2.1 i 0) p rfl).1
    rwa [e,G] at t
  refine ⟨d.toNat,Nat.mem_divisors.mpr ⟨?_,by omega⟩⟩
  exact_mod_cast (show (d.toNat:ℤ) ∣ ((firstGap g).toNat:ℤ) by
    rwa [Int.toNat_of_nonneg p.le,Int.toNat_of_nonneg Q.le])

private noncomputable def rankDigit {H M : ℕ} (cap : H.divisors.card≤M)
    (p : ↥H.divisors) : Fin M :=
  Fin.castLE (by simpa using cap) (Fintype.equivFin ↥H.divisors p)

private theorem rank_eq {H K M : ℕ} (e : H=K)
    (c : H.divisors.card≤M) (d : K.divisors.card≤M) (x : ↥H.divisors) (y : ↥K.divisors)
    (eq : rankDigit c x=rankDigit d y) : x.val=y.val := by
  subst K
  unfold rankDigit at eq
  exact congrArg Subtype.val
    ((Fintype.equivFin ↥H.divisors).injective ((Fin.castLE_injective _) eq))

private noncomputable def digit {Z T D M : ℕ}
    (cap : ∀ H ∈ Finset.Icc 1 (T^3), H.divisors.card≤M) (g : RowCusp Z T D) (i : Fin 3) :
    Fin M :=
  rankDigit (cap _ (gap_range g)) (digitVal g.property.1 i)

private theorem row_eq {Z T D M : ℕ} {g h : RowCusp Z T D}
    (cap : ∀ H ∈ Finset.Icc 1 (T^3), H.divisors.card≤M)
    (H : firstGap g.val=firstGap h.val) (i : Fin 3)
    (eq : digit cap g i=digit cap h i) (outer : g.val 2=h.val 2) :
    g.val i=h.val i := by
  have s : (g.val i 1-g.val i 0).toNat=(h.val i 1-h.val i 0).toNat := by
    unfold digit at eq
    exact rank_eq (congrArg Int.toNat H) _ _ _ _ eq
  have pg := g.property.1.2.2.1 i (show (0:Fin 3)<1 by decide)
  have ph := h.property.1.2.2.1 i (show (0:Fin 3)<1 by decide)
  have step : g.val i 1-g.val i 0=h.val i 1-h.val i 0 := by omega
  have xeq : g.val i 0=h.val i 0 := by
    apply (WholeSquareSumsetAmplification.gap_step_injective (g.property.1.2.1 i 0)
      (h.property.1.2.1 i 0) (sub_pos.mpr pg) ?_).2
    rw [show g.val i 0+(g.val i 1-g.val i 0)=g.val i 1 by omega,step,
      show h.val i 0+(h.val i 1-h.val i 0)=h.val i 1 by omega,gap_at g.property.1,gap_at h.property.1,H]
  funext j
  apply cube_mono.injective
  have e := rectangle g.property.1 i 2 j 0
  rw [xeq,show g.val 2 j=h.val 2 j from congrFun outer j,
    show g.val 2 0=h.val 2 0 from congrFun outer 0] at e
  linarith only [e,rectangle h.property.1 i 2 j 0]

theorem heightSteps_card (Z T D : ℕ) :
    Nat.card (HeightSteps Z T D) =
      ∑ h : Fin Z, (limit (Z+h.val) T D).choose 2 := by
  classical
  unfold HeightSteps
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro h _
  rw [Nat.card_eq_finsetCard,Finset.card_powersetCard,Finset.card_range]

/-- Every grid has one height, one increasing pair of step cutpoints,
and two ranked divisors of the same horizontal cube gap. -/
theorem count_le (Z T D M : ℕ) (dp : 0<D)
    (cap : ∀ H ∈ Finset.Icc 1 (T^3), H.divisors.card≤M) :
    Nat.card (RowCusp Z T D) ≤
      (∑ h : Fin Z, (limit (Z+h.val) T D).choose 2) * M^2 := by
  let code (g : RowCusp Z T D) := (stepsCode dp g,digit cap g 0,digit cap g 1)
  have inj : Function.Injective code := by
    intro g h eq
    have outer := outer_of_code dp (congrArg Prod.fst eq)
    have H : firstGap g.val=firstGap h.val := by
      unfold firstGap
      rw [congrFun outer 1,congrFun outer 0]
    have r0 := row_eq cap H 0 (congrArg (fun x => x.2.1) eq) outer
    have r1 := row_eq cap H 1 (congrArg (fun x => x.2.2) eq) outer
    apply Subtype.ext
    funext i
    fin_cases i <;> assumption
  calc
    _ ≤ Nat.card (HeightSteps Z T D × Fin M × Fin M) := Nat.card_le_card_of_injective code inj
    _ = _ := by simp [pow_two]

private theorem twice_choose_le (n : ℕ) : 2*n.choose 2 ≤ n^2 := by
  have e : (n*(n-1)/2)*2≤n*(n-1) := Nat.div_mul_le_self _ 2
  calc
    2*n.choose 2 = (n*(n-1)/2)*2 := by rw [Nat.choose_two_right,mul_comm]
    _ ≤ n*(n-1) := e
    _ ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- Polynomial form of the dyadic bound, with no division by the window
height, modulus or divisor cap in the statement. -/
theorem dyadic_power_bound (Z T D M : ℕ) (dp : 0<D)
    (cap : ∀ H ∈ Finset.Icc 1 (T^3), H.divisors.card≤M) :
    2*(D^3*Z^2)^2*Nat.card (RowCusp Z T D) ≤ Z*T^6*M^2 := by
  let A := D^3*Z^2
  let L (h : Fin Z) := limit (Z+h.val) T D
  have b (h : Fin Z) : A*L h≤T^3 := by
    calc
      A*L h ≤ (D^3*(Z+h.val)^2)*L h := by dsimp [A]; gcongr; omega
      _ = L h*(D^3*(Z+h.val)^2) := mul_comm _ _
      _ ≤ T^3-D^3-1 := Nat.div_mul_le_self _ _
      _ ≤ T^3 := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have term (h : Fin Z) : 2*A^2*(L h).choose 2≤T^6 := by
    calc
      2*A^2*(L h).choose 2 = A^2*(2*(L h).choose 2) := by ring
      _ ≤ A^2*(L h)^2 := Nat.mul_le_mul_left _ (twice_choose_le _)
      _ = (A*L h)^2 := by ring
      _ ≤ (T^3)^2 := by gcongr; exact b h
      _ = T^6 := by ring
  have total : (2*A^2)*(∑ h : Fin Z, (L h).choose 2)≤Z*T^6 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _h : Fin Z, T^6 := Finset.sum_le_sum (fun h _ => term h)
      _ = _ := by simp
  have c := Nat.mul_le_mul_left (2*A^2) (count_le Z T D M dp cap)
  change 2*A^2*Nat.card (RowCusp Z T D)≤Z*T^6*M^2
  exact c.trans (by
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right (M^2) total)

def stepProduct (a b : ℤ) := a*b*(a+b)*(a^2+a*b+b^2)

/-- An exact eliminated identity in the ordinary steps and the two cube
gaps. It retains all split, inert and ramified content primes. -/
theorem step_resultant (a b c : ℤ) :
    stepProduct (b-a) (c-b) =
      3*(c-b)*(c-a)*(b^3-a^3)+
      (2*a+2*b-c)*((c-b)*(b^3-a^3)-(b-a)*(c^3-b^3)) := by
  unfold stepProduct
  ring

theorem content_dvd_stepProduct {g : Grid ℤ} (hg : SortedRootGrid g) (C : ℤ)
    (divides : ∀ j, C ∣ g 0 j) :
    C^3 ∣ stepProduct (stepL g) (stepR g) := by
  have h (i j : Fin 3) : C^3 ∣ g 2 j^3-g 2 i^3 := by
    rw [show g 2 j^3-g 2 i^3=g 0 j^3-g 0 i^3 by
      linarith only [rectangle hg 0 2 i j]]
    exact dvd_sub (pow_dvd_pow_of_dvd (divides j) 3) (pow_dvd_pow_of_dvd (divides i) 3)
  unfold stepL stepR
  rw [step_resultant]
  exact dvd_add (dvd_mul_of_dvd_right (h 0 1) _)
    (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right (h 0 1) _)
      (dvd_mul_of_dvd_right (h 1 2) _)) _)

theorem content_span {g : Grid ℤ} (hg : SortedRootGrid g) {C : ℤ} (_Cp : 0<C)
    (divides : ∀ j, C ∣ g 0 j) :
    4*C^3 ≤ (stepL g+stepR g)^5 := by
  let a := stepL g
  let b := stepR g
  let E := a+b
  have ap : 0<a := sub_pos.mpr (hg.2.2.1 2 (by decide))
  have bp : 0<b := sub_pos.mpr (hg.2.2.1 2 (by decide))
  have Ep : 0<E := add_pos ap bp
  have Qp : 0<a^2+a*b+b^2 := by positivity
  have d : C^3 ≤ stepProduct a b := Int.le_of_dvd
    (by dsimp only [stepProduct]; positivity) (content_dvd_stepProduct hg C divides)
  have A : 4*(a*b)≤E^2 := by dsimp [E]; nlinarith only [sq_nonneg (a-b)]
  have B : a^2+a*b+b^2≤E^2 := by dsimp [E]; nlinarith only [mul_pos ap bp]
  calc
    4*C^3 ≤ 4*stepProduct a b := by linarith only [d]
    _ = (4*(a*b))*E*(a^2+a*b+b^2) := by dsimp [stepProduct,E]; ring
    _ ≤ E^2*E*E^2 := mul_le_mul (mul_le_mul_of_nonneg_right A Ep.le) B Qp.le (by positivity)
    _ = E^5 := by ring

theorem six_root_inj {g h : Grid ℤ} (hg : SortedRootGrid g) (hh : SortedRootGrid h)
    (rows : ∀ i j : Fin 3, i<2 → g i j=h i j) (step : stepL g=stepL h) : g=h := by
  refine WholeSquareDeterminantCount.reconstruct hg hh ?_ step ?_
  · funext i j
    unfold WholeSquareDeterminantCount.anchor
    exact rows _ _ (by change i.val<2; exact i.isLt)
  · unfold WholeSquareDeterminantCount.farVertical
    rw [rows 0 2 (by decide),rows 1 2 (by decide)]

theorem cusp_axes_disjoint {g : Grid ℤ} (hg : SortedRootGrid g) {T Z : ℤ}
    (hz : Z≤g 2 2) (small : 2*T^3≤Z^3) (row : g 1 2≤T) (col : g 2 1≤T) :
    False := by
  have r : g 1 2^3≤T^3 := cube_mono.monotone row
  have c : g 2 1^3≤T^3 := cube_mono.monotone col
  have z : Z^3≤g 2 2^3 := cube_mono.monotone hz
  have p := pow_pos (hg.2.1 1 1) 3
  have rect := rectangle hg 1 2 1 2
  omega

#print axioms span_bound
#print axioms exact_minimum_span
#print axioms inert_gaps
#print axioms first_row_modulus
#print axioms exact_steps
#print axioms outer_of_code
#print axioms row_eq
#print axioms heightSteps_card
#print axioms count_le
#print axioms dyadic_power_bound
#print axioms step_resultant
#print axioms content_dvd_stepProduct
#print axioms content_span
#print axioms six_root_inj
#print axioms cusp_axes_disjoint

end OMA.SemiMagicCubes.WholeSquareRarityCuspCount
