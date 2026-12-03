import WholeSquareCofactorCenterCRT

/-! Divisibility masks of the nine ordinary distances to the canonical center. -/
namespace OMA.SemiMagicCubes.WholeSquareCofactorCenterMasks

open ResearchClaims PrimitiveRoots Finset
open WholeSquareCofactorCenterCRT (total)
open scoped BigOperators

abbrev Cell := Fin 3 × Fin 3

def mark (g : Grid ℤ) (r : ℤ) (c : Cell) : ℤ := r-g c.1 c.2

def mask (g : Grid ℤ) (r : ℤ) (q : ℕ) : Finset Cell :=
  univ.filter fun c => (q:ℤ) ∣ mark g r c

theorem mem_mask {g : Grid ℤ} {r : ℤ} {q : ℕ} {c : Cell} :
    c∈mask g r q ↔ (q:ℤ) ∣ mark g r c := by simp [mask]

theorem mem_mask_cast {g : Grid ℤ} {r : ℤ} {q : ℕ} {c : Cell} :
    c∈mask g r q ↔ (g c.1 c.2 : ZMod q)=(r:ZMod q) := by
  rw [mem_mask,mark,ZMod.intCast_eq_intCast_iff_dvd_sub]

theorem sum_marks {g : Grid ℤ} {r : ℤ} (hr : total g=3*r) :
    (∑ c : Cell, mark g r c)=6*r := by
  simp only [mark,Finset.sum_sub_distrib,Fintype.sum_prod_type]
  change (∑ _ : Fin 3, ∑ _ : Fin 3, r)-total g=6*r
  rw [hr]
  simp
  ring

/-- The common content of all nine centers divides six. -/
theorem common_dvd_six {g : Grid ℤ} (prim : Primitive g) {r : ℤ} (hr : total g=3*r)
    {q : ℕ} (every : ∀ c, (q:ℤ) ∣ mark g r c) : (q:ℤ) ∣ 6 := by
  have cp : IsCoprime (q:ℤ) r := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    by_contra hn
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
    have pe : (p:ℤ) ∣ (Int.gcd (q:ℤ) r:ℤ) := by exact_mod_cast pd
    have pq := pe.trans (Int.gcd_dvd_left (q:ℤ) r)
    have pr := pe.trans (Int.gcd_dvd_right (q:ℤ) r)
    apply prim p hp
    intro i j
    simpa [mark] using dvd_sub pr (pq.trans (every (i,j)))
  apply cp.dvd_of_dvd_mul_right
  rw [←sum_marks hr]
  exact Finset.dvd_sum fun c _ => every c

def RowBand (M : Finset Cell) : Prop :=
  ∃ k : Fin 3, ∀ i j : Fin 3, i≠k → (i,j)∈M

def ColumnBand (M : Finset Cell) : Prop :=
  ∃ k : Fin 3, ∀ i j : Fin 3, j≠k → (i,j)∈M

def Joined (M : Finset Cell) : Prop :=
  (∀ j : Fin 3, ∃ i : Fin 3, (i,j)∈M) ∧
  ∃ k : Fin 3, ∀ i : Fin 3, ∃ j : Fin 3, (i,j)∈M ∧ (k,j)∈M

private instance (M : Finset Cell) : Decidable (Joined M) := by
  unfold Joined
  infer_instance

private instance (M : Finset Cell) : Decidable (RowBand M) := by
  unfold RowBand
  infer_instance

private instance (M : Finset Cell) : Decidable (ColumnBand M) := by
  unfold ColumnBand
  infer_instance

set_option maxHeartbeats 4000000 in
/-- The 3-by-3 incidence test uses only the 512 subsets of the nine cells.
The joining condition is a spanning test with one distinguished row. -/
theorem dense_mask_certificate : ∀ M : Finset Cell,
    (7≤M.card → Joined M) ∧ (6≤M.card → Joined M ∨ RowBand M ∨ ColumnBand M) := by
  have cert : ∀ M ∈ (Finset.univ : Finset Cell).powerset,
      (7≤M.card → Joined M) ∧ (6≤M.card → Joined M ∨ RowBand M ∨ ColumnBand M) := by
    decide +kernel
  exact fun M => cert M (mem_powerset.mpr (subset_univ M))

/-- A common label on a joined mask propagates to the entire additive table. -/
theorem propagate {A : Type} [CommRing A] {f : Grid A} {M : Finset Cell} {v : A}
    (add : ∀ i j, f i j+f 0 0=f i 0+f 0 j) (hm : Joined M)
    (value : ∀ c ∈ M, f c.1 c.2=v) : ∀ i j, f i j=v := by
  obtain ⟨columns,k,joins⟩ := hm
  have rows (i j : Fin 3) : f i j=f k j := by
    obtain ⟨t,mt,kt⟩ := joins i
    linear_combination add i j-add k j-add i t+add k t+value (i,t) mt-value (k,t) kt
  intro i j
  obtain ⟨l,ml⟩ := columns j
  exact (rows i j).trans ((rows l j).symm.trans (value (l,j) ml))

theorem joined_cubes {g : Grid ℤ} (hg : SortedRootGrid g) {r : ℤ} {q : ℕ}
    (hm : Joined (mask g r q)) : ∀ i j, (q:ℤ) ∣ g i j^3-r^3 := by
  let f : Grid (ZMod q) := fun i j => (g i j:ZMod q)^3
  have add (i j : Fin 3) : f i j+f 0 0=f i 0+f 0 j := by
    simpa only [f,Int.cast_add,Int.cast_pow] using
      congrArg (Int.cast : ℤ → ZMod q) (hg.2.2.2.2 i j)
  have value (c : Cell) (hc : c∈mask g r q) : f c.1 c.2=(r:ZMod q)^3 := by
    dsimp [f]
    rw [mem_mask_cast.mp hc]
  intro i j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  simpa only [Int.cast_sub,Int.cast_pow,sub_eq_zero] using propagate add hm value i j

private theorem unit_center_of_cubes {g : Grid ℤ} (prim : Primitive g)
    {p s : ℕ} (hp : p.Prime) (sp : 0<s) {r : ℤ}
    (cubes : ∀ i j, (p:ℤ)^s ∣ g i j^3-r^3) : ¬ (p:ℤ) ∣ r := by
  intro dr
  apply prim p hp
  intro i j
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
  have h := (dvd_pow_self (p:ℤ) sp.ne').trans (cubes i j)
  simpa using dvd_add h (dvd_pow dr (by decide : (3:ℕ)≠0))

private theorem third_unit {p : ℕ} [Fact p.Prime] (p3 : p≠3) : (3:ZMod p)≠0 := by
  intro h
  have d := (ZMod.natCast_eq_zero_iff 3 p).mp h
  exact p3 ((Nat.dvd_prime Nat.prime_three).mp d |>.resolve_left (Fact.out : p.Prime).ne_one)

/-- Under a joined mask, at unramified primes no center can disappear when
going from level one to the prescribed power. -/
theorem stable_mask {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {p s : ℕ} [Fact p.Prime] (p3 : p≠3) (sp : 0<s) {r : ℤ}
    (hm : Joined (mask g r (p^s))) : mask g r (p^s)=mask g r p := by
  have hc (i j : Fin 3) : (p:ℤ)^s ∣ g i j^3-r^3 := by
    simpa only [Nat.cast_pow] using joined_cubes hg hm i j
  have hp : p.Prime := Fact.out
  have rn := unit_center_of_cubes prim hp sp hc
  have ru : (r:ZMod p)≠0 := fun h =>
    rn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  ext c
  constructor
  · intro h
    exact mem_mask.mpr ((dvd_pow_self (p:ℤ) sp.ne').trans
      (by simpa only [Nat.cast_pow] using mem_mask.mp h))
  · intro h
    have eq := mem_mask_cast.mp h
    let a := g c.1 c.2
    let A := a^2+a*r+r^2
    have un : ¬ (p:ℤ) ∣ A := by
      intro div
      have z := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr div
      dsimp [A,a] at z
      push_cast at z
      rw [eq,show (r:ZMod p)^2+(r:ZMod p)*r+(r:ZMod p)^2=3*(r:ZMod p)^2 by ring] at z
      exact mul_ne_zero (third_unit p3) (pow_ne_zero _ ru) z
    have ep : (p:ℤ)^s∣(r-a)*A := by
      have e : (r-a)*A=-(a^3-r^3) := by dsimp [A]; ring
      rw [e,dvd_neg]
      exact hc c.1 c.2
    apply mem_mask.mpr
    simpa only [Nat.cast_pow,mark] using
      (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr un).pow_left (m:=s)).dvd_of_dvd_mul_right ep

private def phaseNorm (a b c : ℕ) : ℤ :=
  ((a:ℤ)-3-c)^2-((a:ℤ)-3-c)*((b:ℤ)-c)+((b:ℤ)-c)^2

/-- Exhaustive arithmetic of the phase multiplicities in a dense mask. -/
theorem dense_phase_norm (a b c : ℕ) (sum : a+b+c=9) (dense : 6≤a) :
    (a=8 → phaseNorm a b c=21) ∧ (a≠8 → phaseNorm a b c∣36) := by
  have ha : a≤9 := by omega
  have hb : b≤3 := by omega
  have hc : c≤3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num at sum <;> norm_num [phaseNorm]

private theorem norm_zero {p : ℕ} [Fact p.Prime] {w : ZMod p}
    (hw : w^2+w+1=0) {a b c : ℕ} (h : (a:ZMod p)+b*w+c*w^2=3) :
    (p:ℤ) ∣ phaseNorm a b c := by
  let U : ZMod p := (a:ZMod p)-3-c
  let V : ZMod p := (b:ZMod p)-c
  have e : U+V*w=0 := by
    dsimp [U,V]
    linear_combination h-(c:ZMod p)*hw
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  change (phaseNorm a b c : ZMod p)=0
  unfold phaseNorm
  push_cast
  change U^2-U*V+V^2=0
  linear_combination (U-V-V*w)*e+V^2*hw

private theorem phase_counts {p : ℕ} [Fact p.Prime] (p5 : 5≤p)
    (f : Cell → ZMod p) (cube : ∀ c, f c^3=1)
    (sum : (∑ c : Cell, f c)=3) :
    ∃ b c : ℕ, let a := (univ.filter fun t => f t=1).card
      a+b+c=9 ∧ (p:ℤ)∣phaseNorm a b c := by
  classical
  have nw : ∃ t, f t≠1 := by
    by_contra! h
    have z : (9:ZMod p)=3 := by simpa [h,Fintype.card_prod] using sum
    have w : (6:ZMod p)=0 := by linear_combination z
    have d := (ZMod.natCast_eq_zero_iff 6 p).mp w
    have pr : p.Prime := Fact.out
    have bad : p∣2 ∨ p∣3 := pr.dvd_mul.mp (show p∣2*3 from d)
    rcases bad with bad|bad
    · exact (not_le_of_gt (show 2<p by omega)) (Nat.le_of_dvd (by decide) bad)
    · exact (not_le_of_gt (show 3<p by omega)) (Nat.le_of_dvd (by decide) bad)
  obtain ⟨t,ht⟩ := nw
  let w := f t
  have wn : w≠1 := ht
  have w3 : w^3=1 := cube t
  have hw : w^2+w+1=0 := by
    have e : (w-1)*(w^2+w+1)=0 := by linear_combination w3
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ht)
  let χ (u : Cell) : Fin 3 := if f u=1 then 0 else if f u=w then 1 else 2
  have phase (u : Cell) : f u=w^(χ u).val := by
    have p : (f u-1)*(f u-w)*(f u-w^2)=0 := by
      linear_combination cube u-((f u)^2-f u)*hw+(f u-1)*w3
    rcases mul_eq_zero.mp p with h|h
    · rcases mul_eq_zero.mp h with e|e
      · simp [χ,sub_eq_zero.mp e]
      · have fe := sub_eq_zero.mp e
        simp [χ,fe,wn]
    · have h2 := sub_eq_zero.mp h
      by_cases h0 : f u=1
      · simp [χ,h0]
      · by_cases h1 : f u=w
        · simp [χ,h1,wn]
        · simpa [χ,h0,h1] using h2
  let n (j : Fin 3) := (univ.filter fun u : Cell => χ u=j).card
  have fibers : (univ.filter fun u : Cell => χ u=0)=(univ.filter fun u : Cell => f u=1) := by
    ext u
    by_cases h0 : f u=1 <;> by_cases h1 : f u=w <;> simp [χ,h0,h1]
  have n0 : n 0=(univ.filter fun u : Cell => f u=1).card := congrArg Finset.card fibers
  have count : n 0+n 1+n 2=9 := by
    have H := Finset.sum_fiberwise (Finset.univ : Finset Cell) χ (fun _ => (1:ℕ))
    simpa [n,Fin.sum_univ_three,Fintype.card_prod] using H
  have eq : (n 0 : ZMod p)+(n 1 : ZMod p)*w+(n 2 : ZMod p)*w^2=3 := by
    have H := (Finset.sum_fiberwise' (Finset.univ : Finset Cell) χ
      (fun j => w^j.val)).trans (by simpa only [←phase] using sum)
    simpa [n,Fin.sum_univ_three,nsmul_eq_mul] using H
  refine ⟨n 1,n 2,?_⟩
  rw [←n0]
  exact ⟨count,norm_zero hw eq⟩

private theorem big_field_classification {p : ℕ} [Fact p.Prime] (p5 : 5≤p)
    (f : Cell → ZMod p) (cube : ∀ c, f c^3=1) (sum : (∑ c : Cell, f c)=3)
    (dense : 6 ≤ (univ.filter fun c => f c=1).card) :
    p=7 ∧ (univ.filter fun c => f c=1).card=8 := by
  let a := (univ.filter fun c => f c=1).card
  obtain ⟨b,c,count,dvd⟩ := phase_counts p5 f cube sum
  change a+b+c=9 at count
  change (p:ℤ)∣phaseNorm a b c at dvd
  have hp : p.Prime := Fact.out
  have not_small {n : ℕ} (lo : 0<n) (hi : n<p) : ¬ p∣n :=
    fun d => (not_le_of_gt hi) (Nat.le_of_dvd lo d)
  by_cases a8 : a=8
  · have eq := (dense_phase_norm a b c count dense).1 a8
    rw [eq] at dvd
    have e : p∣3*7 := by exact_mod_cast dvd
    rcases hp.dvd_mul.mp e with d|d
    · exact (not_small (by decide : 0<3) (by omega) d).elim
    · exact ⟨(Nat.dvd_prime (by decide : Nat.Prime 7)).mp d |>.resolve_left hp.ne_one,a8⟩
  · have e := dvd.trans ((dense_phase_norm a b c count dense).2 a8)
    have n : p∣(2*3)^2 := by exact_mod_cast e
    rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow n) with d|d
    · exact (not_small (by decide : 0<2) (by omega) d).elim
    · exact (not_small (by decide : 0<3) (by omega) d).elim

private theorem sum_cast {g : Grid ℤ} {r : ℤ} (hr : total g=3*r) (q : ℕ) :
    (∑ c : Cell, (g c.1 c.2 : ZMod q))=3*(r:ZMod q) := by
  rw [←Int.cast_sum,Fintype.sum_prod_type]
  change (total g:ZMod q)=_
  rw [hr,Int.cast_mul,Int.cast_ofNat]

private theorem cubes_mod_prime {g : Grid ℤ} (hg : SortedRootGrid g)
    {p s : ℕ} (sp : 0<s) {r : ℤ} (hm : Joined (mask g r (p^s))) :
    ∀ i j, (g i j:ZMod p)^3=(r:ZMod p)^3 := by
  intro i j
  have e : (p:ℤ)^s ∣ g i j^3-r^3 := by
    simpa only [Nat.cast_pow] using joined_cubes hg hm i j
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
    ((dvd_pow_self (p:ℤ) sp.ne').trans e)
  simpa only [Int.cast_sub,Int.cast_pow,sub_eq_zero] using z

private theorem joined_big_count {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {r : ℤ} (hr : total g=3*r) {p s : ℕ} [Fact p.Prime] (p5 : 5≤p) (sp : 0<s)
    (hm : Joined (mask g r (p^s))) (dense : 6≤(mask g r (p^s)).card) :
    p=7 ∧ (mask g r (p^s)).card=8 := by
  have hc (i j : Fin 3) : (p:ℤ)^s ∣ g i j^3-r^3 := by
    simpa only [Nat.cast_pow] using joined_cubes hg hm i j
  have rn := unit_center_of_cubes prim (Fact.out : p.Prime) sp hc
  have ru : (r:ZMod p)≠0 := fun h =>
    rn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  let f (c : Cell) : ZMod p := (g c.1 c.2:ZMod p)/r
  have cube (c : Cell) : f c^3=1 := by
    change ((g c.1 c.2:ZMod p)/(r:ZMod p))^3=1
    rw [div_pow,cubes_mod_prime hg sp hm c.1 c.2,div_self (pow_ne_zero _ ru)]
  have sum : (∑ c : Cell, f c)=3 := by
    simp only [f,←Finset.sum_div,sum_cast hr p,mul_div_cancel_right₀ _ ru]
  have equal : (univ.filter fun c : Cell => f c=1)=mask g r (p^s) := by
    rw [stable_mask hg prim (by omega : p≠3) sp hm]
    ext c
    simp only [mem_filter,mem_univ,true_and,mem_mask_cast,f]
    rw [div_eq_iff ru,one_mul]
  have h := big_field_classification p5 f cube sum (by rwa [equal])
  rwa [equal] at h

private theorem eight_depth {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {r : ℤ} (hr : total g=3*r) {s : ℕ} (sp : 0<s)
    (hm : Joined (mask g r (7^s))) (card : (mask g r (7^s)).card=8) : s=1 := by
  let M := mask g r (7^s)
  have short : (Mᶜ).card=1 := by
    rw [Finset.card_compl,card]
    decide
  obtain ⟨c,one⟩ := Finset.card_eq_one.mp short
  have e : univ.erase c=M := by
    ext d
    have H : d∉M ↔ d=c := by simpa using Finset.ext_iff.mp one d
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    exact (not_congr H).symm.trans not_not
  have ed : (7:ℤ)^s ∣ ∑ t ∈ univ.erase c, mark g r t := by
    rw [e]
    exact Finset.dvd_sum fun t ht => by simpa only [Nat.cast_pow,Nat.cast_ofNat] using mem_mask.mp ht
  have sum := (Finset.sum_erase_add univ (mark g r) (Finset.mem_univ c)).trans (sum_marks hr)
  have eq : (∑ t ∈ univ.erase c, mark g r t)=g c.1 c.2+5*r := by
    change (∑ t ∈ univ.erase c, mark g r t)+(r-g c.1 c.2)=6*r at sum
    linarith only [sum]
  rw [eq] at ed
  have hc (i j : Fin 3) : (7:ℤ)^s ∣ g i j^3-r^3 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using joined_cubes hg hm i j
  have rn := unit_center_of_cubes prim (by decide : Nat.Prime 7) sp hc
  have rr : (7:ℤ)^s ∣ 126*r^3 := by
    have f := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (7^s)).mpr
      (show ((7^s:ℕ):ℤ)∣g c.1 c.2+5*r by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ed)
    have g' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (7^s)).mpr (joined_cubes hg hm c.1 c.2)
    have fc : (g c.1 c.2:ZMod (7^s))= -5*(r:ZMod (7^s)) := by
      push_cast at f
      linear_combination f
    push_cast at g'
    rw [fc] at g'
    have h : (126:ZMod (7^s))*(r:ZMod (7^s))^3=0 := by linear_combination -g'
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (126*r^3) (7^s)).mp (by push_cast; exact h)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using d
  have dp : (7:ℤ)^s ∣ 126 :=
    (((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)).coprime_iff_not_dvd.mpr
      (by simpa using rn)).pow_left.pow_right (n:=3)).dvd_of_dvd_mul_right rr
  by_contra hn
  exact (by decide : ¬ (7:ℤ)^2 ∣126) ((pow_dvd_pow _ (by omega : 2 ≤ s)).trans dp)

/-- A split-prime mask with at least six entries is a parallel band,
apart from the depth-one eight-mark exception at seven. -/
theorem dense_large_prime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {r : ℤ} (hr : total g=3*r) {p s : ℕ} [Fact p.Prime] (p5 : 5≤p) (sp : 0<s)
    (dense : 6≤(mask g r (p^s)).card) :
    (p=7 ∧ s=1 ∧ (mask g r (p^s)).card=8) ∨
      ((mask g r (p^s)).card=6 ∧ (RowBand (mask g r (p^s)) ∨ ColumnBand (mask g r (p^s)))) := by
  by_cases hm : Joined (mask g r (p^s))
  · obtain ⟨rfl,card⟩ := joined_big_count hg prim hr p5 sp hm dense
    exact Or.inl ⟨rfl,eight_depth hg prim hr sp hm card,card⟩
  · have card : (mask g r (p^s)).card=6 := by
      by_contra h
      exact hm ((dense_mask_certificate _).1 (by omega))
    exact Or.inr ⟨card,((dense_mask_certificate _).2 dense).resolve_left hm⟩

private theorem joined_small_prime_level_one {g : Grid ℤ} (hg : SortedRootGrid g)
    {r : ℤ} {p s : ℕ} (sp : 0<s) (hm : Joined (mask g r (p^s)))
    (cube : ∀ x : ZMod p, x^3=x) : ∀ c : Cell, c∈mask g r p := by
  intro c
  apply mem_mask_cast.mpr
  simpa only [cube] using cubes_mod_prime hg sp hm c.1 c.2

theorem joined_two {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {r : ℤ} (hr : total g=3*r) {s : ℕ} (sp : 0<s) (hm : Joined (mask g r (2^s))) :
    s=1 ∧ mask g r (2^s)=univ := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have stable := stable_mask hg prim (by decide : (2:ℕ)≠3) sp hm
  have all := joined_small_prime_level_one hg sp hm (by decide +kernel)
  have eq : mask g r (2^s)=univ := by
    rw [stable]
    exact Finset.eq_univ_of_forall all
  have every (c : Cell) : ((2^s:ℕ):ℤ) ∣ mark g r c :=
    mem_mask.mp (eq ▸ Finset.mem_univ c)
  have d : (2:ℤ)^s ∣ 6 := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using common_dvd_six prim hr every
  refine ⟨?_,eq⟩
  by_contra hn
  exact (by decide : ¬ (2:ℤ)^2 ∣6) ((pow_dvd_pow _ (by omega : 2 ≤ s)).trans d)

theorem joined_three {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {r : ℤ} (hr : total g=3*r) {s : ℕ} (sp : 0<s) (hm : Joined (mask g r (3^s))) :
    s=1 ∧ mask g r (3^s)=univ := by
  have all := joined_small_prime_level_one hg sp hm (by decide +kernel)
  have pn : ¬ (3:ℤ) ∣ r := by
    apply unit_center_of_cubes prim (by decide : Nat.Prime 3) sp
    intro i j
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using joined_cubes hg hm i j
  have rn : (r:ZMod 3)≠0 := fun h => pn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h)
  have s1 : s=1 := by
    by_contra sn
    have repr (i j : Fin 3) : ∃ t : ℤ, r-g i j=3*t := by
      change (3:ℤ) ∣ r-g i j
      simpa only [Nat.cast_ofNat,mark] using mem_mask.mp (all (i,j))
    choose t ht using repr
    have exp (i j : Fin 3) : g i j^3=r^3-9*r^2*t i j+27*(r*(t i j)^2-(t i j)^3) := by
      have e : g i j=r-3*t i j := by linarith only [ht i j]
      rw [e]
      ring
    let f : Grid (ZMod 3) := fun i j => t i j
    have add (i j : Fin 3) : f i j+f 0 0=f i 0+f 0 j := by
      let F (i j : Fin 3) := r*(t i j)^2-(t i j)^3
      have e : 9*(r^2*(t i j+t 0 0-t i 0-t 0 j)-3*(F i j+F 0 0-F i 0-F 0 j))=0 := by
        dsimp [F]
        linear_combination -hg.2.2.2.2 i j + exp i j + exp 0 0 - exp i 0 - exp 0 j
      have z := (mul_eq_zero.mp e).resolve_left (by decide : (9:ℤ)≠0)
      have hc3 := congrArg (Int.cast : ℤ → ZMod 3) z
      push_cast at hc3
      rw [show (3:ZMod 3)=0 by decide,zero_mul,sub_zero] at hc3
      have e := (mul_eq_zero.mp hc3).resolve_left (pow_ne_zero _ rn)
      change f i j+f 0 0-f i 0-f 0 j=0 at e
      linear_combination e
    have value (c : Cell) (hc : c∈mask g r (3^s)) : f c.1 c.2=0 := by
      have d : (3:ℤ)^s ∣ mark g r c := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using mem_mask.mp hc
      have e := (pow_dvd_pow (3:ℤ) (by omega : 2 ≤ s)).trans d
      change (9:ℤ)∣r-g c.1 c.2 at e
      obtain ⟨u,hu⟩ := e
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr
      exact ⟨u,by change t c.1 c.2=3*u; linarith only [ht c.1 c.2,hu]⟩
    have complete := propagate add hm value
    have d : (9:ℤ)∣6 := by
      apply common_dvd_six prim hr (q:=9)
      intro c
      obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (complete c.1 c.2)
      change t c.1 c.2=3*u at hu
      exact ⟨u,by change r-g c.1 c.2=9*u; linarith only [ht c.1 c.2,hu]⟩
    exact (by decide : ¬ (9:ℤ)∣6) d
  refine ⟨s1,?_⟩
  rw [s1,pow_one]
  exact Finset.eq_univ_of_forall all

/-- All exceptional joined dense masks have depth one. At seven the mask
has eight marks. At two and three it has all nine. -/
theorem dense_mask_classification {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {r : ℤ} (hr : total g=3*r) {p s : ℕ} [Fact p.Prime] (sp : 0<s)
    (dense : 6≤(mask g r (p^s)).card) :
    ((mask g r (p^s)).card=6 ∧ (RowBand (mask g r (p^s)) ∨ ColumnBand (mask g r (p^s)))) ∨
      (s=1 ∧ ((p=2 ∨ p=3) ∧ mask g r (p^s)=univ ∨ p=7 ∧ (mask g r (p^s)).card=8)) := by
  by_cases big : 5≤p
  · rcases dense_large_prime hg prim hr big sp dense with ⟨p7,s1,card⟩|band
    · exact Or.inr ⟨s1,Or.inr ⟨p7,card⟩⟩
    · exact Or.inl band
  · have pr : p.Prime := Fact.out
    have p4 : p≤4 := by omega
    have pt : p=2 ∨ p=3 := by
      interval_cases p <;> first | decide | contradiction
    by_cases hm : Joined (mask g r (p^s))
    · rcases pt with rfl|rfl
      · obtain ⟨s1,all⟩ := joined_two hg prim hr sp hm
        exact Or.inr ⟨s1,Or.inl ⟨Or.inl rfl,all⟩⟩
      · obtain ⟨s1,all⟩ := joined_three hg prim hr sp hm
        exact Or.inr ⟨s1,Or.inl ⟨Or.inr rfl,all⟩⟩
    · have h6 : (mask g r (p^s)).card=6 := by
        by_contra h
        exact hm ((dense_mask_certificate _).1 (by omega))
      exact Or.inl ⟨h6,((dense_mask_certificate _).2 dense).resolve_left hm⟩

#print axioms common_dvd_six
#print axioms dense_mask_certificate
#print axioms propagate
#print axioms joined_cubes
#print axioms stable_mask
#print axioms dense_phase_norm
#print axioms dense_large_prime
#print axioms joined_two
#print axioms joined_three
#print axioms dense_mask_classification

end OMA.SemiMagicCubes.WholeSquareCofactorCenterMasks
