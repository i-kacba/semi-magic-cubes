import WholeSquareRootPairSieveProduct

/-! Pair counts in simultaneous partial cube-agreement layers. -/
namespace OMA.SemiMagicCubes.WholeSquareOmissionSieveLayers

open WholeSquareRootPairSieve (pairs separation count vandermonde
  count_product_dvd vandermonde_pos vandermonde_bound pairs_card_nine)
open scoped BigOperators

def population {κ : Type*} [DecidableEq κ] (code : Fin 9 → κ) (a : κ) : ℕ :=
  (Finset.univ.filter fun i => code i=a).card

theorem pair_count {κ : Type*} [Fintype κ] [DecidableEq κ] (code : Fin 9 → κ) :
    (∑ e ∈ pairs 9, if code e.1=code e.2 then (1:ℕ) else 0) =
      ∑ a, (population code a).choose 2 := by
  let P := (pairs 9).filter (fun e => code e.1=code e.2)
  rw [← Finset.sum_filter]
  change ∑ _e ∈ P, 1 = _
  rw [← Finset.sum_fiberwise P (fun e => code e.1) (fun _ => (1:ℕ))]
  apply Finset.sum_congr rfl
  intro a _
  let M := Finset.univ.filter (fun i : Fin 9 => code i=a)
  have e : P.filter (fun e => code e.1=a) =
      (M ×ˢ M).filter (fun e => e.1<e.2) := by
    ext z
    simp only [P,pairs,M,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨lt,eq⟩,at_a⟩
      exact ⟨⟨at_a,eq.symm.trans at_a⟩,lt⟩
    · rintro ⟨⟨h₁,h₂⟩,lt⟩
      exact ⟨⟨lt,h₁.trans h₂.symm⟩,h₁⟩
  rw [e,show population code a=M.card from rfl]
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using (Finset.card_product_filter_lt (s:=M))

/-- Minimum unordered collision count for a fiber with at most three phases. -/
def minimumPairs (n : ℕ) : ℕ := 3*(n/3).choose 2+(n%3)*(n/3)

private theorem choose_credit : ∀ a b c : Fin 10,
    minimumPairs (a.val+b.val+c.val) ≤ a.val.choose 2+b.val.choose 2+c.val.choose 2 := by
  decide +kernel

/-- Push the sizes of individual cube fibers through the three-class
collision floor. Singleton labels may be used for cells whose roots are nonunits. -/
theorem fibre_floor {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Fin 9 → κ)
    (phase : Fin 9 → Fin 3) :
    (∑ a, minimumPairs (population c a)) ≤
      ∑ e ∈ pairs 9, if (c e.1,phase e.1)=(c e.2,phase e.2) then (1:ℕ) else 0 := by
  let f (i : Fin 9) := (c i, phase i)
  change _ ≤ ∑ e ∈ pairs 9, if f e.1=f e.2 then (1:ℕ) else 0
  rw [pair_count,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro a _
  let P (r : Fin 3) := population f (a,r)
  let N := Finset.univ.filter (fun i : Fin 9 => c i=a)
  have sub (r : Fin 3) : P r ≤ 9 := by
    have := Finset.card_le_card (Finset.filter_subset (fun i => f i=(a,r)) Finset.univ)
    simpa [P,population] using this
  have partition : P 0+P 1+P 2=population c a := by
    rw [← Fin.sum_univ_three]
    have h := Finset.sum_fiberwise N phase (fun _ => (1:ℕ))
    have same (r : Fin 3) : N.filter (fun i => phase i=r) =
        Finset.univ.filter (fun i => f i=(a,r)) := by ext i; simp [N,f]
    simpa only [same,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,population,N,P] using h
  have b (r : Fin 3) : P r<10 := Nat.lt_succ_of_le (sub r)
  have bound := choose_credit ⟨P 0,b 0⟩ ⟨P 1,b 1⟩ ⟨P 2,b 2⟩
  change minimumPairs (P 0+P 1+P 2) ≤ (P 0).choose 2+(P 1).choose 2+(P 2).choose 2 at bound
  rw [partition] at bound
  rw [Fin.sum_univ_three]
  exact bound

theorem unit_collision_lift {p d : ℕ} (hp : p.Prime) (p3 : p≠3) {x y : ℤ}
    (unit : ¬ (p:ℤ)∣x) (md : (p:ℤ)∣x-y) (cube : (p:ℤ)^d∣x^3-y^3) :
    (p:ℤ)^d∣x-y := by
  let : Fact p.Prime := ⟨hp⟩
  have same : (x:ZMod p)=(y:ZMod p) := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr md
    push_cast at e
    exact sub_eq_zero.mp e
  have ux : (x:ZMod p)≠0 := fun h =>
    unit ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h)
  have un : ¬ (p:ℤ)∣x^2+x*y+y^2 := by
    intro h
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    push_cast at e
    rw [←same,show (x:ZMod p)^2+(x:ZMod p)*x+(x:ZMod p)^2=3*(x:ZMod p)^2 by ring] at e
    have three : (3:ZMod p)≠0 := by
      intro z
      have q : p∣3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast z)
      exact p3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp q)
    exact (mul_ne_zero three (pow_ne_zero _ ux)) e
  have cop := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr un).pow_left (m:=d)
  apply cop.dvd_of_dvd_mul_right
  simpa only [show (x-y)*(x^2+x*y+y^2)=x^3-y^3 by ring] using cube

/-- One Vandermonde pays for all credited fibers at all selected depths and primes. -/
theorem simultaneous {κ : Type*} [Fintype κ] [DecidableEq κ] {x : Fin 9 → ℤ}
    (hx : Function.Injective x) {B : ℤ} (hb : ∀ i j, |x i-x j|≤B)
    (S : Finset ℕ) (hp : ∀ p∈S, p.Prime) (p3 : ∀ p∈S, p≠3)
    (m : ℕ → ℕ) (c : ℕ → ℕ → Fin 9 → κ) (phase : ℕ → ℕ → Fin 9 → Fin 3)
    (compatible : ∀ p∈S, ∀ d ∈ Finset.range (m p), ∀ i j : Fin 9,
      i≠j → c p d i=c p d j → phase p d i=phase p d j →
        ¬ (p:ℤ)∣x i ∧ (p:ℤ)∣x i-x j ∧ (p:ℤ)^(d+1)∣x i^3-x j^3) :
    (∏ p ∈ S, (p:ℤ)^(∑ d ∈ Finset.range (m p), ∑ a, minimumPairs (population (c p d) a))) ≤
      vandermonde x ∧ vandermonde x ≤ B^36 := by
  refine ⟨?_,by simpa only [pairs_card_nine] using vandermonde_bound hb⟩
  apply le_trans _ (Int.le_of_dvd (vandermonde_pos hx) (count_product_dvd hx S hp m))
  apply Finset.prod_le_prod
  · intro p h
    exact pow_nonneg (by exact_mod_cast (hp p h).pos.le) _
  · intro p h
    have z : (1:ℤ)≤p := by exact_mod_cast (hp p h).one_le
    apply pow_le_pow_right₀ z
    apply Finset.sum_le_sum
    intro d dh
    apply (fibre_floor (c p d) (phase p d)).trans
    unfold count
    apply Finset.sum_le_sum
    intro a ah
    by_cases same : (c p d a.1,phase p d a.1)=(c p d a.2,phase p d a.2)
    · obtain ⟨u,md,cd⟩ := compatible p h d dh a.1 a.2 (Finset.mem_filter.mp ah).2.ne
        (congrArg Prod.fst same) (congrArg Prod.snd same)
      have dd := unit_collision_lift (hp p h) (p3 p h) u md cd
      have t : (p:ℤ)^(d+1) ∣ separation x a := by
        simpa only [separation,dvd_abs] using dd
      simp only [same,t,if_true,le_refl]
    · simp [same]

private theorem residue_codes {p : ℕ} [Fact p.Prime] (x : Fin 9 → ℤ) :
    ∃ f : Fin 9 → Fin 3, ∀ i j : Fin 9,
      (x i : ZMod p)^3=(x j : ZMod p)^3 → f i=f j → (x i : ZMod p)=(x j : ZMod p) := by
  classical
  let R (a : ZMod p) := (Polynomial.nthRoots 3 a).toFinset
  have cap (a : ZMod p) : (R a).card≤3 :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 a)
  have hit {a z : ZMod p} (h : z^3=a) : z∈R a := by
    change z∈(Polynomial.nthRoots 3 a).toFinset
    rw [Multiset.mem_toFinset,Polynomial.mem_nthRoots (by decide : 0<3)]
    exact h
  let encode (a : ZMod p) (z : ZMod p) (h : z^3=a) : Fin 3 :=
    Fin.castLE (cap a) ((R a).equivFin ⟨z,hit h⟩)
  let f (i : Fin 9) := encode ((x i:ZMod p)^3) (x i) rfl
  refine ⟨f,?_⟩
  intro i j eq same
  have update : ∀ (a : ZMod p) (h : (x i:ZMod p)^3=a), f i=encode a (x i) h := by
    rintro a rfl
    rfl
  rw [update _ eq] at same
  have e := (Fin.castLE_injective (cap ((x j:ZMod p)^3))) same
  exact congrArg Subtype.val ((R ((x j:ZMod p)^3)).equivFin.injective e)

/-- Phase labels need no additional hypothesis. The cube fibers can be
specified by any labels that encode the given prime-power agreements.
Give nonunits private singleton labels if they are to be excluded. -/
theorem simultaneous_cube_fibres {κ : Type*} [Fintype κ] [DecidableEq κ] {x : Fin 9 → ℤ}
    (hx : Function.Injective x) {B : ℤ} (hb : ∀ i j, |x i-x j|≤B)
    (S : Finset ℕ) (hp : ∀ p∈S, p.Prime) (p3 : ∀ p∈S, p≠3)
    (m : ℕ → ℕ) (c : ℕ → ℕ → Fin 9 → κ)
    (compatible : ∀ p∈S, ∀ d ∈ Finset.range (m p), ∀ i j : Fin 9,
      i≠j → c p d i=c p d j → ¬ (p:ℤ)∣x i ∧ (p:ℤ)^(d+1)∣x i^3-x j^3) :
    (∏ p ∈ S, (p:ℤ)^(∑ d ∈ Finset.range (m p), ∑ a, minimumPairs (population (c p d) a))) ≤
      vandermonde x ∧ vandermonde x ≤ B^36 := by
  have codes (p : ℕ) (pr : p.Prime) : ∃ f : Fin 9 → Fin 3, ∀ i j : Fin 9,
      (x i : ZMod p)^3=(x j : ZMod p)^3 → f i=f j → (x i : ZMod p)=(x j : ZMod p) := by
    let : Fact p.Prime := ⟨pr⟩
    exact residue_codes (p:=p) x
  choose f hf using codes
  let phase (p _d : ℕ) : Fin 9 → Fin 3 := if pr : p.Prime then f p pr else fun _ => 0
  apply simultaneous hx hb S hp p3 m c phase
  intro p h d hd i j ne eq ph
  obtain ⟨u,cd⟩ := compatible p h d hd i j ne eq
  have small := (dvd_pow_self (p:ℤ) (by omega : d+1≠0)).trans cd
  have v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr small
  push_cast at v
  have q : f p (hp p h) i=f p (hp p h) j := by simpa only [phase,dif_pos (hp p h)] using ph
  have e := hf p (hp p h) i j (sub_eq_zero.mp v) q
  refine ⟨u,?_,cd⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  simpa only [Int.cast_sub,sub_eq_zero] using e

/-- The full common part spends nine powers per level in the same product. -/
theorem full_depth_vandermonde {x : Fin 9 → ℤ}
    (hx : Function.Injective x) {B : ℤ} (hb : ∀ i j, |x i-x j|≤B)
    (S : Finset ℕ) (hp : ∀ p∈S, p.Prime) (p3 : ∀ p∈S, p≠3)
    (m : ℕ → ℕ) (unit : ∀ p∈S, ∀ i, ¬ (p:ℤ)∣x i)
    (cube : ∀ p∈S, ∀ i j, (p:ℤ)^(m p)∣x i^3-x j^3) :
    (∏ p ∈ S, (p:ℤ)^(m p))^9 ≤ vandermonde x ∧ vandermonde x ≤ B^36 := by
  have compatible (p : ℕ) (h : p∈S) (d : ℕ) (dh : d ∈ Finset.range (m p))
      (i j : Fin 9) :
      ¬ (p:ℤ)∣x i ∧ (p:ℤ)^(d+1)∣x i^3-x j^3 :=
    ⟨unit p h i, (pow_dvd_pow _ (Nat.succ_le_of_lt (Finset.mem_range.mp dh))).trans (cube p h i j)⟩
  have h := simultaneous_cube_fibres hx hb S hp p3 m (κ:=Unit)
    (fun _ _ _ => ()) (fun p h d hd i j _ _ => compatible p h d hd i j)
  have full (p : ℕ) :
      (∑ _d ∈ Finset.range (m p), ∑ a : Unit, minimumPairs (population (fun _ => ()) a)) =
        m p*9 := by
    have nine : minimumPairs 9=9 := by decide
    simp [population,nine,smul_eq_mul]
  rw [←Finset.prod_pow]
  simpa only [full,pow_mul] using h

#print axioms pair_count
#print axioms fibre_floor
#print axioms unit_collision_lift
#print axioms simultaneous
#print axioms simultaneous_cube_fibres
#print axioms full_depth_vandermonde

end OMA.SemiMagicCubes.WholeSquareOmissionSieveLayers
