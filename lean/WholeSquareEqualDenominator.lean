import SixGapSharpness
import RationalGapDenominator
import WholeSquareCenterSlopeFilter
import Mathlib.NumberTheory.Padics.Hensel

/-! Common denominators of the four side roots in a primitive corner chart.
The local control uses one table of integer values at all primes, with an
exact integral center and exact integral corner roots. -/
namespace OMA.SemiMagicCubes.WholeSquareEqualDenominator

open ResearchClaims RationalGapDenominator
open SixGapSharpness (cube_of_mod_p cube_of_mod_27 padicValInt_eq)

abbrev I := Fin 3

private def small : Finset ℕ := {2,3,7,13}

private theorem small_prime {p : ℕ} (h : p∈small) : p.Prime := by
  simp only [small,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide

private theorem modular_gate {p : ℕ} (h : p∈small) (away : p≠3) :
    ∀ x y z : ZMod p, x≠0 → y≠0 → z^3=x^3+y^3 → z=0 := by
  simp only [small,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> first | exact (away rfl).elim | decide +kernel

/-- At these primes two nonzero side cubes can sum to a cube only when
the center's scaled root vanishes modulo the prime. -/
theorem exceptional_center {p : ℕ} (hp : p∈({2,3,7,13} : Finset ℕ))
    {L A B D Z : ℤ} (pL : (p:ℤ)∣L) (bu : ¬(p:ℤ)∣B) (du : ¬(p:ℤ)∣D)
    (center : Z^3=B^3+D^3-(L*A)^3) : (p:ℤ)∣Z := by
  by_cases h : p=3
  · subst p
    have tri : Prime (3:ℤ) := Int.prime_three
    have h9 {w : ℤ} (un : ¬(3:ℤ)∣w) : (w:ZMod 9)^3≠0 := by
      intro t
      have w3 : (9:ℤ)∣w^3 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by simpa only [Int.cast_pow] using t)
      exact un (tri.dvd_of_dvd_pow ((by decide : (3:ℤ)∣9).trans w3))
    have l9 : (9:ℤ)∣(L*A)^3 :=
      (by decide : (9:ℤ)∣27).trans (pow_dvd_pow_of_dvd (pL.mul_right A) 3)
    have l0 : (((L*A)^3:ℤ):ZMod 9)=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr l9
    have c := congrArg (fun x : ℤ => (x:ZMod 9)) center
    simp only [Int.cast_sub,l0,sub_zero] at c
    push_cast at c
    have gate : ∀ b d z : ZMod 9, b^3≠0 → d^3≠0 → z^3=b^3+d^3 → z^3=0 := by decide +kernel
    have w := gate (B:ZMod 9) (D:ZMod 9) (Z:ZMod 9) (h9 bu) (h9 du) c
    have w9 : (9:ℤ)∣Z^3 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by simpa only [Int.cast_pow] using w)
    exact tri.dvd_of_dvd_pow ((by decide : (3:ℤ)∣9).trans w9)
  · have hr := congrArg (fun x : ℤ => (x:ZMod p)) center
    have lr := (ZMod.intCast_zmod_eq_zero_iff_dvd L p).mpr pL
    have br : (B:ZMod p)≠0 := fun h => bu ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h)
    have dr : (D:ZMod p)≠0 := fun h => du ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h)
    push_cast at hr
    rw [lr,zero_mul,zero_pow (by decide : 3≠0),sub_zero] at hr
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd Z p).mp (modular_gate hp h _ _ _ br dr hr)

/-- The resulting squarefree factor is simultaneous across the exceptional primes. -/
theorem exceptional_product {L A B D Z : ℤ}
    (unitB : ∀ p : ℕ, p.Prime → (p:ℤ)∣L → ¬(p:ℤ)∣B)
    (unitD : ∀ p : ℕ, p.Prime → (p:ℤ)∣L → ¬(p:ℤ)∣D)
    (center : Z^3=B^3+D^3-(L*A)^3) :
    (∏ p ∈ ({2,3,7,13} : Finset ℕ).filter (fun p : ℕ => (p:ℤ)∣L), (p:ℤ))∣Z := by
  apply Finset.prod_dvd_of_coprime
  · intro p ph q qh ne
    exact ((Nat.coprime_primes (small_prime (Finset.mem_filter.mp ph).1)
      (small_prime (Finset.mem_filter.mp qh).1)).mpr ne).isCoprime
  · intro p ph
    obtain ⟨h,pL⟩ := Finset.mem_filter.mp ph
    exact exceptional_center h pL (unitB _ (small_prime h) pL) (unitD _ (small_prime h) pL) center

private theorem sum_divides {W L A B D Z : ℤ} (wL : W∣L) (wZ : W∣Z)
    (eq : Z^3=B^3+D^3-(L*A)^3) : W^3∣B^3+D^3 := by
  rw [show B^3+D^3=Z^3+(L*A)^3 by linarith only [eq]]
  exact dvd_add (pow_dvd_pow_of_dvd wZ 3) (pow_dvd_pow_of_dvd (wL.mul_right A) 3)

/-- All inert powers and all ordinary opposite-root split powers shared
by the scale and the center can be charged to one sum of side roots. -/
theorem matched_center_factor {W L A B D Z : ℤ} (wL : W∣L) (wZ : W∣Z)
    (units : ∀ p : ℕ, p.Prime → (p:ℤ)∣W → ¬(p:ℤ)∣ B ∧ ¬(p:ℤ)∣D)
    (match_phase : ∀ p : ℕ, p.Prime → (p:ℤ)∣W →
      p≠3 ∧ (p%3=2 ∨ (p:ℤ)∣B+D))
    (eq : Z^3=B^3+D^3-(L*A)^3) : W^3∣B+D := by
  have sum := sum_divides wL wZ eq
  have cop : IsCoprime W (Q B (-D)) := by
    apply isCoprime_of_primes
    intro p hp pd
    obtain ⟨hb,hd⟩ := units p hp pd
    obtain ⟨away,phase⟩ := match_phase p hp pd
    have root : (p:ℤ)∣B-(-D) := by
      rcases phase with inert|step
      · apply root_congr hp inert (by simpa only [dvd_neg] using hd)
        rw [show B^3-(-D)^3=B^3+D^3 by ring]
        exact pd.trans ((dvd_pow_self W (by decide : 3≠0)).trans sum)
      · simpa only [sub_neg_eq_add] using step
    exact Q_not_dvd hp away hb root
  have mul : W^3∣(B+D)*Q B (-D) := by
    rw [show (B+D)*Q B (-D)=B^3+D^3 by unfold Q; ring]
    exact sum
  exact (show IsCoprime (W^3) (Q B (-D)) from cop.pow_left).dvd_of_dvd_mul_right mul

/-- At three the exact same shared power loses at most one factor of
three when converted to a divisor of the sum of side roots. -/
theorem ramified_power_sum {t : ℕ} (tp : 0<t) {L A B D Z : ℤ}
    (l : (3:ℤ)^t∣L) (z : (3:ℤ)^t∣Z) (bu : ¬(3:ℤ)∣B)
    (eq : Z^3=B^3+D^3-(L*A)^3) : (3:ℤ)^(3*t-1)∣B+D := by
  have deep : (3:ℤ)^(3*t)∣B^3+D^3 := by
    simpa only [←pow_mul,Nat.mul_comm t 3] using sum_divides l z eq
  have mod3 : (3:ℤ)∣B^3-(-D)^3 := by
    rw [show B^3-(-D)^3=B^3+D^3 by ring]
    exact (dvd_pow_self _ (show 3*t≠0 by omega)).trans deep
  obtain ⟨q,hq,qn⟩ := Q_three bu (root_congr_three mod3)
  have f : B^3+D^3=(3:ℤ)*((B+D)*q) := by
    rw [show B^3+D^3=(B+D)*Q B (-D) by unfold Q; ring,hq]
    ring
  have scale : (3:ℤ)*3^(3*t-1)=3^(3*t) := by
    rw [←pow_succ']
    congr 1
    omega
  have d : (3:ℤ)^(3*t-1)∣(B+D)*q :=
    (mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)).mp (by rwa [scale,←f])
  have cop : IsCoprime (3:ℤ) q := Int.prime_three.coprime_iff_not_dvd.mpr qn
  exact (show IsCoprime ((3:ℤ)^(3*t-1)) q from cop.pow_left).dvd_of_dvd_mul_right d

/-- The forced first factor at three gives a second power in the sum of
the two side numerators. -/
theorem ramified_side_sum {L A B D Z : ℤ} (three : (3:ℤ)∣L)
    (bu : ¬(3:ℤ)∣B) (du : ¬(3:ℤ)∣D)
    (eq : Z^3=B^3+D^3-(L*A)^3) : (9:ℤ)∣B+D := by
  have z3 : (3:ℤ)∣Z := exceptional_center (by decide) three bu du eq
  exact ramified_power_sum (t:=1) (by decide) three z3 bu eq

/-- The two shared-denominator charges divide the same positive side sum. -/
theorem matched_ramified_bound {W B D M : ℤ} {t : ℕ} (co : IsCoprime W 3)
    (matched : W^3∣B+D) (ramified : (3:ℤ)^(3*t-1)∣B+D)
    (pos : 0 < B+D) (bM : B<M) (dM : D<M) :
    W^3*3^(3*t-1)<2*M := by
  have three : IsCoprime (W^3) ((3:ℤ)^(3*t-1)) := co.pow
  exact (Int.le_of_dvd pos (three.mul_dvd matched ramified)).trans_lt (by linarith)

private def b (L : ℤ) := 4*L+1
def centerRoot (L s : ℤ) := 7*L+s
private def d (L s : ℤ) := (centerRoot L s)^3-(b L)^3+L^3

def values (L s : ℤ) : Grid ℤ :=
  ![![L^3,(b L)^3,(10*L)^3],
    ![d L s,(centerRoot L s)^3,d L s+999*L^3],
    ![(9*L)^3,(b L)^3+728*L^3,(12*L)^3]]

/-- A side-root condition, indexed by the four noncorner boundary cells. -/
def sides (p : ℕ) {F : Type} (red : F → ZMod p) (g : Grid F) : Prop :=
  red (g 0 1)≠0 ∧ red (g 1 0)≠0 ∧ red (g 1 2)≠0 ∧ red (g 2 1)≠0

def Additive (g : Grid ℤ) : Prop :=
  ∀ i j, g i j+g 0 0=g i 0+g 0 j

theorem real_shape {L s : ℤ} (Lp : 1<L) (sp : 0 ≤ s) (sl : s≤L) :
    Additive (values L s) ∧ (values L s).Injective2 ∧
    (∀ i j, 0<values L s i j) ∧ (∀ i, StrictMono (values L s i)) ∧
    ∀ j, StrictMono (fun i => values L s i j) := by
  let c := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have bp : L < b L := by unfold b; omega
  have bL : b L < 5*L := by unfold b; omega
  have zl : 7*L≤centerRoot L s := by unfold centerRoot; omega
  have zu : centerRoot L s≤8*L := by unfold centerRoot; omega
  have A : L^3 < (b L)^3 := c bp
  have B : (b L)^3<d L s := by
    unfold d
    nlinarith only [c bL,c.monotone zl,pow_pos (show 0<L by omega) 3]
  have C : d L s < (centerRoot L s)^3 := by unfold d; linarith only [A]
  have D : (centerRoot L s)^3 < (9*L)^3 := c (zu.trans_lt (by omega))
  have E : (9*L)^3 < (b L)^3+728*L^3 := by nlinarith only [A]
  have F : (b L)^3+728*L^3 < (10*L)^3 := by
    nlinarith only [c bL,pow_pos (show 0<L by omega) 3]
  have G : (10*L)^3 < d L s+999*L^3 := by
    nlinarith only [A,B]
  have H : d L s+999*L^3 < (12*L)^3 := by
    unfold d
    nlinarith only [A,c.monotone zu,pow_pos (show 0<L by omega) 3]
  let a : Fin 9 → ℤ :=
    ![L^3,(b L)^3,d L s,(centerRoot L s)^3,(9*L)^3,(b L)^3+728*L^3,
      (10*L)^3,d L s+999*L^3,(12*L)^3]
  let index : I → I → Fin 9 := ![![0,1,6],![2,3,7],![4,5,8]]
  have eq (i j : I) : values L s i j=a (index i j) := by
    fin_cases i <;> fin_cases j <;> rfl
  have mi : StrictMono a := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> assumption
  have inj : index.Injective2 := by unfold Function.Injective2; decide +kernel
  have hm : ∀ i, StrictMono (index i) := by unfold StrictMono; decide +kernel
  have vm : ∀ j, StrictMono (fun i => index i j) := by unfold StrictMono; decide +kernel
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [values,d] <;> ring
  · intro i j k l same
    rw [eq,eq] at same
    exact inj (mi.injective same)
  · intro i j
    rw [eq]
    exact (show 0<a 0 from pow_pos (by omega) 3).trans_le (mi.monotone (Fin.zero_le _))
  · intro i j k jk
    rw [eq,eq]
    exact mi (hm i jk)
  · intro j i k ik
    change values L s i j < values L s k j
    rw [eq,eq]
    exact mi (vm j ik)

#print axioms exceptional_center
#print axioms exceptional_product
#print axioms ramified_side_sum
#print axioms matched_center_factor
#print axioms ramified_power_sum
#print axioms matched_ramified_bound
#print axioms real_shape

/-- The selected p-adic branches have exact corner and center roots.
Every side numerator is a unit, so dividing these four roots by L gives the
same exact denominator exponent at p. -/
def Local (p : ℕ) [Fact p.Prime] (L s : ℤ) : Prop :=
  ∃ g : Grid ℤ_[p], (∀ i j, (g i j)^3=(values L s i j:ℤ_[p])) ∧
    g 0 0=(L:ℤ_[p]) ∧ g 0 2=((10*L:ℤ):ℤ_[p]) ∧
    g 2 0=((9*L:ℤ):ℤ_[p]) ∧ g 2 2=((12*L:ℤ):ℤ_[p]) ∧
    g 0 1=(b L:ℤ_[p]) ∧ g 1 1=(centerRoot L s:ℤ_[p]) ∧ sides p PadicInt.toZMod g

private theorem unit_root {p : ℕ} [Fact p.Prime] {u a : ℤ}
    (unit : ¬ (p:ℤ)∣a) (congr : (p:ℤ)∣a^3-u)
    (exists_root : ∃ x : ℤ_[p], x^3=(u:ℤ_[p])) :
    ∃ x : ℤ_[p], x^3=(u:ℤ_[p]) ∧ PadicInt.toZMod x≠0 := by
  obtain ⟨x,hx⟩ := exists_root
  refine ⟨x,hx,?_⟩
  have ha : (a:ZMod p)≠0 := fun h =>
    unit ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^3-u) p).mpr congr
  push_cast at hc
  have hu : (u:ZMod p)≠0 :=
    (sub_eq_zero.mp hc) ▸ pow_ne_zero 3 ha
  intro zero
  have r := congrArg PadicInt.toZMod hx
  apply hu
  simpa only [map_pow,map_intCast,zero,zero_pow (by decide : 3≠0)] using r.symm

private theorem fill {p : ℕ} [Fact p.Prime] (L s : ℤ)
    (bu : PadicInt.toZMod (b L:ℤ_[p])≠0)
    (hD : ∃ x : ℤ_[p], x^3=(d L s:ℤ_[p]) ∧ PadicInt.toZMod x≠0)
    (hF : ∃ x : ℤ_[p], x^3=((d L s+999*L^3:ℤ):ℤ_[p]) ∧ PadicInt.toZMod x≠0)
    (hH : ∃ x : ℤ_[p], x^3=(((b L)^3+728*L^3:ℤ):ℤ_[p]) ∧ PadicInt.toZMod x≠0) :
    Local p L s := by
  obtain ⟨D,hD,uD⟩ := hD
  obtain ⟨F,hF,uF⟩ := hF
  obtain ⟨H,hH,uH⟩ := hH
  let g : Grid ℤ_[p] :=
    ![![(L:ℤ_[p]),(b L:ℤ_[p]),((10*L:ℤ):ℤ_[p])],
      ![D,(centerRoot L s:ℤ_[p]),F],![((9*L:ℤ):ℤ_[p]),H,((12*L:ℤ):ℤ_[p])]]
  refine ⟨g,?_,rfl,rfl,rfl,rfl,rfl,rfl,bu,uD,uF,uH⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [values,g,Matrix.cons_val_two,hD,hF,hH,Int.cast_pow]

/-- At odd or even unramified primes, an admissible Fermat residue for the
prescribed center seed supplies all three local side roots. -/
theorem local_unramified {p : ℕ} [Fact p.Prime] {L s a : ℤ}
    (p3 : p≠3) (pL : (p:ℤ)∣L) (au : ¬(p:ℤ)∣a)
    (seed : (p:ℤ)∣s^3-1-a^3) : Local p L s := by
  let pr := (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))
  have no3 : ¬(p:ℤ)∣3 := by
    intro w
    have pd : p∣3 := by exact_mod_cast w
    exact p3 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp pd)
  have zL : (L:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd L p).mpr pL
  have zB : (b L:ZMod p)=1 := by simp [b,zL]
  have zE : (centerRoot L s:ZMod p)=(s:ZMod p) := by simp [centerRoot,zL]
  have zD : (d L s:ZMod p)=(a:ZMod p)^3 := by
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (s^3-1-a^3) p).mpr seed
    push_cast at z
    unfold d
    push_cast
    rw [zL,zE,zB]
    simpa using sub_eq_zero.mp z
  have lift {u x : ℤ} (xu : ¬(p:ℤ)∣x) (eq : (u:ZMod p)=(x:ZMod p)^3) :
      ∃ r : ℤ_[p], r^3=(u:ℤ_[p]) ∧ PadicInt.toZMod r≠0 := by
    have nu : ¬(p:ℤ)∣3*x^2 := fun h => xu
      (pr.dvd_of_dvd_pow ((pr.dvd_or_dvd h).resolve_left no3))
    have sim : (p:ℤ)∣x^3-u := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [eq,sub_self]
    exact unit_root xu sim (cube_of_mod_p nu sim)
  have bu : PadicInt.toZMod (b L:ℤ_[p])≠0 := by simpa only [map_intCast,zB] using (one_ne_zero : (1:ZMod p)≠0)
  exact fill L s bu (lift au zD)
    (lift (x:=a) au (by push_cast; simp [zD,zL]))
    (lift (x:=1) (by exact pr.not_dvd_one) (by push_cast; simp [zB,zL]))

/-- At three the sides lift to cubes modulo 27, while the actual center
is the prescribed integral root. -/
theorem local_three {L s : ℤ} (hL : (9:ℤ)∣L) (hs : (3:ℤ)∣s) :
    Local 3 L s := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have tl : (3:ℤ)∣L := (show (3:ℤ)∣9 by decide).trans hL
  have l3 : (27:ℤ)∣L^3 := by exact pow_dvd_pow_of_dvd tl 3
  have e3 : (27:ℤ)∣(centerRoot L s)^3 := by
    exact pow_dvd_pow_of_dvd (dvd_add (tl.mul_left 7) hs) 3
  have b3 : (27:ℤ)∣(b L)^3-1 := by
    obtain ⟨t,ht⟩ := hL
    refine ⟨4*t+144*t^2+1728*t^3,?_⟩
    rw [ht]
    unfold b
    ring
  have hd : (27:ℤ)∣d L s+1 := by
    rw [show d L s+1=(centerRoot L s)^3-((b L)^3-1)+L^3 by unfold d; ring]
    exact dvd_add (dvd_sub e3 b3) l3
  have hf : (27:ℤ)∣(d L s+999*L^3)+1 := by
    rw [show d L s+999*L^3+1=(d L s+1)+999*L^3 by ring]
    exact dvd_add hd (l3.mul_left 999)
  have hh : (27:ℤ)∣((b L)^3+728*L^3)-1 := by
    rw [show (b L)^3+728*L^3-1=((b L)^3-1)+728*L^3 by ring]
    exact dvd_add b3 (l3.mul_left 728)
  have lift {u a : ℤ} (au : ¬(3:ℤ)∣a) (div : (27:ℤ)∣a^3-u) :
      ∃ x : ℤ_[3], x^3=(u:ℤ_[3]) ∧ PadicInt.toZMod x≠0 :=
    unit_root au ((by decide : (3:ℤ)∣27).trans div) (cube_of_mod_27 au div)
  have zL : (L:ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd L 3).mpr tl
  have bu : PadicInt.toZMod (b L:ℤ_[3])≠0 := by rw [map_intCast]; simp [b,zL]
  have hd' : (27:ℤ)∣(-1:ℤ)^3-d L s := by
    rw [show (-1:ℤ)^3-d L s=-(d L s+1) by ring]
    exact dvd_neg.mpr hd
  have hf' : (27:ℤ)∣(-1:ℤ)^3-(d L s+999*L^3) := by
    rw [show (-1:ℤ)^3-(d L s+999*L^3)=-((d L s+999*L^3)+1) by ring]
    exact dvd_neg.mpr hf
  have hh' : (27:ℤ)∣(1:ℤ)^3-((b L)^3+728*L^3) := by
    rw [show (1:ℤ)^3-((b L)^3+728*L^3)=-((b L)^3+728*L^3-1) by ring]
    exact dvd_neg.mpr hh
  exact fill L s bu (lift (by decide) hd') (lift (by decide) hf') (lift (by decide) hh')

theorem local_at_all {L s : ℤ}
    (seed : ∀ p : ℕ, p.Prime → (p:ℤ)∣L → p≠3 →
      ∃ a : ℤ, (¬(p:ℤ)∣a) ∧ (p:ℤ)∣s^3-1-a^3)
    (at_three : (3:ℤ)∣L → (9:ℤ)∣L ∧ (3:ℤ)∣s) :
    ∀ p : ℕ, ∀ hp : p.Prime, (p:ℤ)∣L → @Local p ⟨hp⟩ L s := by
  intro p hp lp
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h : p=3
  · subst p
    exact local_three (at_three lp).1 (at_three lp).2
  · obtain ⟨a,au,eq⟩ := seed p hp lp h
    exact local_unramified h lp au eq

/-- All denominator primes may be arbitrarily deep, with exact center
valuation one at every one of them, including 3 and moving split primes. -/
theorem simultaneous_shallow_center {L s : ℤ}
    (depth : ∀ p : ℕ, p.Prime → (p:ℤ)∣L → (p:ℤ)^2∣L)
    (shallow : ∀ p : ℕ, p.Prime → (p:ℤ)∣L → (p:ℤ)∣s ∧ ¬(p:ℤ)^2∣s) :
    ∀ p : ℕ, ∀ hp : p.Prime, (p:ℤ)∣L →
      @Local p ⟨hp⟩ L s ∧ padicValInt p (centerRoot L s)=1 := by
  intro p hp lp
  letI : Fact p.Prime := ⟨hp⟩
  have gate : ∀ q : ℕ, q.Prime → (q:ℤ)∣L → q≠3 →
      ∃ a : ℤ, (¬(q:ℤ)∣a) ∧ (q:ℤ)∣s^3-1-a^3 := by
    intro q hq lq _
    have pr := Nat.prime_iff_prime_int.mp hq
    refine ⟨-1,?_,?_⟩
    · intro hd
      exact pr.not_dvd_one (by simpa using dvd_neg.mpr hd)
    · rw [show s^3-1-(-1:ℤ)^3=s^3 by ring]
      exact dvd_pow (shallow q hq lq).1 (by decide)
  have h3 (pL : (3:ℤ)∣L) : (9:ℤ)∣L ∧ (3:ℤ)∣s :=
    ⟨depth 3 (by decide) pL,(shallow 3 (by decide) pL).1⟩
  have hz : (p:ℤ)∣centerRoot L s := dvd_add (lp.mul_left 7) (shallow p hp lp).1
  have nz : ¬(p:ℤ)^2∣centerRoot L s := by
    intro x
    have d := dvd_sub x ((depth p hp lp).mul_left 7)
    apply (shallow p hp lp).2
    simpa [centerRoot] using d
  exact ⟨local_at_all gate h3 p hp lp,padicValInt_eq (by simpa only [pow_one] using hz) nz⟩

#print axioms local_unramified
#print axioms local_three
#print axioms local_at_all
#print axioms simultaneous_shallow_center

/-- In the equal-denominator chart every prime of the clearing scale sees
a unit side numerator. -/
theorem exact_den_unit {L : ℕ} (Lp : 0<L) {x : ℚ} {n : ℤ}
    (den : x.den=L) (scale : (L:ℚ)*x=n) {p : ℕ} (hp : p.Prime)
    (lp : (p:ℤ)∣(L:ℤ)) : ¬(p:ℤ)∣n := by
  have eq := WholeSquareCenterSlopeFilter.scale_content Lp scale
  rw [den] at eq
  have g : Int.gcd (L:ℤ) n=1 :=
    Nat.eq_of_mul_eq_mul_left Lp (eq.trans (mul_one _).symm)
  intro pn
  exact hp.not_dvd_one (g ▸ Int.dvd_gcd lp pn)

/-- A finite collection of moving denominator primes may be chosen
arbitrarily by taking m squarefree, then raising every prime to depth n. -/
theorem squarefree_power_control {m n : ℕ} (mp : 2 ≤ m) (sq : Squarefree m) (nd : 2 ≤ n) :
    let L := (m:ℤ)^n
    let s := (m:ℤ)
    1<L ∧ Additive (values L s) ∧ (values L s).Injective2 ∧
    (∀ i j, 0<values L s i j) ∧ (∀ i, StrictMono (values L s i)) ∧
    (∀ j, StrictMono (fun i => values L s i j)) ∧
    ∀ p : ℕ, ∀ hp : p.Prime, (p:ℤ)∣L →
      @Local p ⟨hp⟩ L s ∧ padicValInt p (centerRoot L s)=1 := by
  let L : ℤ := (m:ℤ)^n
  have base : (1:ℤ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have ml : (m:ℤ) ≤ L := by
    simpa only [pow_one] using pow_le_pow_right₀ base (show 1 ≤ n by omega)
  have big : 1 < L := (show (1:ℤ) < m by exact_mod_cast (show 1 < m by omega)).trans_le ml
  obtain ⟨ad,inj,pos,ord,ord'⟩ := real_shape big (show 0≤(m:ℤ) by positivity) ml
  refine ⟨big,ad,inj,pos,ord,ord',simultaneous_shallow_center ?_ ?_⟩
  · intro p hp lp
    have d := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow lp
    exact (pow_dvd_pow _ nd).trans (pow_dvd_pow_of_dvd d n)
  · intro p hp lp
    refine ⟨(Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow lp,?_⟩
    intro hd
    exact (Nat.squarefree_iff_prime_squarefree.mp sq p hp)
      (by rw [←pow_two]; exact_mod_cast hd)

/-- No nonzero fixed corner expression can absorb even all new denominator
primes in the separate-place model with an exact center. -/
theorem escape_fixed_corner_factor (K : ℤ) (nz : K≠0) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B<p ∧ ¬(p:ℤ)∣K ∧
      (∀ q : ℕ, ∀ hq : q.Prime, (q:ℤ)∣(p:ℤ)^2 →
        @Local q ⟨hq⟩ ((p:ℤ)^2) p ∧ padicValInt q (centerRoot ((p:ℤ)^2) p)=1) := by
  obtain ⟨p,hi,hp⟩ := Nat.exists_infinite_primes (max (B+1) (K.natAbs+1))
  have pK : ¬(p:ℤ)∣K := by
    intro d
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.ofNat_dvd_left.mp d)
    omega
  exact ⟨p,hp,by omega,pK,(squarefree_power_control hp.two_le hp.prime.squarefree
    (show 2≤2 by decide)).2.2.2.2.2.2⟩

#print axioms exact_den_unit
#print axioms squarefree_power_control
#print axioms escape_fixed_corner_factor

private theorem inert_seed {p : ℕ} (hp : p.Prime) (hi : p%3=2) :
    ∃ a : ℤ, (¬(p:ℤ)∣a) ∧ (p:ℤ)∣(2:ℤ)^3-1-a^3 := by
  letI : Fact p.Prime := ⟨hp⟩
  let t := 2*(p/3)+1
  let u : ZMod p := (7:ZMod p)^t
  have v : (7:ZMod p)≠0 := by
    intro w
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd 7 p).mp (by simpa only [Int.cast_ofNat] using w)
    have e : p=7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp (by exact_mod_cast d)
    omega
  have W : u^3=7 := by
    have hex : t*3=2*(p-1)+1 := by
      dsimp [t]
      omega
    unfold u
    rw [←pow_mul,hex,pow_succ,mul_comm 2 (p-1),pow_mul,ZMod.pow_card_sub_one_eq_one v,one_pow,one_mul]
  let a : ℤ := u.val
  have ac : (a:ZMod p)=u := by
    simpa only [a,Int.cast_natCast] using ZMod.natCast_zmod_val u
  refine ⟨a,?_,?_⟩
  · intro h
    have an := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr h
    rw [ac] at an
    exact (pow_ne_zero t v) an
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ac,W]
    ring

/-- At every chosen odd inert prime, and also at split prime 19, the
same exact integral center may be a unit simultaneously. -/
theorem simultaneous_unit_center {L : ℤ}
    (support : ∀ p : ℕ, p.Prime → (p:ℤ)∣L → (5≤p ∧ p%3=2) ∨ p=19) :
    ∀ p : ℕ, ∀ hp : p.Prime, (p:ℤ)∣L →
      @Local p ⟨hp⟩ L 2 ∧ padicValInt p (centerRoot L 2)=0 := by
  intro p hp lp
  have se : ∀ q : ℕ, q.Prime → (q:ℤ)∣L → q≠3 →
      ∃ a : ℤ, (¬(q:ℤ)∣a) ∧ (q:ℤ)∣(2:ℤ)^3-1-a^3 := by
    intro q hq qL _
    rcases support q hq qL with h|rfl
    · exact inert_seed hq h.2
    · exact ⟨4,by decide,by decide⟩
  have h3 (pd : (3:ℤ)∣L) : (9:ℤ)∣L ∧ (3:ℤ)∣(2:ℤ) := by
    rcases support 3 (by decide) pd with h|h <;> omega
  have center_unit : ¬(p:ℤ)∣centerRoot L 2 := by
    intro he
    have d : (p:ℤ)∣(2:ℤ) := by simpa [centerRoot] using dvd_sub he (lp.mul_left 7)
    have h := Nat.le_of_dvd (by decide : 0<2) (show p∣2 by exact_mod_cast d)
    rcases support p hp lp with k|k <;> omega
  exact ⟨local_at_all se h3 p hp lp,padicValInt.eq_zero_of_not_dvd center_unit⟩

#print axioms simultaneous_unit_center

/-- Exact reduced denominator of the common rational center of the model. -/
theorem center_den_formula {L : ℕ} (Lp : 0 < L) (s : ℤ) :
    ((centerRoot (L:ℤ) s:ℚ)/(L:ℚ)).den*Int.gcd (L:ℤ) s=L := by
  let Z := centerRoot (L:ℤ) s
  have Ln : (L:ℚ)≠0 := by exact_mod_cast Lp.ne'
  have hm : (L:ℚ)*((Z:ℚ)/(L:ℚ))=(Z:ℚ) := by rw [mul_comm,div_mul_cancel₀ _ Ln]
  have eg : Int.gcd (L:ℤ) Z=Int.gcd (L:ℤ) s := by
    unfold Z centerRoot
    exact Int.gcd_mul_right_add_right _ _ _
  have h := WholeSquareCenterSlopeFilter.scale_content Lp hm
  rw [eg] at h
  exact h

theorem unit_center_keeps_denominator {L : ℕ} (Lp : 0 < L) (cop : Int.gcd (L:ℤ) (2:ℤ)=1) :
    ((centerRoot (L:ℤ) 2:ℚ)/(L:ℚ)).den=L := by
  simpa only [cop,mul_one] using center_den_formula Lp 2

#print axioms center_den_formula
#print axioms unit_center_keeps_denominator

end OMA.SemiMagicCubes.WholeSquareEqualDenominator
