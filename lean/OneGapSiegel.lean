import OneGapDenominator
import OneGapFiniteness

/-! A fixed rational cube gap with finite support for the split denominator primes.
The external S-integral finiteness theorem is an explicit premise of the Lean bridge. -/

namespace OMA.SemiMagicCubes.OneGapSiegel

open RationalGapDenominator

/-- Only the primes congruent to one mod three are restricted. -/
def Allowed (S : Finset ℕ) (x : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ x.den → p % 3 = 1 → p ∈ S

/-- Usual rational S-integrality, stated in terms of the reduced denominator. -/
def IntegralOutside (S : Finset ℕ) (x : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ x.den → p ∈ S

theorem common_den {x y : ℚ} {H : ℤ} (gap : y^3-x^3=H) :
    y.den=x.den ∧ y.num^3-x.num^3=H*(x.den : ℤ)^3 := by
  have e : y^3=x^3+(H : ℚ) := by linarith
  have eq := congrArg Rat.den e
  rw [Rat.den_pow,Rat.add_intCast_den,Rat.den_pow] at eq
  have d := Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0) eq
  refine ⟨d,?_⟩
  have a := (Rat.mul_den_eq_num x).symm
  have b := (Rat.mul_den_eq_num y).symm
  rw [d] at b
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [a,b]
  linear_combination (x.den : ℚ)^3 * gap

private theorem unit_num {x : ℚ} {p : ℕ} (hp : p.Prime) (hd : p ∣ x.den) :
    ¬ (p : ℤ) ∣ x.num := by
  exact OneGapDenominator.not_dvd_of_coprime x.reduced hp hd

private theorem cube_multiple {u v H d : ℤ} (eq : v^3-u^3=H*d^3) {p : ℕ}
    (hd : (p : ℤ) ∣ d) : (p : ℤ) ∣ u^3-v^3 := by
  rw [show u^3-v^3= -(H*d^3) by linarith, dvd_neg]
  exact dvd_mul_of_dvd_right (dvd_pow hd (by decide : (3 : ℕ) ≠ 0)) H

/-- Every rational prime of the cleared Eisenstein norm divides 3H or is
a split prime of the original denominator. -/
theorem norm_support {x y : ℚ} {H : ℤ} (gap : y^3-x^3=H) {p : ℕ}
    (hp : p.Prime) (hQ : (p : ℤ) ∣ Q x.num y.num) :
    p=3 ∨ (p : ℤ) ∣ H ∨ (p ∣ x.den ∧ p % 3=1) := by
  obtain ⟨d,eq⟩ := common_den gap
  have factor : (y.num-x.num)*Q x.num y.num=H*(x.den : ℤ)^3 := by
    rw [←eq]; unfold Q; ring
  have dv := dvd_mul_of_dvd_right hQ (y.num-x.num)
  rw [factor] at dv
  have hpz := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd dv with hh | hd
  · exact Or.inr (Or.inl hh)
  have pd := hpz.dvd_of_dvd_pow hd
  have pn := Int.natCast_dvd_natCast.mp pd
  by_cases h3 : p=3
  · exact Or.inl h3
  right; right; refine ⟨pn,?_⟩
  by_contra bad
  have rem := Nat.mod_lt p (by decide : 0<3)
  have p3 : ¬ 3 ∣ p := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have h2 : p % 3=2 := by omega
  have cu := root_congr hp h2 (unit_num hp (d.symm ▸ pn)) (cube_multiple eq pd)
  exact Q_not_dvd hp h3 (unit_num hp pn) cu hQ

/-- Shift by a cube root of unity to the Mordell curve. Both inverse formulas
are included, with x multiplied by z to keep denominators symmetric. -/
theorem shifted_weierstrass {K : Type*} [Field K] [CharZero K] {z x y h : K}
    (hz : z^3=1) (gap : y^3-x^3=h) (hh : h≠0) :
    let U := 12*h/(y-z*x)
    let V := 36*h*(y+z*x)/(y-z*x)
    V^2=U^3-432*h^2 ∧ (V+36*h)/(6*U)=y ∧ (V-36*h)/(6*U)=z*x := by
  have e : y^3-(z*x)^3=h := by rw [mul_pow,hz,one_mul,gap]
  have nz : y-z*x≠0 := fun bad => hh (by rw [←e,sub_eq_zero.mp bad,sub_self])
  have f (a b : K) (hne : b-a≠0) (hgap : b^3-a^3=h) :
      (36*h*(b+a)/(b-a))^2=(12*h/(b-a))^3-432*h^2 := by
    rw [←hgap]
    field_simp
    ring
  refine ⟨f _ _ nz e,?_,?_⟩ <;> field_simp <;> ring

/-- Rationalizing v-zu only introduces the integer Eisenstein norm as denominator. -/
theorem eisenstein_clear {K : Type*} [Field K] {z u v : K}
    (hz : z^2+z+1=0) (hn : v-z*u≠0) :
    (u^2+u*v+v^2)/(v-z*u) = v-z^2*u := by
  apply (div_eq_iff hn).mpr
  linear_combination (u*v + (1-z)*u^2) * hz

#print axioms shifted_weierstrass
#print axioms eisenstein_clear

private theorem den_dvd_clear {z : ℚ} {c m : ℤ} (eq : z*c=m) : (z.den : ℤ) ∣ c := by
  by_cases zero : c=0
  · simp [zero]
  have e : z=(m : ℚ)/c := (eq_div_iff (by exact_mod_cast zero)).mpr eq
  rw [e,←Rat.divInt_eq_div]
  exact Rat.den_dvd _ _

private theorem integral_coord {S : Finset ℕ} {x y z : ℚ} {H N M : ℤ}
    (gap : y^3-x^3=H) (allow : Allowed S x)
    (dc : z*((x.den : ℤ)^2 : ℤ)=N) (qc : z*(Q x.num y.num : ℤ)=M)
    (ram : 3 ∣ x.den → (3 : ℤ) ∣ M) : IntegralOutside S z := by
  intro p hp pd
  have pp := Int.natCast_dvd_natCast.mpr pd
  have dz := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (pp.trans (den_dvd_clear dc))
  have dn := Int.natCast_dvd_natCast.mp dz
  have nq := pp.trans (den_dvd_clear qc)
  have ⟨dy,eq⟩ := common_den gap
  by_cases split : p % 3=1
  · exact allow p hp dn split
  exfalso
  by_cases three : p=3
  · subst p
    have cu := root_congr_three (cube_multiple eq dz)
    obtain ⟨k,qk,kn⟩ := Q_three (unit_num hp dn) cu
    obtain ⟨m,hm⟩ := ram dn
    have clear : z*(k : ℚ)=m := by
      rw [qk,hm] at qc
      push_cast at qc
      linear_combination qc / 3
    exact kn (pp.trans (den_dvd_clear clear))
  have p3 : ¬3 ∣ p := fun h => three ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have rem := Nat.mod_lt p (by decide : 0<3)
  have h2 : p % 3=2 := by omega
  exact Q_not_dvd hp three (unit_num hp dn)
    (root_congr hp h2 (unit_num hp (dy.symm ▸ dn)) (cube_multiple eq dz)) nq

/-- The difference and three times the difference of squares satisfy a squarefree
quartic. For integral gap both coordinates have denominators supported on S alone. -/
theorem quartic_integral {S : Finset ℕ} {x y : ℚ} {H : ℤ}
    (gap : y^3-x^3=H) (ha : Allowed S x) :
    let A := y-x
    let B := 3*(y^2-x^2)
    B^2=12*H*A-3*A^4 ∧ IntegralOutside S A ∧ IntegralOutside S B := by
  obtain ⟨d,eq⟩ := common_den gap
  have u := (Rat.mul_den_eq_num x).symm
  have v := (Rat.mul_den_eq_num y).symm
  rw [d] at v
  have norm : (Q x.num y.num : ℚ)=(x^2+x*y+y^2)*(x.den : ℚ)^2 := by
    unfold Q; push_cast; rw [u,v]; ring
  refine ⟨by linear_combination 12*(y-x)*gap,?_,?_⟩
  · apply integral_coord gap ha (N := (y.num-x.num)*x.den) (M := H*(x.den : ℤ)^2)
    · push_cast; rw [u,v]; ring
    · push_cast; rw [norm]; linear_combination (x.den : ℚ)^2 * gap
    · intro hd; exact dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hd) (by decide : (2 : ℕ) ≠ 0)) _
  · apply integral_coord gap ha (N := 3*(y.num^2-x.num^2)) (M := 3*H*x.den*(y.num+x.num))
    · push_cast; rw [u,v]; ring
    · push_cast; rw [norm,u,v]; linear_combination 3*(x.den : ℚ)^2*(y+x)*gap
    · intro; exact ⟨H*x.den*(y.num+x.num),by ring⟩

/-- Squarefreeness, expressed by disjointness of the roots of the quartic and
its formal derivative in every characteristic-zero field. -/
theorem quartic_simple_roots {K : Type*} [Field K] [CharZero K] {h a : K}
    (hh : h≠0) (root : 12*h*a-3*a^4=0) : 12*h-12*a^3≠0 := by
  intro der
  have e : h=a^3 := by linear_combination der / 12
  rw [e] at root hh
  have z : a^4=0 := by linear_combination root / 9
  have az : a=0 := by simpa using z
  exact hh (by simp [az])

/-- The inverse on A ≠ 0 recovers both rational roots. -/
def recover (q : ℚ × ℚ) : ℚ × ℚ :=
  ((q.2-3*q.1^2)/(6*q.1),(q.2+3*q.1^2)/(6*q.1))

theorem recover_quartic {x y : ℚ} (xy : x<y) :
    recover (y-x,3*(y^2-x^2))=(x,y) := by
  have nz := (sub_pos.mpr xy).ne'
  ext <;> dsimp [recover] <;> field_simp <;> ring

/-- The single external input, an instance of Siegel's theorem or of the explicit
height bound of Bérczes, Evertse and Győry, Theorem 2.2. -/
def QuarticPoints (S : Finset ℕ) (H : ℤ) : Set (ℚ × ℚ) :=
  {q | IntegralOutside S q.1 ∧ IntegralOutside S q.2 ∧ q.2^2=12*H*q.1-3*q.1^4}

def Pairs (S : Finset ℕ) (h : ℚ) : Set (ℚ × ℚ) :=
  {q | 0<q.1 ∧ q.1<q.2 ∧ (Allowed S q.1 ∨ Allowed S q.2) ∧ q.2^3-q.1^3=h}

theorem integer_pairs_of_quartic {S : Finset ℕ} {H : ℤ} (hf : (QuarticPoints S H).Finite) :
    (Pairs S H).Finite := by
  apply (hf.image recover).subset
  rintro ⟨x,y⟩ ⟨_,xy,one,gap⟩
  have ha : Allowed S x := one.elim id (fun hy p hp hd => hy p hp ((common_den gap).1.symm ▸ hd))
  have ⟨eq,a,b⟩ := quartic_integral gap ha
  exact ⟨_,⟨a,b,eq⟩,recover_quartic xy⟩

private theorem allowed_scale {S : Finset ℕ} {x : ℚ} (hx : Allowed S x) (d : ℕ) :
    Allowed S (d*x) := by
  intro p hp hd hs
  apply hx p hp _ hs
  exact hd.trans (by simpa using Rat.mul_den_dvd (d : ℚ) x)

/-- The coefficient needed after clearing a rational gap. -/
theorem scaled_gap (h : ℚ) : (h.den : ℚ)^3*h=((h.num*(h.den : ℤ)^2 : ℤ) : ℚ) := by
  push_cast
  rw [←Rat.mul_den_eq_num]
  ring

/-- Conditional Lean bridge for any positive rational gap, with the finite
prime set unchanged even when it omits the prime divisors of the gap. -/
theorem rational_pairs_of_quartic {S : Finset ℕ} {h : ℚ}
    (hf : (QuarticPoints S (h.num*(h.den : ℤ)^2)).Finite) : (Pairs S h).Finite := by
  let d : ℚ := h.den
  have hd : 0<d := by dsimp [d]; exact_mod_cast h.den_pos
  let f (q : ℚ × ℚ) : ℚ × ℚ := (q.1/d,q.2/d)
  apply ((integer_pairs_of_quartic hf).image f).subset
  rintro ⟨x,y⟩ ⟨hx,xy,one,gap⟩
  refine ⟨(d*x,d*y),⟨mul_pos hd hx,mul_lt_mul_of_pos_left xy hd,
    one.imp (fun a => allowed_scale a _) (fun b => allowed_scale b _),?_⟩,?_⟩
  · change (d*y)^3-(d*x)^3=_
    rw [←scaled_gap]
    linear_combination d^3*gap
  · ext <;> dsimp [f] <;> field_simp

/-- This conclusion can be passed directly to OneGapFiniteness.finite_grids_of_finite_starts. -/
theorem finite_starts_of_quartics (S : Finset ℕ)
    (siegel : ∀ H : ℤ, 0<H → (QuarticPoints S H).Finite) (h : ℚ) (hh : 0<h) :
    {x : ℚ | 0<x ∧ Allowed S x ∧ ∃ y : ℚ, x<y ∧ Allowed S y ∧ y^3-x^3=h}.Finite := by
  have hb : 0 < h.num*(h.den : ℤ)^2 := mul_pos (Rat.num_pos.mpr hh) (by positivity)
  apply ((rational_pairs_of_quartic (siegel _ hb)).image Prod.fst).subset
  rintro x ⟨hx,ha,y,xy,hy,gap⟩
  exact ⟨(x,y),⟨hx,xy,Or.inl ha,gap⟩,rfl⟩

open ResearchClaims in
/-- Only one horizontal cube gap is fixed, including the outer pair of columns. -/
theorem finite_grids_of_quartics (S : Finset ℕ)
    (siegel : ∀ H : ℤ, 0<H → (QuarticPoints S H).Finite) (h : ℚ) {j k : Fin 3} (jk : j < k) :
    {g : Grid ℚ | SortedRootGrid g ∧ (∀ i l, Allowed S (g i l)) ∧ g 0 k^3-g 0 j^3=h}.Finite :=
  OneGapFiniteness.finite_grids_of_finite_starts (finite_starts_of_quartics S siegel) h jk

open ResearchClaims in
theorem finite_vertical_grids_of_quartics (S : Finset ℕ)
    (siegel : ∀ H : ℤ, 0<H → (QuarticPoints S H).Finite) (h : ℚ) {j k : Fin 3} (jk : j < k) :
    {g : Grid ℚ | SortedRootGrid g ∧ (∀ i l, Allowed S (g i l)) ∧ g k 0^3-g j 0^3=h}.Finite := by
  let tr (g : Grid ℚ) : Grid ℚ := fun i l => g l i
  apply ((finite_grids_of_quartics S siegel h jk).image tr).subset
  rintro g ⟨⟨inj,pos,row,col,add⟩,a,e⟩
  refine ⟨tr g,⟨⟨fun _ _ _ _ he => ⟨(inj he).2,(inj he).1⟩,fun i l => pos l i,col,row,?_⟩,
    fun i l => a l i,e⟩,rfl⟩
  intro i l
  exact (add l i).trans (add_comm ..)

/-- The two fixed gaps in a column define a genus-ten complete intersection
when 0 < b < c. Its rational-point finiteness is the external Faltings input. -/
def ColumnTriples (b c : ℚ) : Set (Fin 3 → ℚ) :=
  {r | r 1^3-r 0^3=b ∧ r 2^3-r 0^3=c}

open ResearchClaims in
/-- One marked endpoint per row of the fixed horizontal gap suffices. The
remaining six entries have no support restriction. -/
theorem three_marks {S : Finset ℕ} {h : ℚ} {j k : Fin 3} (jk : j < k)
    (pairs : (Pairs S h).Finite)
    (triples : ∀ b c : ℚ, 0<b → b<c → (ColumnTriples b c).Finite) :
    {g : Grid ℚ | SortedRootGrid g ∧ (∀ i, Allowed S (g i j) ∨ Allowed S (g i k)) ∧
      g 0 k^3-g 0 j^3=h}.Finite := by
  let F : Set ℚ := Prod.fst '' Pairs S h
  let rows : Set (Fin 3 → ℚ) := {r | (∀ i, r i ∈ F) ∧ StrictMono r}
  have fr : rows.Finite := (Set.Finite.pi' (fun _ : Fin 3 => pairs.image Prod.fst)).subset
    (fun _ hr => hr.1)
  let C (r : Fin 3 → ℚ) := ColumnTriples (r 1^3-r 0^3) (r 2^3-r 0^3)
  have fc : (⋃ r ∈ rows, C r).Finite := fr.biUnion (fun r hr => by
    have mono : StrictMono (fun i => r i^3) := (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)).comp hr.2
    exact triples _ _ (sub_pos.mpr (mono (by decide : (0 : Fin 3)<1)))
      (sub_lt_sub_right (mono (by decide : (1 : Fin 3)<2)) _))
  apply Set.Finite.of_injOn (f := fun g : Grid ℚ => fun l i => g i l) (ht := Set.Finite.pi' fun _ : Fin 3 => fc)
  · rintro g ⟨hg,mark,eq⟩ l
    let r (i : Fin 3) := g i j
    have hr : r ∈ rows := by
      refine ⟨fun i => ⟨(g i j,g i k),⟨hg.2.1 i j,hg.2.2.1 i jk,mark i,?_⟩,rfl⟩,hg.2.2.2.1 j⟩
      linarith only [hg.2.2.2.2 i j,hg.2.2.2.2 i k,eq]
    apply Set.mem_iUnion₂.mpr
    refine ⟨r,hr,?_,?_⟩
    · change g 1 l^3-g 0 l^3=g 1 j^3-g 0 j^3
      linarith only [hg.2.2.2.2 1 l,hg.2.2.2.2 1 j]
    · change g 2 l^3-g 0 l^3=g 2 j^3-g 0 j^3
      linarith only [hg.2.2.2.2 2 l,hg.2.2.2.2 2 j]
  · intro g _ f _ e
    funext i l
    exact congrFun (congrFun e l) i

/-- A nonempty split-prime example with a simultaneous inert denominator. -/
theorem sample_pair : ((17/38,73/38) : ℚ × ℚ) ∈ Pairs {19} 7 ∧
    recover (28/19,3780/361) = (17/38,73/38) := by
  refine ⟨⟨by norm_num,by norm_num,Or.inl ?_,by norm_num⟩,by norm_num [recover]⟩
  intro p hp hd hs
  change p ∣ (17/38 : ℚ).den at hd
  rw [show (17/38 : ℚ).den=38 by decide +kernel] at hd
  rw [show 38=2*19 by decide] at hd
  rcases hp.dvd_mul.mp hd with h2|h19
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    omega
  · simpa using (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp h19

#print axioms three_marks
#print axioms sample_pair

#print axioms finite_grids_of_quartics
#print axioms finite_vertical_grids_of_quartics

#print axioms common_den
#print axioms norm_support
#print axioms quartic_integral
#print axioms quartic_simple_roots
#print axioms recover_quartic
#print axioms integer_pairs_of_quartic
#print axioms scaled_gap
#print axioms rational_pairs_of_quartic
#print axioms finite_starts_of_quartics

end OMA.SemiMagicCubes.OneGapSiegel
