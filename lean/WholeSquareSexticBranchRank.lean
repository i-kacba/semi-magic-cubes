import WholeSquareShiftDisk
import WholeSquarePhysicalScale
import WholeSquareSexticPrivateCredit
import WholeSquareResidualMatching

/-! Move an isolated finite branch disk to the integral infinity chart. -/
namespace OMA.SemiMagicCubes.WholeSquareSexticBranchRank
open ResearchClaims WholeSquarePhysicalScale PrimitiveRoots

/-- This coordinate change is available over the rational base field. -/
theorem reciprocal_chart {F : Type*} [Field F] {t h k u : F}
    (tn : t≠0) (hn : h≠0) (kn : k≠0) (un : u≠0) (eq : t*(t+h)=u^3*(t+k)) :
    let T := k/(h*t)
    let H := 1/h
    let K := k/h^2
    let U := 1/u
    T*(T+H)=U^3*(T+K) ∧ K/(H*T)=t ∧ 1/H=h ∧ K/H^2=k ∧ 1/U=u := by
  dsimp only
  constructor
  · field_simp [tn,hn,kn,un]
    linear_combination -eq
  · field_simp [tn,hn,kn,un]; simp

theorem reciprocal_branch {F : Type*} [Field F] {t h k u : F}
    (tn : t≠0) (hn : h≠0) (kn : k≠0) (dn : t+k≠0)
    (eq : t*(t+h)=u^3*(t+k)) :
    (k/(h*t))/(1/u)^3=(1+t/h)/(1+t/k) := by
  rw [show 1+t/k=(t+k)/k by field_simp [kn]; ring]
  field_simp [tn,hn,kn,dn]
  linear_combination -eq

/-- a is the depth of the isolated numerator and b,c those of its partners.
The rational homothety makes both new gaps integral, with exact excess depth. -/
theorem numerator_depth {a b c : ℤ} (ab : b<a) (ac : c<a) :
    let r := max b (2*b-c)
    0≤3*r-3*b ∧ 0≤3*r+3*c-6*b ∧ r-a-b+c=max b c-a ∧ r-a-b+c<0 := by
  dsimp only
  rcases le_total b c with bc|cb
  · rw [max_eq_right bc,max_eq_left (by omega : 2*b-c≤b)]; omega
  · rw [max_eq_left cb,max_eq_right (by omega : b≤2*b-c)]; omega

/-- For an isolated denominator, the physical point lies in the opposite
infinity disk. Hyperelliptic conjugation exchanges the two branches. -/
theorem denominator_depth {a b c : ℤ} (ab : b<a) (ac : c<a) :
    b+c-a-min b c=max b c-a ∧ b+c-a-min b c<0 := by
  rcases le_total b c with bc|cb
  · rw [min_eq_left bc,max_eq_right bc]; omega
  · rw [min_eq_right cb,max_eq_left cb]; omega

theorem flip_branch {F : Type*} [Field F] {t h k u : F} (un : u≠0)
    (eq : t*(t+h)=u^3*(t+k)) :
    let R := u^3-h-t
    R*(R+h)=u^3*(R+k) ∧ R/u^3=1-(h+t)/u^3 := by
  dsimp only
  constructor
  · linear_combination eq
  · field_simp [un]; ring

/-- At each prime the isolated-branch principle for a pair of rows is
the upper bound on the smaller of the two numerator valuations. -/
theorem pair_credit {a b h k : ℕ} (ap : a≠0) (bp : b≠0) (hp : h≠0) (kp : k≠0)
    (isolated : ∀ p : ℕ, p.Prime →
      ¬(max (h.factorization p) (k.factorization p) < 3*a.factorization p ∧
        max (h.factorization p) (k.factorization p) < 3*b.factorization p)) :
    (a.gcd b)^3 ∣ h.lcm k := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (Nat.gcd_ne_zero_left ap))
    (Nat.lcm_ne_zero hp kp)).mp
  intro p
  rw [Nat.factorization_pow,Nat.factorization_gcd ap bp,Nat.factorization_lcm hp kp,
    Finsupp.smul_apply,Finsupp.inf_apply,Finsupp.sup_apply,smul_eq_mul]
  by_cases prime : p.Prime
  · have no := isolated p prime
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

/-- The numerators after division by the lcm of row contents are the
primitive row roots. Thus the credit also bounds the pairwise crossGcd. -/
theorem cross_credit {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i l j : Fin 3) {h k : ℕ}
    (dv : (Nat.gcd (rowRoot g i j) (rowRoot g l j))^3 ∣ h.lcm k) :
    (colScale g j * Nat.gcd (crossGcd g i j) (crossGcd g l j))^3 ∣ h.lcm k := by
  rw [(cell_reconstruction hg prim i j).2.1,(cell_reconstruction hg prim l j).2.1,
    Nat.gcd_mul_left] at dv
  exact dv

/-- A rank-at-most-one axis can have no prime at which two row contents
are strictly below the threshold keeping both cube gaps integral. -/
theorem repeated_max {a b c n : ℕ} (ab : a≤b) (bc : b≤c) (cn : c≤n)
    (no : ¬(a<n ∧ b<n)) : b=c ∧ c=n := by omega

/-- At seven, there is only one possible integral start for three distinct
shifts, and at least one of its three values is zero. -/
private def isCube7 (t : ZMod 7) : Prop := t=0 ∨ t=1 ∨ t= -1
private instance (t : ZMod 7) : Decidable (isCube7 t) := by unfold isCube7; infer_instance

theorem cubes_seven (x : ZMod 7) : isCube7 (x^3) := by
  revert x; decide +kernel

private theorem triple7 {a b c : ZMod 7} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (x : isCube7 a) (y : isCube7 b) (z : isCube7 c) :
    a+b+c=0 ∧ (a=0 ∨ b=0 ∨ c=0) := by
  rcases x with x|x|x <;> rcases y with y|y|y <;> rcases z with z|z|z <;>
    subst_vars <;> simp_all

theorem good_seven (t u h k : ZMod 7) (hn : h≠0) (kn : k≠0) (hk : h≠k)
    (x : isCube7 t) (y : isCube7 (t+h)) (z : isCube7 (t+k))
    (X : isCube7 u) (Y : isCube7 (u+h)) (Z : isCube7 (u+k)) :
    t=u ∧ (t=0 ∨ t+h=0 ∨ t+k=0) := by
  have data (v : ZMod 7) := triple7 (a:=v) (b:=v+h) (c:=v+k)
    (by simpa using hn) (by simpa using kn) (by simpa using hk)
  have f := data t x y z
  have g := data u X Y Z
  have eq : (3:ZMod 7)*(t-u)=0 := by linear_combination f.1-g.1
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by decide)),f.2⟩

/-- The non-private part of the product is the median valuation when the
three crossGcd entries have no common factor. -/
theorem median_product (a b c : ℕ) (ap : a≠0) (bp : b≠0) (cp : c≠0)
    (co : a.gcd (b.gcd c)=1) :
    a*b*c=(a.lcm (b.lcm c))*((a.gcd b).lcm ((b.gcd c).lcm (a.gcd c))) := by
  have gn {x y : ℕ} (h : x≠0) : x.gcd y≠0 := Nat.gcd_ne_zero_left h
  have ln {x y : ℕ} (h : x≠0) (k : y≠0) : x.lcm y≠0 := Nat.lcm_ne_zero h k
  apply Nat.factorization_inj (mul_ne_zero (mul_ne_zero ap bp) cp)
    (mul_ne_zero (ln ap (ln bp cp)) (ln (gn ap) (ln (gn bp) (gn ap))))
  ext p
  have z := congrArg (fun n : ℕ => n.factorization p) co
  simp only [Nat.factorization_gcd ap (gn bp),Nat.factorization_gcd bp cp,
    Nat.factorization_one,Finsupp.inf_apply,Finsupp.zero_apply] at z
  simp only [Nat.factorization_mul ap bp,Nat.factorization_mul (mul_ne_zero ap bp) cp,
    Nat.factorization_mul (ln ap (ln bp cp)) (ln (gn ap) (ln (gn bp) (gn ap))),
    Nat.factorization_lcm ap (ln bp cp),Nat.factorization_lcm bp cp,
    Nat.factorization_lcm (gn ap) (ln (gn bp) (gn ap)),
    Nat.factorization_lcm (gn bp) (gn ap),Nat.factorization_gcd ap bp,
    Nat.factorization_gcd bp cp,Nat.factorization_gcd ap cp,
    Finsupp.add_apply,Finsupp.inf_apply,Finsupp.sup_apply]
  omega

theorem cube_lcm_dvd {a b n : ℕ} (ap : a≠0) (bp : b≠0) (np : n≠0)
    (ha : a^3∣n) (hb : b^3∣n) : (a.lcm b)^3∣n := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (Nat.lcm_ne_zero ap bp)) np).mp
  intro p
  have av := (Nat.factorization_le_iff_dvd (pow_ne_zero _ ap) np).mpr ha p
  have bv := (Nat.factorization_le_iff_dvd (pow_ne_zero _ bp) np).mpr hb p
  simp only [Nat.factorization_pow,Nat.factorization_lcm ap bp,Finsupp.smul_apply,
    Finsupp.sup_apply,smul_eq_mul] at av bv ⊢
  omega


/-- Reciprocal coordinates interchange the two canonical differentials:
dU/V=-h*u*du/v and U*dU/V=-h*du/v. -/
theorem reciprocal_ordinate {F : Type*} [Field F] {t h k u : F}
    (tn : t≠0) (hn : h≠0) (un : u≠0) (eq : t*(t+h)=u^3*(t+k)) :
    (2*(k/(h*t))+1/h-(1/u)^3)*h*u^3=2*t+h-u^3 := by
  calc
    _ = 2*(k*u^3/t)+u^3-h := by field_simp [tn,hn,un]
    _ = _ := by field_simp [tn]; linear_combination -2*eq

/-- Two distinct physical cube starts cannot have equal abscissa u, since
the hyperelliptic partner has cube class [-k]. -/
theorem distinct_parameters {t w h k u : ℚ} (ne : t≠w) (kn : ¬∃ z : ℚ, z^3=k)
    {x y z : ℚ} (wn : x^3=w) (yn : y^3=t+h) (zn : z^3=t+k) (yz : y≠0)
    (te : t*(t+h)=u^3*(t+k)) (we : w*(w+h)=u^3*(w+k)) : False := by
  have prod : (t-w)*(t+w+h-u^3)=0 := by linear_combination te-we
  have sec := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ne)
  have relate : w*(t+k)= -k*(t+h) := by
    linear_combination (t+k)*sec-te
  apply kn
  refine ⟨-(x*z/y),?_⟩
  field_simp [yz]
  rw [← yn,← zn,← wn] at relate
  linear_combination -relate

def minTwice (b c e : ℤ) : Prop :=
  (b=c ∧ b≤e) ∨ (b=e ∧ b≤c) ∨ (c=e ∧ c≤b)

/-- The same reciprocal scaling works at either of the two numerator branches.
The conjugated second start t* has valuation 3*(a+c-e). -/
theorem same_numerator_disk {a b c e : ℤ} (ultra : minTwice b c e)
    (deep : max b e<a) :
    max b (2*b-c)=max b (2*b-e) ∧ max b (2*b-c)<a+b-e ∧
    max b c<a+c-e := by
  rcases ultra with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩ <;> omega

/-- At opposite branches equality of logarithmic slopes requires
a_N+a_D=2c+e-b+2*v(2), impossible beyond the stated collision depth. -/
theorem mixed_slopes {a d b c e dy : ℤ} (ultra : minTwice b c e)
    (an : max b (max c e)+dy<a) (ad : max b (max c e)+dy<d) :
    a+b-c-dy≠c+e-d+dy := by
  rcases ultra with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩ <;> omega


/-- The common depth bound for two cells, as an integer divisibility. -/
theorem two_cell_credit {a d B : ℕ} (ap : a≠0) (dp : d≠0) (bp : B≠0)
    (bound : ∀ p : ℕ, p.Prime →
      ¬(B.factorization p+3*(2:ℕ).factorization p<3*a.factorization p ∧
        B.factorization p+3*(2:ℕ).factorization p<3*d.factorization p)) :
    (a.gcd d)^3 ∣ 8*B := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (Nat.gcd_ne_zero_left ap))
    (mul_ne_zero (by decide) bp)).mp
  intro p
  rw [show (8:ℕ)=2^3 by decide,Nat.factorization_mul (by decide) bp]
  simp only [Nat.factorization_pow,Nat.factorization_gcd ap dp,Finsupp.smul_apply,
    Finsupp.add_apply,Finsupp.inf_apply,smul_eq_mul]
  by_cases prime : p.Prime
  · have no := bound p prime
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

/-- Sum all repeated valuations after discarding one largest entry. -/
theorem repeated_budget {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℕ)
    (pivot : I) (cap k : ℕ) (maximal : ∀ i, v i≤v pivot)
    (credit : ∀ i, i≠pivot → 3*min (v i) (v pivot)≤cap)
    (count : ((Finset.univ.erase pivot).filter (fun i => 0<v i)).card≤k) :
    3*((∑ i, v i)-v pivot)≤k*cap := by
  let s := Finset.univ.erase pivot
  have rem : (∑ i ∈ s, v i)+v pivot=∑ i, v i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ pivot)
  have tidy : (∑ i ∈ s.filter (fun i => 0<v i), v i)=∑ i ∈ s, v i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split <;> omega
  calc
    _ = ∑ i ∈ s.filter (fun i => 0<v i), 3*v i := by
      rw [←Finset.mul_sum,tidy]; omega
    _ ≤ ∑ _i ∈ s.filter (fun i => 0<v i), cap := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨his,_⟩ := Finset.mem_filter.mp hi
      simpa only [min_eq_left (maximal i)] using credit i (Finset.ne_of_mem_erase his)
    _ ≤ k*cap := by simpa using Nat.mul_le_mul_right cap count


/-- The same-column credit bounds the gcd of all six transversal products.
The matching theorem locates each full prime power in a complementary block. -/
theorem common_transversal {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {B : ℕ} (bp : B≠0)
    (pair : ∀ i r j, i≠r → (Nat.gcd (crossGcd g i j) (crossGcd g r j))^3∣B) :
    (WholeSquareResidualMatching.common (WholeSquareResidualMatching.residual g))^3∣B := by
  let a := WholeSquareResidualMatching.residual g
  let M := WholeSquareResidualMatching.common a
  have mp : 0<M := WholeSquareResidualMatching.common_pos
    (WholeSquareResidualMatching.residual_pos hg prim)
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ mp.ne') bp).mp
  intro p
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · let n := M.factorization p
    by_cases hn : 0<n
    · have d : p^n∣M := (hp.pow_dvd_iff_le_factorization mp.ne').mpr le_rfl
      obtain ⟨i,j,h⟩ := (WholeSquareResidualMatching.prime_power_iff hp hn
        (WholeSquareResidualMatching.residual_rows hg hp)
        (WholeSquareResidualMatching.residual_cols hg hp)).mp d
      have others : ∀ i : Fin 3, ∃ r s : Fin 3, r≠i ∧ s≠i ∧ r≠s := by decide
      obtain ⟨r,s,ri,si,rs⟩ := others i
      obtain ⟨k,_,kj,_,_⟩ := others j
      have block := (WholeSquareResidualMatching.chart_dvd_iff a i j _).mp h
      have pay := (pow_dvd_pow_of_dvd (Nat.dvd_gcd (block r k ri kj) (block s k si kj)) 3).trans
        (pair r s k rs)
      rw [←pow_mul] at pay
      have credit := (hp.pow_dvd_iff_le_factorization bp).mp pay
      change 3*n≤_
      omega
    · change 3*n≤_
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

set_option maxHeartbeats 0 in
/-- If a raw row (column) vanishes, a primitive array has another row
(column) of unit crossings. Otherwise its crossing mask is the raw
translation zero mask, a union of disjoint complete rectangles. -/
theorem support_five : ∀ a : Fin 3 → Fin 3 → Bool,
    (∀ i, ∃ j, a i j=false) → (∀ j, ∃ i, a i j=false) →
    ((∃ i, ∀ j, a i j=false) ∨ (∃ j, ∀ i, a i j=false) ∨
      ∀ i r j k, a i j=true → a i k=true → a r j=true → a r k=true) →
    (Finset.univ.filter (fun ij : Fin 3 × Fin 3 => a ij.1 ij.2=true)).card≤5 := by
  decide +kernel


#print axioms support_five
#print axioms common_transversal
#print axioms reciprocal_ordinate
#print axioms distinct_parameters
#print axioms same_numerator_disk
#print axioms mixed_slopes
#print axioms repeated_budget
#print axioms two_cell_credit

#print axioms median_product
#print axioms cube_lcm_dvd
#print axioms reciprocal_chart
#print axioms reciprocal_branch
#print axioms numerator_depth
#print axioms denominator_depth
#print axioms flip_branch
#print axioms pair_credit
#print axioms cross_credit
#print axioms repeated_max
#print axioms cubes_seven
#print axioms good_seven
end OMA.SemiMagicCubes.WholeSquareSexticBranchRank

