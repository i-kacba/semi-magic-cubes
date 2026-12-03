import WholeSquareBiaxialDescentCubic

/-! Exact denominator support and Fermat residue obstructions for the integral
marked-point system. All models in this module have cube-free right side. -/
namespace OMA.SemiMagicCubes.WholeSquareIntegralTwist

open ResearchClaims WholeSquareBiaxialDescent ThreeRationalTranslates

structure Models (g : Grid ℤ) where
  d : Axis → ℕ
  m : Axis → ℕ
  dp : ∀ s, 0 < d s
  mp : ∀ s, 0 < m s
  free : ∀ s, CubeFree (d s)
  gap : ∀ s, axisGap g s=(d s:ℤ)*(m s:ℤ)^3

def Q {g : Grid ℤ} (M : Models g) : ℕ := ∏ s, jointDen g s (M.m s)

theorem product_factors {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (M : Models g) : Q M ∣ ∏ s, M.m s ∧ (∏ s, M.m s)^3 ∣ (Q M)^4 := by
  let q (s : Axis) := jointDen g s (M.m s)
  let c (s : Axis) := M.m s/q s
  have fact (s) : c s*q s=M.m s := Nat.div_mul_cancel (jointDen_dvd g s _)
  have cp (s) : 0<c s := Nat.pos_of_mul_pos_right (show 0<c s*q s by rw [fact]; exact M.mp s)
  have cq : (∏ s, c s)^3 ∣ Q M := by
    exact_mod_cast opposite_product hg prim c cp (fun s i j h => recovered_scale_dvd g s (M.mp s) i j h)
      M.d M.m M.mp M.dp M.free M.gap
  have eq : (∏ s, M.m s)=(∏ s, c s)*Q M := by
    simp_rw [←fact]
    exact Finset.prod_mul_distrib
  rw [eq,mul_pow,show Q M^4=Q M*(Q M)^3 by ring]
  exact ⟨dvd_mul_left _ _,mul_dvd_mul_right cq _⟩

private theorem prime_cube {p m d : ℕ} (hp : p.Prime) (df : CubeFree d) :
    p^3 ∣ d*m^3 ↔ p ∣ m := by
  constructor
  · intro dv
    by_contra no
    have cp : Nat.Coprime (p^3) (m^3) := (hp.coprime_iff_not_dvd.mpr no).pow _ _
    exact df p hp.one_lt (cp.dvd_of_dvd_mul_right dv)
  · intro pm
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd pm 3) _

/-- A prime enters the combined denominators exactly when its cube divides a
gap. This is stronger than deciding integrality on one twist in isolation. -/
theorem denominator_prime_iff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (M : Models g) {p : ℕ} (hp : p.Prime) :
    p ∣ Q M ↔ ∃ s, (p:ℤ)^3 ∣ axisGap g s := by
  have pp := Nat.prime_iff.mp hp
  obtain ⟨dq,dm⟩ := product_factors hg prim M
  constructor
  · intro h
    obtain ⟨s,_,ps⟩ := (pp.dvd_finsetProd_iff (S:=Finset.univ) M.m).mp (h.trans dq)
    refine ⟨s,?_⟩
    rw [M.gap]
    exact_mod_cast (prime_cube hp (M.free s)).2 ps
  · rintro ⟨s,h⟩
    rw [M.gap] at h
    have ms := (prime_cube (m:=M.m s) hp (M.free s)).1 (by exact_mod_cast h)
    have pd := ms.trans (Finset.dvd_prod_of_mem (M.m) (Finset.mem_univ s))
    exact hp.dvd_of_dvd_pow ((dvd_pow pd (by decide : 3≠0)).trans dm)

theorem integral_iff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (M : Models g) : Q M=1 ↔ ∀ s, M.m s=1 := by
  obtain ⟨dq,dm⟩ := product_factors hg prim M
  constructor
  · intro h s
    by_contra no
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd no
    have pp := pd.trans (Finset.dvd_prod_of_mem (M.m) (Finset.mem_univ s))
    have impossible := hp.dvd_of_dvd_pow ((dvd_pow pp (by decide : 3≠0)).trans dm)
    rw [h] at impossible
    exact hp.not_dvd_one impossible
  · intro h
    simpa [h,Nat.dvd_one] using dq

theorem integral_actual_gaps {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (M : Models g) : Q M=1 ↔ ∀ s, CubeFree (axisGap g s).natAbs := by
  rw [integral_iff hg prim M]
  have val (s) : (axisGap g s).natAbs=M.d s*(M.m s)^3 := by
    rw [M.gap,←Nat.cast_pow,←Nat.cast_mul,Int.natAbs_natCast]
  constructor
  · intro hm s; simpa [val s,hm] using M.free s
  · intro free s
    by_contra no
    have gt : 1<M.m s := by have := M.mp s; omega
    exact free s (M.m s) gt ((val s) ▸ dvd_mul_left _ _)

/-- Every surviving cell of an eight-cube grid lies on a full two-by-three
strip. Exactly two of the six three-point strips avoid the omitted cell. -/
theorem eight_roles (k l : Fin 3) :
    (Finset.univ.filter (fun s : Axis => ¬onStrip s k l)).card=2 ∧
      ∀ i j, (i,j)≠(k,l) → ∃ s, onStrip s i j ∧ ¬onStrip s k l := by
  revert k l; decide

/-- Each of the four moduli excludes a sum of two nonzero cubes equal to a
third nonzero cube. The ramified prime uses modulus nine. -/
def Fermat (n : ℕ) : Prop :=
  ∀ x y z : ZMod n, x^3+y^3=z^3 → x^3=0 ∨ y^3=0 ∨ z^3=0

theorem small_fermat : Fermat 2 ∧ Fermat 9 ∧ Fermat 7 ∧ Fermat 13 := by
  unfold Fermat
  decide +kernel

/-- For these primes a divisible corner makes at least one of the other
three roots divisible. -/
theorem rectangle_hit {p n : ℕ} (hp : p.Prime) (pn : p ∣ n) (np : n ∣ p^3) (F : Fermat n)
    {a b c d : ℤ} (rect : a^3+d^3=b^3+c^3) (ah : (p:ℤ) ∣ a) :
    (p:ℤ) ∣ b ∨ (p:ℤ) ∣ c ∨ (p:ℤ) ∣ d := by
  have a3 : (n:ℤ) ∣ a^3 := (by exact_mod_cast np : (n:ℤ) ∣ (p:ℤ)^3).trans
    (pow_dvd_pow_of_dvd ah 3)
  have az := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 a3
  have e := congrArg (Int.cast : ℤ → ZMod n) rect
  push_cast at e az
  rw [az,zero_add] at e
  have hit {t : ℤ} (h : (t:ZMod n)^3=0) : (p:ℤ) ∣ t := by
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
    apply (by exact_mod_cast pn : (p:ℤ) ∣ n).trans
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
    simpa using h
  rcases F _ _ _ e.symm with hb | hc | hd
  · exact Or.inl (hit hb)
  · exact Or.inr (.inl (hit hc))
  · exact Or.inr (.inr (hit hd))

/-- The arithmetic witness uses only six integral roots. Place the divisible
root at a corner of a two-by-three strip, permuting its rows and columns. -/
theorem strip_hit {p n : ℕ} (hp : p.Prime) (pn : p ∣ n) (np : n ∣ p^3) (F : Fermat n)
    {a b c d e f : ℤ} (r₁ : a^3+e^3=b^3+d^3) (r₂ : a^3+f^3=c^3+d^3)
    (ah : (p:ℤ) ∣ a) :
    (p:ℤ) ∣ b ∨ (p:ℤ) ∣ c ∨ (p:ℤ) ∣ d ∨ ((p:ℤ) ∣ e ∧ (p:ℤ) ∣ f) := by
  have e := rectangle_hit hp pn np F r₁ ah
  have f := rectangle_hit hp pn np F r₂ ah
  tauto

private theorem pair_for : ∀ a b : Fin 3, a≠b →
    ∃ r, indexPair r=(a,b) ∨ indexPair r=(b,a) := by decide

private theorem from_pair {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    {i k j : Fin 3} (ik : i≠k) (a : (p:ℤ) ∣ g i j) (b : (p:ℤ) ∣ g k j) :
    ∃ r, (p:ℤ)^3 ∣ SixGaps.gap g r := by
  obtain ⟨r,ir|ir⟩ := pair_for i k ik
  · refine ⟨r,?_⟩
    have eq : SixGaps.gap g r=g k j^3-g i j^3 := by
      unfold SixGaps.gap; rw [ir]; dsimp; linarith only [AxialSearch.rectangle hg i k 0 j]
    rw [eq]
    exact dvd_sub (pow_dvd_pow_of_dvd b 3) (pow_dvd_pow_of_dvd a 3)
  · refine ⟨r,?_⟩
    have eq : SixGaps.gap g r=g i j^3-g k j^3 := by
      unfold SixGaps.gap; rw [ir]; dsimp; linarith only [AxialSearch.rectangle hg i k 0 j]
    rw [eq]
    exact dvd_sub (pow_dvd_pow_of_dvd a 3) (pow_dvd_pow_of_dvd b 3)

theorem forced_denominator {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (M : Models g) {p n : ℕ} (hp : p.Prime) (pn : p ∣ n) (np : n ∣ p^3) (F : Fermat n)
    {i j : Fin 3} (hit : (p:ℤ) ∣ g i j) : p ∣ Q M := by
  obtain ⟨k,ki⟩ := exists_ne i
  have other : ∀ j : Fin 3, ∃ l t, j≠l ∧ j≠t ∧ l≠t := by decide
  obtain ⟨l,t,jl,jt,lt⟩ := other j
  apply (denominator_prime_iff hg prim M hp).2
  have row {u v w : Fin 3} (vw : v≠w) (a : (p:ℤ) ∣ g u v) (b : (p:ℤ) ∣ g u w) :
      ∃ s, (p:ℤ)^3 ∣ axisGap g s := by
    obtain ⟨r,hr⟩ := from_pair (g:=SixGaps.transpose g) (AxialSearch.transpose_grid hg) vw a b
    exact ⟨.inr r,hr⟩
  rcases strip_hit hp pn np F (b:=g i l) (c:=g i t) (d:=g k j) (e:=g k l) (f:=g k t)
    (by linarith only [AxialSearch.rectangle hg i k j l])
    (by linarith only [AxialSearch.rectangle hg i k j t])
    hit with a | b | c | ⟨e,f⟩
  · exact row jl hit a
  · exact row jt hit b
  · obtain ⟨r,hr⟩ := from_pair hg ki.symm hit c
    exact ⟨.inl r,hr⟩
  · exact row lt e f

theorem four_primes {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    (M : Models g) {i j : Fin 3} :
    (∀ p ∈ ({2,3,7,13} : Finset ℕ), (p:ℤ) ∣ g i j → p ∣ Q M) := by
  intro p h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact forced_denominator hg prim M (by decide) (by decide) (by decide) small_fermat.1
  · exact forced_denominator hg prim M (by decide) (by decide) (by decide) small_fermat.2.1
  · exact forced_denominator hg prim M (by decide) (by decide) (by decide) small_fermat.2.2.1
  · exact forced_denominator hg prim M (by decide) (by decide) (by decide) small_fermat.2.2.2

#print axioms product_factors
#print axioms denominator_prime_iff
#print axioms integral_iff
#print axioms integral_actual_gaps
#print axioms eight_roles
#print axioms small_fermat
#print axioms rectangle_hit
#print axioms strip_hit
#print axioms forced_denominator
#print axioms four_primes

end OMA.SemiMagicCubes.WholeSquareIntegralTwist
