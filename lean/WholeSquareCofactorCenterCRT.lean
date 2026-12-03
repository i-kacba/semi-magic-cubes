import WholeSquareCofactorStepPhase
import WholeSquareQuarticCofactor
import SparseGapCompletion
import WholeSquareOrdinaryTransversals

/-! The congruences from different phase centers force the CRT
representative outside the physical root range on a fully covered grid. -/
namespace OMA.SemiMagicCubes.WholeSquareCofactorCenterCRT

open ResearchClaims WholeSquareDoubleLineCofactorAspect WholeSquareTwoAgreementResidual
open WholeSquareOrdinaryTransversals (ordinary cubes_same pair_factor)
open scoped BigOperators

abbrev Cell := Fin 3 × Fin 3

def total (g : Grid ℤ) := ∑ i, ∑ j, g i j

def centered (g : Grid ℤ) (x : ℤ) := total g - 3*x

private theorem root_le {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) : g i j≤g 2 2 :=
  ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))

theorem total_gt_three_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    3*g 2 2 < total g := by
  have tr (σ : Equiv.Perm (Fin 3)) : g 2 2 < ordinary g σ := by
    have hp : 0 < ordinary g σ :=
      add_pos (add_pos (hg.2.1 0 (σ 0)) (hg.2.1 1 (σ 1))) (hg.2.1 2 (σ 2))
    have h := cubes_same hg σ
    have e : (ordinary g σ)^3-ordinary (fun i j => g i j^3) σ =
        3*(g 0 (σ 0)+g 1 (σ 1))*(g 1 (σ 1)+g 2 (σ 2))*(g 2 (σ 2)+g 0 (σ 0)) :=
      pair_factor _ _ _
    have ep : 0 < 3*(g 0 (σ 0)+g 1 (σ 1))*(g 1 (σ 1)+g 2 (σ 2))*(g 2 (σ 2)+g 0 (σ 0)) :=
      mul_pos (mul_pos (mul_pos (by decide) (add_pos (hg.2.1 0 _) (hg.2.1 1 _)))
        (add_pos (hg.2.1 1 _) (hg.2.1 2 _))) (add_pos (hg.2.1 2 _) (hg.2.1 0 _))
    apply lt_of_pow_lt_pow_left₀ 3 hp.le
    linarith only [e,h,ep,pow_pos (hg.2.1 0 0) 3,pow_pos (hg.2.1 1 1) 3]
  let a : Equiv.Perm (Fin 3) := Equiv.refl _
  let b : Equiv.Perm (Fin 3) := Equiv.addRight 1
  let c : Equiv.Perm (Fin 3) := Equiv.addRight 2
  have e : total g=ordinary g a+ordinary g b+ordinary g c := by
    unfold total
    simp only [Fin.sum_univ_three]
    change (g 0 0+g 0 1+g 0 2)+(g 1 0+g 1 1+g 1 2)+(g 2 0+g 2 1+g 2 2)=
      (g 0 0+g 1 1+g 2 2)+(g 0 1+g 1 2+g 2 0)+(g 0 2+g 1 0+g 2 1)
    ring
  linarith only [e,tr a,tr b,tr c]

theorem total_le_nine_height {g : Grid ℤ} (hg : SortedRootGrid g) :
    total g ≤ 9*g 2 2 := by
  calc
    total g ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, g 2 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => root_le hg i j
    _ = _ := by simp; ring

theorem three_dvd_total {g : Grid ℤ} (hg : SortedRootGrid g) : (3:ℤ) ∣ total g := by
  let f : Grid (ZMod 3) := fun i j => g i j
  have cube : ∀ z : ZMod 3, z^3=z := by decide +kernel
  have add (i j : Fin 3) : f i j + f 0 0 = f i 0 + f 0 j := by
    simpa only [f,Int.cast_add,Int.cast_pow,cube] using
      congrArg (Int.cast : ℤ → ZMod 3) (hg.2.2.2.2 i j)
  have e (i j : Fin 3) : f i j = f i 0 + f 0 j - f 0 0 := eq_sub_of_add_eq (add i j)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  simp only [total,Fin.sum_univ_three,Int.cast_add]
  change (f 0 0+f 0 1+f 0 2)+(f 1 0+f 1 1+f 1 2)+(f 2 0+f 2 1+f 2 2)=0
  rw [e 1 1,e 1 2,e 2 1,e 2 2]
  calc
    _ = 3*(f 0 1+f 0 2+f 1 0+f 2 0-f 0 0) := by ring
    _ = 0 := by rw [show (3:ZMod 3)=0 by decide,zero_mul]

/-- The canonical CRT representative has identically zero centered form. -/
theorem zero_representative {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ r : ℤ, total g=3*r ∧ g 2 2<r ∧ r≤3*g 2 2 := by
  obtain ⟨r,h⟩ := three_dvd_total hg
  exact ⟨r,h,by linarith only [h,total_gt_three_height hg],
    by linarith only [h,total_le_nine_height hg]⟩

theorem centered_bounds {g : Grid ℤ} (hg : SortedRootGrid g) {x : ℤ}
    (xp : 0≤x) (upper : x≤g 2 2) : 0<centered g x ∧ centered g x≤9*g 2 2 := by
  unfold centered
  constructor
  · linarith only [total_gt_three_height hg,upper]
  · linarith only [total_le_nine_height hg,xp]

def modulus (T : Finset ℕ) (s : ℕ → ℕ) : ℤ := ∏ p ∈ T, (p:ℤ)^(2*s p)

theorem modulus_dvd_centered (g : Grid ℤ) (T : Finset ℕ) (s : ℕ → ℕ) (c : ℕ → Cell)
    (prim : ∀ p ∈ T, p.Prime)
    (localCenter : ∀ p ∈ T, (p:ℤ)^(2*s p) ∣ centered g (g (c p).1 (c p).2))
    {x : ℤ} (congruent : ∀ p ∈ T, (p:ℤ)^(2*s p) ∣ x-g (c p).1 (c p).2) :
    modulus T s ∣ centered g x := by
  apply DeterminantCredit.combine_primes _ prim
  intro p pm
  have eq : centered g x=centered g (g (c p).1 (c p).2)-3*(x-g (c p).1 (c p).2) := by
    unfold centered
    ring
  rw [eq]
  exact dvd_sub (localCenter p pm) ((congruent p pm).mul_left 3)

/-- At primes away from three, the center congruences define exactly
the affine lattice obtained from the global sum. -/
theorem crt_classes (g : Grid ℤ) (T : Finset ℕ) (s : ℕ → ℕ) (c : ℕ → Cell)
    (primes : ∀ p ∈ T, p.Prime) (away : ∀ p ∈ T, p≠3)
    (localCenter : ∀ p ∈ T, (p:ℤ)^(2*s p) ∣ centered g (g (c p).1 (c p).2))
    (x : ℤ) :
    (∀ p ∈ T, (p:ℤ)^(2*s p) ∣ x-g (c p).1 (c p).2) ↔
      ∃ k : ℤ, total g-3*x=modulus T s*k := by
  change _ ↔ modulus T s ∣ centered g x
  refine ⟨modulus_dvd_centered g T s c primes localCenter,?_⟩
  intro d p pm
  have one : (p:ℤ)^(2*s p) ∣ modulus T s := Finset.dvd_prod_of_mem _ pm
  have both := dvd_sub (localCenter p pm) (one.trans d)
  have e : centered g (g (c p).1 (c p).2)-centered g x=3*(x-g (c p).1 (c p).2) := by
    unfold centered
    ring
  rw [e] at both
  have nd : ¬ (p:ℤ)∣3 := by
    intro h
    have hnat : p∣3 := Int.natCast_dvd_natCast.mp (by simpa using h)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hnat with h1 | h3
    · exact (primes p pm).ne_one h1
    · exact away p pm h3
  have cop : IsCoprime ((p:ℤ)^(2*s p)) 3 :=
    ((Nat.prime_iff_prime_int.mp (primes p pm)).coprime_iff_not_dvd.mpr nd).pow_left
  exact cop.dvd_of_dvd_mul_left both

/-- On a full grid the representative is the integer L/3, and every
other representative differs from it by a multiple of the entire modulus. -/
theorem full_crt_lattice {g : Grid ℤ} (hg : SortedRootGrid g)
    (T : Finset ℕ) (s : ℕ → ℕ) (c : ℕ → Cell)
    (primes : ∀ p ∈ T, p.Prime) (away : ∀ p ∈ T, p≠3)
    (localCenter : ∀ p ∈ T, (p:ℤ)^(2*s p) ∣ centered g (g (c p).1 (c p).2)) :
    ∃ r : ℤ, total g=3*r ∧ g 2 2<r ∧ r≤3*g 2 2 ∧
      ∀ x : ℤ, (∀ p ∈ T, (p:ℤ)^(2*s p) ∣ x-g (c p).1 (c p).2) ↔ modulus T s ∣ x-r := by
  obtain ⟨r,hr,lo,hi⟩ := zero_representative hg
  have rep := (crt_classes g T s c primes away localCenter r).mpr
    ⟨0,by rw [hr,sub_self,mul_zero]⟩
  refine ⟨r,hr,lo,hi,fun x => ⟨?_,?_⟩⟩
  · intro hx
    apply DeterminantCredit.combine_primes _ primes
    intro p pm
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (hx p pm) (rep p pm)
  · intro hx p pm
    have d : (p:ℤ)^(2*s p) ∣ modulus T s := Finset.dvd_prod_of_mem _ pm
    simpa only [sub_add_sub_cancel] using dvd_add (d.trans hx) (rep p pm)

/-- A CRT representative in the root range gives a linear bound on the
product of all the center congruence moduli. -/
theorem modulus_le_of_representative {g : Grid ℤ} (hg : SortedRootGrid g)
    (T : Finset ℕ) (s : ℕ → ℕ) (c : ℕ → Cell) (prim : ∀ p ∈ T, p.Prime)
    (localCenter : ∀ p ∈ T, (p:ℤ)^(2*s p) ∣ centered g (g (c p).1 (c p).2))
    {x : ℤ} (xp : 0≤x) (upper : x≤g 2 2)
    (congruent : ∀ p ∈ T, (p:ℤ)^(2*s p) ∣ x-g (c p).1 (c p).2) :
    modulus T s≤9*g 2 2 := by
  have d := modulus_dvd_centered g T s c prim localCenter congruent
  exact (Int.le_of_dvd (centered_bounds hg xp upper).1 d).trans (centered_bounds hg xp upper).2

theorem small_representative_cutoff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) (T : Finset ℕ) (s : ℕ → ℕ) (c : ℕ → Cell)
    (primes : ∀ p ∈ T, p.Prime)
    (localCenter : ∀ p ∈ T, (p:ℤ)^(2*s p) ∣ centered g (g (c p).1 (c p).2))
    (covered : afterInert g S ∣ (modulus T s)^3) {A x : ℤ} (small : |x|≤A*g 2 2)
    (nonzero : centered g x≠0)
    (congruent : ∀ p ∈ T, (p:ℤ)^(2*s p) ∣ x-g (c p).1 (c p).2) :
    4*g 2 2<(9+3*A)^3 := by
  have d := modulus_dvd_centered g T s c primes localCenter congruent
  have e : modulus T s ∣ |centered g x| := by simpa only [dvd_abs] using d
  have l := Int.le_of_dvd (abs_pos.mpr nonzero) e
  have m : |centered g x|≤(9+3*A)*g 2 2 := by
    have h := abs_le.mp small
    unfold centered
    exact abs_le.mpr ⟨by linarith only [h.2,total_gt_three_height hg,hg.2.1 2 2],
      by linarith only [h.1,total_le_nine_height hg]⟩
  have mp : 0 < modulus T s := Finset.prod_pos fun p pm =>
    pow_pos (by exact_mod_cast (primes p pm).pos) _
  apply WholeSquareQuarticCofactor.cubic_cutoff hg prim hs
  calc
    _ ≤ (modulus T s)^3 := Int.le_of_dvd (pow_pos mp 3) covered
    _ ≤ ((9+3*A)*g 2 2)^3 := pow_le_pow_left₀ mp.le (l.trans m) 3
    _ = _ := by ring

/-- Grouping by designated centers keeps one height factor per used
center, with no bound from the product which removes that dependence. -/
theorem modulus_le_center_product {g : Grid ℤ} (hg : SortedRootGrid g)
    (T : Finset ℕ) (s : ℕ → ℕ) (c : ℕ → Cell) (prim : ∀ p ∈ T, p.Prime)
    (localCenter : ∀ p ∈ T, (p:ℤ)^(2*s p) ∣ centered g (g (c p).1 (c p).2)) :
    modulus T s ≤ (9*g 2 2)^(T.image c).card := by
  let f (z : Cell) := centered g (g z.1 z.2)
  have bounds (z : Cell) := centered_bounds hg (hg.2.1 z.1 z.2).le (root_le hg z.1 z.2)
  have d : modulus T s ∣ ∏ z ∈ T.image c, f z := by
    apply DeterminantCredit.combine_primes _ prim
    intro p pm
    exact (localCenter p pm).trans (Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem c pm))
  calc
    _ ≤ ∏ z ∈ T.image c, f z := Int.le_of_dvd (Finset.prod_pos fun z _ => (bounds z).1) d
    _ ≤ ∏ _ ∈ T.image c, 9*g 2 2 :=
      Finset.prod_le_prod (fun z _ => (bounds z).1.le) (fun z _ => (bounds z).2)
    _ = _ := Finset.prod_const _

/-- If the selected packets contain every prime power of the after-inert
factor, their product of squared local moduli supplies the cubic carrier. -/
theorem covers_from_depth {g : Grid ℤ} (hg : SortedRootGrid g)
    (S T : Finset ℕ) (s : ℕ → ℕ)
    (cover : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ afterInert g S → p∈T ∧
      padicValInt p (afterInert g S) ≤ 6*s p) :
    afterInert g S ∣ (modulus T s)^3 := by
  let E := afterInert g S
  apply Int.natAbs_dvd_natAbs.mp
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p n hp h
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hn : n=0
  · simp [hn]
  have d : (p:ℤ)^n∣E := Int.natAbs_dvd_natAbs.mp (by simpa using h)
  obtain ⟨mem,depth⟩ := cover p hp ((dvd_pow_self _ hn).trans d)
  have bound := (((padicValInt_dvd_iff _ _).mp d).resolve_left (WholeSquareUncreditedGap.Q_pos hg S).ne').trans depth
  have dv : (p:ℤ)^(2*s p)∣modulus T s := Finset.dvd_prod_of_mem _ mem
  have dc := pow_dvd_pow_of_dvd dv 3
  rw [←pow_mul,show (2*s p)*3=6*s p by omega] at dc
  simpa using Int.natAbs_dvd_natAbs.mpr ((pow_dvd_pow _ bound).trans dc)

/-- Complete split collisions with two unit determinants survive every
eligible extraction defining the actual after-inert factor. -/
theorem full_depth_survives {g : Grid ℤ} (hg : SortedRootGrid g) {S : Finset ℕ}
    (hs : Eligible g S) {p : ℕ} [Fact p.Prime] (split : p%3=1)
    (row : ∀ i, (p:ℤ) ∣ SixGaps.gap g i)
    (col : ∀ j, (p:ℤ) ∣ SixGaps.gap (SixGaps.transpose g) j)
    (dk : ¬ (p:ℤ) ∣ WholeSquareMixedMinor.minor g)
    (dd : ¬ (p:ℤ) ∣ (Matrix.of g).det) :
    padicValInt p (afterInert g S)=padicValInt p (SixGaps.gapProduct g) := by
  have out : p∉S := by
    intro hp
    rcases (hs p hp).2.2 with ⟨i,_,h,_⟩ | ⟨j,_,h,_⟩
    · exact h 0 (col 0)
    · exact h 0 (row 0)
  rw [WholeSquareUncreditedGap.Q_depth_axes hg hs (by omega : p%3≠2) out,
    padicValInt.eq_zero_of_not_dvd dd,padicValInt.eq_zero_of_not_dvd dk,
    ResidualGapProduct.val_gapProduct hg]
  simp only [Nat.sub_zero]

/-- Full coverage excludes every CRT representative in the physical
range, even one that is not itself a root of the grid. -/
theorem no_physical_representative {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) (T : Finset ℕ) (s : ℕ → ℕ) (c : ℕ → Cell)
    (primes : ∀ p ∈ T, p.Prime)
    (localCenter : ∀ p ∈ T, (p:ℤ)^(2*s p) ∣ centered g (g (c p).1 (c p).2))
    (covered : afterInert g S ∣ (modulus T s)^3) :
    ¬ ∃ x : ℤ, 0≤x ∧ x≤g 2 2 ∧ ∀ p ∈ T, (p:ℤ)^(2*s p) ∣ x-g (c p).1 (c p).2 := by
  rintro ⟨x,xp,hx,congruent⟩
  have mp : 0 < modulus T s := Finset.prod_pos fun p pm =>
    pow_pos (by exact_mod_cast (primes p pm).pos) _
  have m := modulus_le_of_representative hg T s c primes localCenter xp hx congruent
  have h : afterInert g S ≤ 729*(g 2 2)^3 := calc
    _ ≤ (modulus T s)^3 := Int.le_of_dvd (pow_pos mp 3) covered
    _ ≤ (9*g 2 2)^3 := pow_le_pow_left₀ mp.le m 3
    _ = _ := by ring
  have small := WholeSquareQuarticCofactor.cubic_cutoff hg prim hs h
  have z : g 2 2 ≤ 182 := by omega
  have gap := (SparseGapCompletion.axial_gap_ge hg 2 0 2 (by decide)).1
  have hz : (g 2 2)^3≤(182:ℤ)^3 := pow_le_pow_left₀ (hg.2.1 2 2).le z 3
  have htop : (0:ℤ)<g 2 0^3 := pow_pos (hg.2.1 2 0) 3
  omega

theorem no_common_center {g : Grid ℤ} (hg : SortedRootGrid g) (prim : PrimitiveRoots.Primitive g)
    {S : Finset ℕ} (hs : Eligible g S) (T : Finset ℕ) (s : ℕ → ℕ)
    (c : ℕ → Cell) (primes : ∀ p ∈ T, p.Prime)
    (localCenter : ∀ p ∈ T, (p:ℤ)^(2*s p) ∣ centered g (g (c p).1 (c p).2))
    (covered : afterInert g S ∣ (modulus T s)^3) :
    ¬ ∃ d : Cell, ∀ p ∈ T, c p=d := by
  rintro ⟨d,h⟩
  apply no_physical_representative hg prim hs T s c primes localCenter covered
  refine ⟨g d.1 d.2,(hg.2.1 _ _).le,?_,?_⟩
  · exact root_le hg d.1 d.2
  · intro p pm
    rw [h p pm,sub_self]
    exact dvd_zero _

/-- On every full grid, either an after-inert prime power escapes the
selected packets or the selected centers vary. -/
theorem missing_depth_or_multiple_centers {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {S : Finset ℕ} (hs : Eligible g S)
    (T : Finset ℕ) (s : ℕ → ℕ) (c : ℕ → Cell) (primes : ∀ p ∈ T, p.Prime)
    (localCenter : ∀ p ∈ T, (p:ℤ)^(2*s p) ∣ centered g (g (c p).1 (c p).2)) :
    (∃ p : ℕ, p.Prime ∧ (p:ℤ) ∣ afterInert g S ∧
      (p∉T ∨ 6*s p < padicValInt p (afterInert g S))) ∨
      ∃ p ∈ T, ∃ q ∈ T, c p≠c q := by
  classical
  by_cases cover : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ afterInert g S →
      p∈T ∧ padicValInt p (afterInert g S) ≤ 6*s p
  · right
    have no := no_common_center hg prim hs T s c primes localCenter
      (covers_from_depth hg S T s cover)
    by_contra! same
    apply no
    by_cases ne : T.Nonempty
    · obtain ⟨p,hp⟩ := ne
      exact ⟨c p,fun q hq => same q hq p hp⟩
    · exact ⟨(0,0),fun p hp => (ne ⟨p,hp⟩).elim⟩
  · left
    by_contra! same
    apply cover
    intro p hp dp
    exact same p hp dp

#print axioms total_gt_three_height
#print axioms total_le_nine_height
#print axioms three_dvd_total
#print axioms zero_representative
#print axioms centered_bounds
#print axioms modulus_dvd_centered
#print axioms crt_classes
#print axioms full_crt_lattice
#print axioms modulus_le_of_representative
#print axioms small_representative_cutoff
#print axioms modulus_le_center_product
#print axioms covers_from_depth
#print axioms full_depth_survives
#print axioms no_physical_representative
#print axioms no_common_center
#print axioms missing_depth_or_multiple_centers

end OMA.SemiMagicCubes.WholeSquareCofactorCenterCRT
