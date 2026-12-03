import WholeSquareSpectralOneDirectionSupport
import WholeSquareBalancedTrace

/-! Bounded directions and bounded residual prime supports on full grids. -/
namespace OMA.SemiMagicCubes.WholeSquareSpectralEscape

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareSpectralOneDirection
open WholeSquareSpectralOneDirectionSupport
open WholeSquareSpectralNorm (SpectralFiniteness)
open WholeSquareCanonicalFibres (FibreFinite)
open WholeSquareProjectiveUniform (ShiftFiniteness)
open WholeSquareCyclicGrowth (a b c x y z comparisons cube_balance)

def available (g : Grid ℤ) (e : Bool) : Prop :=
  Function.Injective (cubes (roots g e))

def slope (g : Grid ℤ) (e : Bool) : ℚ :=
  let A := cubes (roots g e)
  (A 2-A 0)/(A 1-A 0)

def direction (r : ℚ) : Triple := ![0,1,r]

def rationalHeight (r : ℚ) : ℕ := max r.num.natAbs r.den

def directionHeight (g : Grid ℤ) (e : Bool) : ℕ := rationalHeight (slope g e)

def remainingPrimes (g : Grid ℤ) (e : Bool) : Finset ℕ :=
  (commonNumerator g).primeFactors \ directionPrimes (direction (slope g e))

def primeHeight (g : Grid ℤ) (e : Bool) : ℕ := (remainingPrimes g e).sup id

def parityHeight (g : Grid ℤ) (e : Bool) : ℕ := max (directionHeight g e) (primeHeight g e)

noncomputable def escapeHeight (g : Grid ℤ) : ℕ := by
  classical
  exact if available g false then
    if available g true then min (parityHeight g false) (parityHeight g true)
    else parityHeight g false
  else parityHeight g true

private theorem injective_triple {u v w : ℚ} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    Function.Injective (![u,v,w] : Triple) := by
  intro i j eq
  fin_cases i <;> fin_cases j <;> dsimp at eq ⊢ <;>
    first | rfl | exact (uv eq).elim | exact (uv eq.symm).elim |
      exact (uw eq).elim | exact (uw eq.symm).elim | exact (vw eq).elim | exact (vw eq.symm).elim

theorem direction_injective {r : ℚ} (zero : r ≠ 0) (one : r ≠ 1) :
    Function.Injective (direction r) :=
  injective_triple (by norm_num) zero.symm one.symm

theorem normalized_direction {g : Grid ℤ} {e : Bool} (live : available g e) :
    let A := cubes (roots g e)
    ∃ m R : ℚ, R ≠ 0 ∧ A=affine m R (direction (slope g e)) ∧
      slope g e ≠ 0 ∧ slope g e ≠ 1 := by
  dsimp only
  let A := cubes (roots g e)
  have f : Function.Injective A := live
  have R : A 1-A 0 ≠ 0 := sub_ne_zero.mpr (f.ne (by decide : (1:I)≠0))
  have Q : A 2-A 0 ≠ 0 := sub_ne_zero.mpr (f.ne (by decide : (2:I)≠0))
  have q1 : slope g e ≠ 1 := by
    intro eq
    have v : (A 2-A 0)/(A 1-A 0)=1 := eq
    have w := (div_eq_iff R).mp v
    exact f.ne (by decide : (2:I)≠1) (by linarith)
  refine ⟨A 0,A 1-A 0,R,?_,div_ne_zero Q R,q1⟩
  funext i
  fin_cases i <;> dsimp [affine,direction]
  · ring
  · ring
  · change A 2=A 0+(A 1-A 0)*((A 2-A 0)/(A 1-A 0))
    field_simp [R]
    ring

theorem available_odd {g : Grid ℤ} (hg : g ∈ candidates) : available g false ↔ x g ≠ y g := by
  obtain ⟨_,_,_,xb,yb,_,_,bz,_⟩ := comparisons hg.1
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  constructor
  · intro h eq
    exact (by decide : (0:I)≠1) (h (by simp [cubes,roots,odd,eq]))
  · intro ne
    have t : cubes (roots g false)=![(x g:ℚ)^3,(y g:ℚ)^3,(z g:ℚ)^3] := by
      funext i; fin_cases i <;> rfl
    unfold available
    rw [t]
    exact injective_triple (mono.injective.ne (by exact_mod_cast ne))
      (mono (by exact_mod_cast xb.trans bz)).ne
      (mono (by exact_mod_cast yb.trans bz)).ne

theorem available_even {g : Grid ℤ} (hg : g ∈ candidates) : available g true ↔ b g ≠ c g := by
  obtain ⟨_,ax,_,xb,_,xc,_,_,_⟩ := comparisons hg.1
  have mono := Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)
  constructor
  · intro h eq
    exact (by decide : (1:I)≠2) (h (by simp [cubes,roots,even,eq]))
  · intro ne
    have t : cubes (roots g true)=![(a g:ℚ)^3,(b g:ℚ)^3,(c g:ℚ)^3] := by
      funext i; fin_cases i <;> rfl
    unfold available
    rw [t]
    exact injective_triple (mono (by exact_mod_cast ax.trans xb)).ne
      (mono (by exact_mod_cast ax.trans xc)).ne (mono.injective.ne (by exact_mod_cast ne))

theorem either_available {g : Grid ℤ} (hg : g ∈ candidates) : available g false ∨ available g true := by
  rw [available_odd hg,available_even hg]
  by_contra! tied
  obtain ⟨xy,bc⟩ := tied
  obtain ⟨ap,ax,_,xb,_,_,_,bz,_⟩ := comparisons hg.1
  have pr : a g*b g*b g=x g*x g*z g := by
    have q := WholeSquareTieTorus.grid_prod g
    rw [← xy,← bc] at q
    exact_mod_cast q
  have cb := cube_balance hg.1
  rw [← xy,← bc] at cb
  exact WholeSquareBalancedTrace.no_double_tie
    ⟨ap,ax,le_rfl,xb,le_rfl,bz,pr,cb⟩

theorem escapeHeight_le_iff {g : Grid ℤ} (hg : g ∈ candidates) (N : ℕ) :
    escapeHeight g ≤ N ↔ ∃ e, available g e ∧ directionHeight g e ≤ N ∧ primeHeight g e ≤ N := by
  classical
  have h := either_available hg
  by_cases f : available g false <;> by_cases t : available g true
  · simp [escapeHeight,f,t,parityHeight,Bool.exists_bool]
  · simp [escapeHeight,f,t,parityHeight,Bool.exists_bool]
  · simp [escapeHeight,f,t,parityHeight,Bool.exists_bool]
  · exact (h.elim f t).elim

theorem odd_tie_height {g : Grid ℤ} (hg : g ∈ candidates) (tie : x g=y g) :
    escapeHeight g=parityHeight g true := by
  have f : ¬ available g false := fun h => (available_odd hg).mp h tie
  simp [escapeHeight,f]

theorem even_tie_height {g : Grid ℤ} (hg : g ∈ candidates) (tie : b g=c g) :
    escapeHeight g=parityHeight g false := by
  have t : ¬ available g true := fun h => (available_even hg).mp h tie
  simp [escapeHeight,(either_available hg).resolve_right t,t]

noncomputable def directionsBelow (H : ℕ) : Finset Triple := by
  classical
  let pairs := (Finset.Icc (-(H:ℤ)) (H:ℤ)).product (Finset.range (H+1))
  exact (((pairs.image fun s : ℤ × ℕ => (s.1 : ℚ)/(s.2 : ℚ)).filter
    (fun r => r ≠ 0 ∧ r ≠ 1)).image direction)

theorem direction_mem {r : ℚ} {H : ℕ} (h : rationalHeight r ≤ H) (zero : r ≠ 0)
    (one : r ≠ 1) : direction r ∈ directionsBelow H := by
  classical
  have hn : r.num.natAbs ≤ H := (le_max_left _ _).trans h
  have hd : r.den ≤ H := (le_max_right _ _).trans h
  unfold directionsBelow
  apply Finset.mem_image.mpr
  refine ⟨r, Finset.mem_filter.mpr ⟨?_,zero,one⟩, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨(r.num,r.den),Finset.mem_product.mpr ⟨?_,Finset.mem_range.mpr (by omega)⟩,r.num_div_den⟩
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

theorem directionsBelow_injective (H : ℕ) : ∀ β ∈ directionsBelow H, Function.Injective β := by
  classical
  intro β h
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
  exact direction_injective (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2

def primesBelow (P : ℕ) : Finset ℕ := (Finset.range (P+1)).filter Nat.Prime

theorem mem_primesBelow {p P : ℕ} : p ∈ primesBelow P ↔ p.Prime ∧ p ≤ P := by
  simp [primesBelow, and_comm]

def primorial (P : ℕ) : ℕ := ∏ p ∈ primesBelow P, p

theorem primorial_nonzero (P : ℕ) : primorial P ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => (mem_primesBelow.mp hp).1.ne_zero

private theorem common_nonzero {g : Grid ℤ} (hg : g ∈ candidates) : commonNumerator g ≠ 0 := by
  unfold commonNumerator
  have h := WholeSquareSpectralDenominator.physical_charts hg
  exact Nat.gcd_ne_zero_left (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr h.1.2.1.ne))

private theorem residual_prime_le {g : Grid ℤ} (hg : g ∈ candidates) {e : Bool} {P p : ℕ}
    (hp : primeHeight g e ≤ P) (prime : p.Prime) (pd : p ∣ commonNumerator g)
    (outside : p ∉ directionPrimes (direction (slope g e))) : p ≤ P := by
  have mem : p ∈ remainingPrimes g e :=
    Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,pd,common_nonzero hg⟩,outside⟩
  exact (Finset.le_sup (f := id) mem).trans hp

/-- Two separate thresholds give a finite box. The first prime set in the
one-direction theorem is enlarged by the direction primes so that only
the residual numerator support needs to be bounded on each grid. -/
theorem finite_box (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (cover : ∀ β : Triple, Function.Injective β → ∀ D : ℚ, D ≠ 0 → constantCover β D)
    (fibres : ∀ β : Triple, Function.Injective β → ∀ D : ℚ, D ≠ 0 → ∀ q,
      (∀ j, q ≠ β j) → (fixedFibre β D q).Finite) (H P : ℕ) :
    {g ∈ candidates | ∃ e, available g e ∧ directionHeight g e ≤ H ∧ primeHeight g e ≤ P}.Finite := by
  classical
  let B := directionsBelow H
  let S := allPrimes B (primesBelow P)
  have primes : ∀ p ∈ S, p.Prime :=
    prime_allPrimes (fun _ hp => (mem_primesBelow.mp hp).1)
  have inj := directionsBelow_injective H
  apply (finite_from_common_numerator G RF SF B S primes inj
    (fun β hβ D hD => cover β (inj β hβ) D (cubeMenu_nonzero (prime_allPrimes primes) hD))
    (fun β hβ D hD => fibres β (inj β hβ) D (cubeMenu_nonzero (prime_allPrimes primes) hD))).subset
  rintro g ⟨hg,e,live,hh,hp⟩
  obtain ⟨m,R,rn,eq,n0,n1⟩ := normalized_direction live
  have hb : direction (slope g e) ∈ B := direction_mem hh n0 n1
  refine ⟨hg,⟨e,_,m,R,hb,rn,eq⟩,?_⟩
  intro p prime pd
  by_cases dir : p ∈ directionPrimes (direction (slope g e))
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,hb,dir⟩)
  · exact Finset.mem_union_left _ (mem_primesBelow.mpr ⟨prime,residual_prime_le hg hp prime pd dir⟩)

theorem finite_iff_bounded (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (cover : ∀ β : Triple, Function.Injective β → ∀ D : ℚ, D ≠ 0 → constantCover β D)
    (fibres : ∀ β : Triple, Function.Injective β → ∀ D : ℚ, D ≠ 0 → ∀ q,
      (∀ j, q ≠ β j) → (fixedFibre β D q).Finite) {F : Set (Grid ℤ)} (sub : F ⊆ candidates) :
    F.Finite ↔ ∃ N : ℕ, ∀ g ∈ F, escapeHeight g ≤ N := by
  constructor
  · intro h
    obtain ⟨N,hn⟩ := (h.image escapeHeight).bddAbove
    exact ⟨N,fun g hg => hn ⟨g,hg,rfl⟩⟩
  · rintro ⟨N,hN⟩
    exact (finite_box G RF SF cover fibres N N).subset
      (fun g hg => ⟨sub hg,(escapeHeight_le_iff (sub hg) N).mp (hN g hg)⟩)

theorem infinite_iff_escape (G : SpectralFiniteness) (RF : FibreFinite) (SF : ShiftFiniteness)
    (cover : ∀ β : Triple, Function.Injective β → ∀ D : ℚ, D ≠ 0 → constantCover β D)
    (fibres : ∀ β : Triple, Function.Injective β → ∀ D : ℚ, D ≠ 0 → ∀ q,
      (∀ j, q ≠ β j) → (fixedFibre β D q).Finite) {F : Set (Grid ℤ)} (sub : F ⊆ candidates) :
    F.Infinite ↔ ∀ N : ℕ, ∃ g ∈ F, N < escapeHeight g := by
  rw [Set.Infinite,finite_iff_bounded G RF SF cover fibres sub]
  push Not
  rfl

def directionProduct (r : ℚ) : ℕ := r.num.natAbs*r.den*(r.num-(r.den : ℤ)).natAbs

private theorem numerator_sub_one (r : ℚ) : (r-1).num=r.num-(r.den : ℤ) := by
  have eq : ((r-1).num : ℚ)=(r.num : ℚ)-(r.den : ℚ) := by
    rw [← Rat.mul_den_eq_num (r-1), Rat.sub_ofNat_den, sub_mul, one_mul, Rat.mul_den_eq_num]
  exact_mod_cast eq

theorem directionProduct_nonzero {r : ℚ} (zero : r ≠ 0) (one : r ≠ 1) :
    directionProduct r ≠ 0 := by
  unfold directionProduct
  rw [← numerator_sub_one]
  exact mul_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr zero)) r.den_nz)
    (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (sub_ne_zero.mpr one)))

theorem direction_prime_divides {r : ℚ} {p : ℕ} (h : p ∈ directionPrimes (direction r)) :
    p ∣ directionProduct r := by
  obtain ⟨ij,_,hp⟩ := Finset.mem_biUnion.mp h
  have first : p ∈ (r.num.natAbs*r.den).primeFactors → p ∣ directionProduct r :=
    fun m => dvd_mul_of_dvd_left (Nat.mem_primeFactors.mp m).2.1 _
  have second : p ∈ ((r-1).num.natAbs*(r-1).den).primeFactors → p ∣ directionProduct r := by
    intro m
    have d := (Nat.mem_primeFactors.mp m).2.1
    rw [numerator_sub_one,Rat.sub_ofNat_den] at d
    exact d.trans ⟨r.num.natAbs,by unfold directionProduct; ring⟩
  have negprod (q : ℚ) : (-q).num.natAbs*(-q).den=q.num.natAbs*q.den := by simp
  have oneSub : 1-r=-(r-1) := by ring
  rcases ij with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> dsimp [direction] at hp
  · norm_num at hp
  · norm_num at hp
  · exact first (by simpa only [zero_sub,negprod] using hp)
  · norm_num at hp
  · norm_num at hp
  · exact second (by simpa only [oneSub,negprod] using hp)
  · exact first (by simpa only [sub_zero] using hp)
  · exact second hp
  · norm_num at hp

theorem directionProduct_le {r : ℚ} {H : ℕ} (height : rationalHeight r ≤ H) :
    directionProduct r ≤ 2*H^3 := by
  have a : r.num.natAbs ≤ H := (le_max_left _ _).trans height
  have b : r.den ≤ H := (le_max_right _ _).trans height
  have c : (r.num-(r.den : ℤ)).natAbs ≤ r.num.natAbs+r.den := by
    simpa [sub_eq_add_neg] using Int.natAbs_add_le r.num (-(r.den : ℤ))
  calc
    directionProduct r ≤ H*H*(H+H) :=
      Nat.mul_le_mul (Nat.mul_le_mul a b) (c.trans (Nat.add_le_add a b))
    _ = _ := by ring

private theorem representative_dvd {T : Finset ℕ} {n : ℕ}
    (sub : T ⊆ n.primeFactors) {D : ℚ} (hD : D ∈ cubeMenu T) :
    ∃ d : ℕ, D=(d:ℚ) ∧ 0 < d ∧ d ∣ n^2 := by
  obtain ⟨r,rfl⟩ := hD
  let d : ℕ := ∏ p ∈ T.attach, p.val ^ (r p).val
  have dp : 0 < d := Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun p _ =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (sub p.property)).ne_zero
  have d₂ : d ∣ ∏ p ∈ T.attach, p.val^2 := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p _
    exact pow_dvd_pow _ (by have lt := (r p).isLt; omega)
  have rad : (∏ p ∈ T, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd n)
  have power : (∏ p ∈ T.attach, p.val^2) = (∏ p ∈ T, p)^2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_attach T (fun p : ℕ => p^2)
  exact ⟨d,rfl,dp,d₂.trans (power.symm ▸ pow_dvd_pow_of_dvd rad 2)⟩

/-- The two thresholds give an explicit height for a positive cubic
representative of the axial product. -/
theorem bounded_cubic_representative {g : Grid ℤ} (hg : g ∈ candidates) {e : Bool}
    (live : available g e) {H P : ℕ} (hh : directionHeight g e ≤ H)
    (hp : primeHeight g e ≤ P) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (2*H^3*primorial P)^2 ∧
      ∃ t : ℚ, t ≠ 0 ∧ (SixGaps.gapProduct g : ℚ)=(d:ℚ)*t^3 := by
  obtain ⟨m,R,rn,eq,n0,n1⟩ := normalized_direction live
  let r := slope g e
  let T := primesBelow P ∪ directionPrimes (direction r)
  let n := directionProduct r*primorial P
  have n0' : n ≠ 0 := mul_ne_zero (directionProduct_nonzero n0 n1) (primorial_nonzero _)
  have digit (p : ℕ) (prime : p.Prime) (outside : p ∉ T) :
      3 ∣ padicValRat p (SixGaps.gapProduct g : ℚ) := by
    let _ : Fact p.Prime := ⟨prime⟩
    by_contra notcube
    have notDir : p ∉ directionPrimes (direction r) :=
      fun z => outside (Finset.mem_union_right _ z)
    have dvd := physical_digit hg rn eq (direction_injective n0 n1) notDir notcube
    exact outside (Finset.mem_union_left _
      (mem_primesBelow.mpr ⟨prime,residual_prime_le hg hp prime dvd notDir⟩))
  obtain ⟨D,hD,ee,mm,RR,t,_,tn,_,te⟩ := eligible_from_prime_digits hg rn eq digit
  have sub : T ⊆ n.primeFactors := by
    intro p pT
    rcases Finset.mem_union.mp pT with old | dir
    · have pd : p ∣ primorial P := Finset.dvd_prod_of_mem id old
      exact Nat.mem_primeFactors.mpr
        ⟨(mem_primesBelow.mp old).1,dvd_mul_of_dvd_right pd _,n0'⟩
    · obtain ⟨_,_,pDir⟩ := Finset.mem_biUnion.mp dir
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pDir,
        dvd_mul_of_dvd_left (direction_prime_divides dir) _,n0'⟩
  obtain ⟨d,hd,dp,dd⟩ := representative_dvd sub hD
  have upper : d ≤ (2*H^3*primorial P)^2 :=
    (Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero n0') _) dd).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (directionProduct_le hh)) _)
  rw [hd] at te
  refine ⟨d,dp,upper,?_⟩
  cases ee
  · refine ⟨-t,neg_ne_zero.mpr tn,?_⟩
    change -(SixGaps.gapProduct g:ℚ)=(d:ℚ)*t^3 at te
    linear_combination -te
  · exact ⟨t,tn,te⟩

/-- The one-axis collision used at each chosen fresh prime. Both triples
are the same three residues up to a swap, and all their gaps can be units. -/
theorem fresh_residue_gaps {R : Type*} [CommRing R] (L : R) :
    let x := (1+4*L)*(1+10*L)
    let y := (1+9*L)*(1+5*L)
    let z := (1+9*L)*(1+4*L)*(1+L)
    z-x=9*L^2*(1+4*L) ∧ z-y=4*L^2*(1+9*L) ∧ y-x=5*L^2 := by
  dsimp only
  constructor
  · ring
  constructor <;> ring

theorem fresh_axial_product {R : Type*} [CommRing R] (L M : R) :
    WholeSquareSpectralCubicBudget.delta (L*M) L (4*L) (5*L)=180*L^6*M*(M+1) := by
  unfold WholeSquareSpectralCubicBudget.delta
  ring

#print axioms normalized_direction
#print axioms available_odd
#print axioms available_even
#print axioms either_available
#print axioms escapeHeight_le_iff
#print axioms odd_tie_height
#print axioms even_tie_height
#print axioms direction_mem
#print axioms finite_box
#print axioms finite_iff_bounded
#print axioms infinite_iff_escape
#print axioms direction_prime_divides
#print axioms bounded_cubic_representative
#print axioms fresh_residue_gaps
#print axioms fresh_axial_product

end OMA.SemiMagicCubes.WholeSquareSpectralEscape
