import WholeSquareParityJointDescent
import WholeSquareParityCubeSum
import WholeSquareMordellSquareTorsion
import SixGapUnforced

/-! Class bounds and global rational controls for the parity Mordell reduction. -/
namespace OMA.SemiMagicCubes.WholeSquareParityTwistGlobal

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareParityMordell (evenK oddK)
open WholeSquareTwistCouplingBounds (raw)
open WholeSquareTwistCouplingEscape (supported)

def available (g : Grid ℤ) : Set ℚ := {K | K ≠ 0 ∧ (K = evenK g ∨ K = oddK g)}

open WholeSquareCyclicGrowth (a b c x y z) in
theorem scale_twists (g : Grid ℤ) (d : ℤ) :
    evenK (fun i j => d*g i j) = evenK g*((d:ℚ)^15)^3 ∧
    oddK (fun i j => d*g i j) = oddK g*((d:ℚ)^15)^3 := by
  let t (i j : Fin 3) := d*g i j
  have delta : SixGaps.gapProduct t = d^18*SixGaps.gapProduct g := by
    simp only [t,SixGaps.gapProduct,SixGaps.gap,Fin.prod_univ_three,SixGaps.transpose,mul_pow]
    ring
  have ea : a t = d^3*a g := by unfold a t; ring
  have eb : b t = d^3*b g := by unfold b t WholeSquareCanonicalCyclic.cycle; ring
  have ec : c t = d^3*c g := by
    unfold c t WholeSquareCanonicalCyclic.cycle WholeSquareCanonicalCyclic.trGrid
    ring
  have ox : x t = d^3*x g := by unfold x t; ring
  have oy : y t = d^3*y g := by unfold y t; ring
  have oz : z t = d^3*z g := by unfold z t; ring
  change evenK t = _ ∧ oddK t = _
  simp only [evenK,oddK,WholeSquareParityMordell.twist,WholeSquareParityMordell.coeff,
    delta,ea,eb,ec,ox,oy,oz,Int.cast_mul,Int.cast_pow,mul_pow]
  constructor <;> ring

/-- Every available twist of a full grid is in the corresponding primitive
class. This is a joint statement even when one side vanishes. -/
theorem grid_classes_primitive {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ u ∈ candidates, ∀ K ∈ available g, ∃ d ∈ available u, raw d K := by
  obtain ⟨d,u,dp,sort,prim,eq⟩ := PrimitiveRoots.primitive_factor hg
  have e : g = fun i j => d*u i j := funext fun i => funext (eq i)
  have sc := scale_twists u d
  rw [←e] at sc
  have pow : (d:ℚ)^15 ≠ 0 := pow_ne_zero _ (by exact_mod_cast dp.ne')
  refine ⟨u,⟨sort,prim⟩,?_⟩
  rintro K ⟨kn,he|ho⟩
  · have re := he.trans sc.1
    have n : evenK u ≠ 0 := fun h => kn (by simpa [h] using re)
    exact ⟨_,⟨n,Or.inl rfl⟩,_,pow,re⟩
  · have re := ho.trans sc.2
    have n : oddK u ≠ 0 := fun h => kn (by simpa [h] using re)
    exact ⟨_,⟨n,Or.inr rfl⟩,_,pow,re⟩

theorem valuation_zero_of_large {p : ℕ} [Fact p.Prime] {a : ℚ} (an : a ≠ 0)
    (hn : a.num.natAbs < p) (hd : a.den < p) : padicValRat p a = 0 := by
  have num : a.num ≠ 0 := Rat.num_ne_zero.mpr an
  have den : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have np : ¬ (p : ℤ) ∣ a.num := fun d =>
    hn.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr num) (Int.natAbs_dvd_natAbs.mpr d))
  have dp : ¬ (p : ℤ) ∣ (a.den : ℤ) := fun d =>
    hd.not_ge (Nat.le_of_dvd a.den_pos (Int.natCast_dvd_natCast.mp d))
  have denv : padicValRat p (a.den : ℚ) = 0 := by
    change padicValRat p ((a.den:ℤ):ℚ) = 0
    rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd dp]
    norm_num
  rw [← a.num_div_den, padicValRat.div (by exact_mod_cast num) (by exact_mod_cast den),
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd np, denv]
  norm_num

/-- A bound on the largest occurring prime is equivalent to a finite class menu.
Singular twists are absent from both sides. -/
theorem finite_menu_iff_prime_bound :
    (∃ T : Set ℚ, T.Finite ∧ ∀ g ∈ candidates, ∀ K ∈ available g, ∃ d ∈ T, raw d (2*K)) ↔
    (∃ B : ℕ, ∀ g ∈ candidates, ∀ K ∈ available g, ∀ p : ℕ,
      p.Prime → B < p → padicValRat p (2*K) % 3 = 0) := by
  classical
  constructor
  · rintro ⟨T,fin,menu⟩
    let size (d : ℚ) := max d.num.natAbs d.den
    refine ⟨fin.toFinset.sup size, ?_⟩
    intro g hg K hk p pp pb
    have : Fact p.Prime := ⟨pp⟩
    obtain ⟨d,dt,t,tn,e⟩ := menu g hg K hk
    have dn : d ≠ 0 := fun z => hk.1 (by simpa [z] using e)
    have bd : size d ≤ fin.toFinset.sup size := Finset.le_sup (fin.mem_toFinset.mpr dt)
    have vn := valuation_zero_of_large dn ((le_max_left _ _).trans_lt (bd.trans_lt pb))
      ((le_max_right _ _).trans_lt (bd.trans_lt pb))
    rw [e,padicValRat.mul dn (pow_ne_zero _ tn),padicValRat.pow,vn]
    push_cast
    omega
  · rintro ⟨B,h⟩
    obtain ⟨T,fin,menu⟩ := WholeSquareTwistCouplingProducts.finite_classes (Finset.range (B+1))
    refine ⟨T,fin,fun g hg K hk => menu _ (mul_ne_zero (by norm_num) hk.1) ?_⟩
    intro p pp hp
    simp only [Finset.mem_range,not_lt] at hp
    exact h g hg K hk p pp (by omega)

private def integerRep (d : ℚ) : ℕ := (d.num * (d.den : ℤ)^2).natAbs

theorem signed_integer_rep (d : ℚ) (dn : d ≠ 0) :
    0 < integerRep d ∧ raw (integerRep d : ℚ) d := by
  let k : ℤ := d.num * (d.den : ℤ)^2
  have n : k ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr dn)
    (pow_ne_zero _ (by exact_mod_cast d.den_ne_zero))
  have den : (d.den : ℚ) ≠ 0 := by exact_mod_cast d.den_ne_zero
  have eq : d = (k:ℚ)*(1/(d.den:ℚ))^3 := by
    conv_lhs => rw [← d.num_div_den]
    dsimp [k]
    push_cast
    field_simp [den]
  change 0 < k.natAbs ∧ raw (k.natAbs : ℚ) d
  refine ⟨Int.natAbs_pos.mpr n,?_⟩
  rcases le_or_gt 0 k with h | h
  · refine ⟨1/(d.den:ℚ),one_div_ne_zero den,?_⟩
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]
    exact eq
  · refine ⟨-(1/(d.den:ℚ)),neg_ne_zero.mpr (one_div_ne_zero den),?_⟩
    have cast : (k.natAbs : ℚ) = -(k:ℚ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h.le, Int.cast_neg]
    calc
      d = (k:ℚ)*(1/(d.den:ℚ))^3 := eq
      _ = (k.natAbs:ℚ)*(-(1/(d.den:ℚ)))^3 := by rw [cast]; ring

/-- The finite-menu target can use uniformly bounded positive integral
representatives. The canonical cube-free choice is at most that bound. -/
theorem finite_menu_iff_integral_bound :
    (∃ T : Set ℚ, T.Finite ∧ ∀ g ∈ candidates, ∀ K ∈ available g, ∃ d ∈ T, raw d (2*K)) ↔
    (∃ B : ℕ, ∀ g ∈ candidates, ∀ K ∈ available g,
      ∃ c : ℕ, 0 < c ∧ c ≤ B ∧ raw (c:ℚ) (2*K)) := by
  classical
  constructor
  · rintro ⟨T,fin,menu⟩
    refine ⟨fin.toFinset.sup integerRep, ?_⟩
    intro g hg K hk
    obtain ⟨d,dt,t,tn,e⟩ := menu g hg K hk
    have dn : d ≠ 0 := fun z => hk.1 (by simpa [z] using e)
    obtain ⟨pos,w,wn,ew⟩ := signed_integer_rep d dn
    have cap : integerRep d ≤ fin.toFinset.sup integerRep := Finset.le_sup (fin.mem_toFinset.mpr dt)
    refine ⟨integerRep d,pos,cap,w*t,mul_ne_zero wn tn,?_⟩
    calc
      2*K = d*t^3 := e
      _ = ((integerRep d:ℚ)*w^3)*t^3 := congrArg (fun x : ℚ => x*t^3) ew
      _ = (integerRep d:ℚ)*(w*t)^3 := by ring
  · rintro ⟨B,bound⟩
    refine ⟨(fun n : ℕ => (n:ℚ)) '' (↑(Finset.range (B+1)) : Set ℕ),
      (Finset.range (B+1)).finite_toSet.image _,?_⟩
    intro g hg K hk
    obtain ⟨c,_,cb,h⟩ := bound g hg K hk
    exact ⟨c,⟨c,Finset.mem_range.mpr (by omega),rfl⟩,h⟩

/-- Write the normalized branch ordinate as m/h=a/b. Then a(a+b)b
is an integral representative of the twist class. -/
theorem branch_rep {h m X : ℚ} {a b : ℤ} (hn : h ≠ 0) (xn : X ≠ 0) (bn : b ≠ 0)
    (link : m*(b:ℚ) = h*(a:ℚ)) (curve : m*(m+h) = X^3) :
    raw ((a*(a+b)*b : ℤ):ℚ) h ∧ |a*(a+b)*b| ≤ 2*(max |a| |b|)^3 := by
  have bq : (b:ℚ) ≠ 0 := by exact_mod_cast bn
  have e : X^3*(b:ℚ)^2 = h^2*a*((a:ℚ)+b) := by
    linear_combination -(b:ℚ)^2*curve + (m*b+h*a+h*b)*link
  constructor
  · refine ⟨h/(X*(b:ℚ)),div_ne_zero hn (mul_ne_zero xn bq),?_⟩
    push_cast
    rw [div_pow,←mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero 3 (mul_ne_zero xn bq))).mpr
    linear_combination h*(b:ℚ)*e
  · let M := max |a| |b|
    have aa : |a| ≤ M := le_max_left _ _
    have bb : |b| ≤ M := le_max_right _ _
    have add : |a+b| ≤ 2*M := (abs_add_le a b).trans (by omega)
    calc
      |a*(a+b)*b| = |a| * |a+b| * |b| := by simp [abs_mul]
      _ ≤ M*(2*M)*M := by gcongr
      _ = 2*M^3 := by ring

theorem branch_height_absorption {D U B C η : ℝ} (lower : D ≤ 3*U+B)
    (upper : U ≤ η*D+C) (contract : η < 1/3) :
    D ≤ (3*C+B)/(1-3*η) := by
  apply (le_div_iff₀ (show 0<1-3*η by linarith)).mpr
  linarith only [lower,upper]

def normForm (ρ a b c : ℚ) := a^3+ρ*b^3+ρ^2*c^3-3*ρ*a*b*c

/-- Matrix of multiplication by a+bθ+cθ² in the basis (1,θ,θ²),
with θ³=ρ. Its determinant is the field norm when T³−ρ is irreducible. -/
def normMatrix (ρ a b c : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![a,ρ*c,ρ*b; b,a,ρ*c; c,b,a]

theorem norm_det (ρ a b c : ℚ) : (normMatrix ρ a b c).det = normForm ρ a b c := by
  simp [normMatrix,normForm,Matrix.det_fin_three]
  ring

def normQuotient (ρ h : ℚ) : Prop :=
  ∃ a b c a' b' c' : ℚ, normForm ρ a' b' c' ≠ 0 ∧
    h * normForm ρ a' b' c' = normForm ρ a b c

private theorem denom_norm (ρ z : ℚ) :
    normForm ρ (z^2) (-2*z) 1 = (ρ-z^3)^2 := by
  unfold normForm
  ring

private theorem numer_norm (ρ z u w : ℚ) :
    normForm ρ (-w*u*ρ) (w*(z+u^2*ρ)) (-w*u*z) =
      w^3*(z^3-ρ^2*u^3)*(ρ-ρ^2*u^3) := by
  unfold normForm
  ring

/-- Two ordinary marks with quotient in a nontrivial cube class force the
twist to be a norm from that class's pure cubic field. -/
theorem norm_of_mark_ratio {ρ h m0 m1 X0 X1 u : ℚ}
    (nc : ¬∃ z : ℚ, ρ=z^3) (mn : m0 ≠ 0) (xn : X0 ≠ 0) (un : u ≠ 0)
    (ratio : m1/m0 = ρ*u^3) (ev0 : m0*(m0+h) = X0^3) (ev1 : m1*(m1+h) = X1^3) :
    normQuotient ρ h := by
  let z := X1/(u*X0)
  let w := m0/X0
  have r : m1 = ρ*u^3*m0 := (div_eq_iff mn).mp ratio
  have x : X1 = z*u*X0 := by
    dsimp [z]
    field_simp [un,xn]
  have relate : ρ*(m1+h)=z^3*(m0+h) := by
    have v := ev1
    rw [r,x] at v
    rw [r]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 un) mn)
    linear_combination v - z^3*u^3*ev0
  have first : h*(ρ-z^3)=m0*(z^3-ρ^2*u^3) := by
    linear_combination relate - ρ*r
  have second : (m0+h)*(ρ-z^3)=m0*(ρ-ρ^2*u^3) := by
    linear_combination first
  have payment : m0*(ρ-z^3)*X0^3=m0^3*(ρ-ρ^2*u^3) := by
    linear_combination -m0*(ρ-z^3)*ev0 + m0^2*second
  have third : m0*(ρ-z^3)=w^3*(ρ-ρ^2*u^3) := by
    calc
      _ = (m0^3*(ρ-ρ^2*u^3))/X0^3 := (eq_div_iff (pow_ne_zero _ xn)).mpr payment
      _ = _ := by dsimp only [w]; rw [div_pow]; ring
  refine ⟨-w*u*ρ,w*(z+u^2*ρ),-w*u*z,z^2,-2*z,1,?_,?_⟩
  · rw [denom_norm]
    exact pow_ne_zero 2 (sub_ne_zero.mpr (fun e => nc ⟨z,e⟩))
  · rw [denom_norm,numer_norm]
    linear_combination (ρ-z^3)*first + (z^3-ρ^2*u^3)*third

open WholeSquareProjectiveUniform (normalize)
open WholeSquareTwistMenuDescent (relative)
open WholeSquareParityJointDescent (grid_mark_points common_class)

theorem grid_shared_norm {g : Grid ℤ} (hg : g ∈ candidates)
    (nc : ¬∃ z : ℚ, relative (normalize g) = z^3) :
    normQuotient (relative (normalize g)) (2*evenK g) ∧
    normQuotient (relative (normalize g)) (2*oddK g) := by
  have one {m n h : ℚ} (ev0 : m ≠ 0 ∧ m+h ≠ 0 ∧ ∃ X : ℚ, m*(m+h)=X^3)
      (ev1 : n ≠ 0 ∧ n+h ≠ 0 ∧ ∃ X : ℚ, n*(n+h)=X^3)
      (link : ∃ u : ℚ, n/m=relative (normalize g)*u^3) :
      normQuotient (relative (normalize g)) h := by
    obtain ⟨mn,mh,X0,x0⟩ := ev0
    obtain ⟨nn,_,X1,x1⟩ := ev1
    obtain ⟨u,r⟩ := link
    have xn : X0 ≠ 0 := fun e => mul_ne_zero mn mh (by simpa [e] using x0)
    have un : u ≠ 0 := fun e => div_ne_zero nn mn (by simpa [e] using r)
    exact norm_of_mark_ratio nc mn xn un r x0 x1
  have p := grid_mark_points hg 0
  have q := grid_mark_points hg 1
  exact ⟨one p.1 q.1 (common_class hg).1,one p.2 q.2 (common_class hg).2⟩

private theorem norm_scale {ρ h : ℚ} (v : ℚ) (hn : normQuotient ρ h) :
    normQuotient ρ (h*v^3) := by
  obtain ⟨a,b,c,a',b',c',dn,e⟩ := hn
  refine ⟨v*a,v*b,v*c,a',b',c',dn,?_⟩
  unfold normForm at e ⊢
  linear_combination v^3*e

theorem all_grid_shared_norm {g : Grid ℤ} (hg : SortedRootGrid g)
    (nc : ¬∃ z : ℚ, relative (normalize g) = z^3) :
    normQuotient (relative (normalize g)) (2*evenK g) ∧
    normQuotient (relative (normalize g)) (2*oddK g) := by
  obtain ⟨d,u,dp,sort,prim,eq⟩ := PrimitiveRoots.primitive_factor hg
  have e : g = fun i j => d*u i j := funext fun i => funext (eq i)
  have dn : (d:ℚ) ≠ 0 := by exact_mod_cast dp.ne'
  have un : (u 0 0:ℚ) ≠ 0 := by exact_mod_cast (sort.2.1 0 0).ne'
  have norm_eq : normalize g = normalize u := by
    funext i j
    change (g i j:ℚ)/(g 0 0:ℚ) = (u i j:ℚ)/(u 0 0:ℚ)
    rw [eq i j,eq 0 0,Int.cast_mul,Int.cast_mul]
    field_simp [dn,un]
  have sc := scale_twists u d
  rw [←e] at sc
  rw [norm_eq] at nc ⊢
  obtain ⟨en,on⟩ := grid_shared_norm ⟨sort,prim⟩ nc
  constructor
  · rw [sc.1,←mul_assoc]
    exact norm_scale _ en
  · rw [sc.2,←mul_assoc]
    exact norm_scale _ on

private theorem seed_exact {p : ℕ} [Fact p.Prime] (pl : 5 < p) (pm : p % 3 = 2) :
    ∃ a : ℤ, 2 < a ∧ (p:ℤ) ∣ a^3-4 ∧ ¬ (p:ℤ)^2 ∣ a^3-4 := by
  let P : ℤ := p
  have pp : 5 < P := by
    change (5:ℤ) < (p:ℤ)
    exact_mod_cast pl
  have pn : P ≠ 0 := by omega
  have pd4 : ¬ P ∣ (4:ℤ) := SixGapUnforced.small_not_dvd pl (by decide) (by decide)
  obtain ⟨w,wn,wd⟩ := SixGapUnforced.fermat_seed pm pd4
  let a := w % P+P
  have ap : 2 < a := by
    have h := Int.emod_nonneg w pn
    dsimp [a]
    omega
  have ma : a ≡ w [ZMOD P] := by
    have e : a ≡ w % P [ZMOD P] := Int.modEq_iff_dvd.mpr ⟨-1,by dsimp [a]; ring⟩
    exact e.trans (Int.mod_modEq w P)
  have an : ¬ P ∣ a := fun e => wn (ma.dvd_iff.mp e)
  have ad : P ∣ a^3-4 := ((ma.pow 3).sub_right 4).dvd_iff.mpr wd
  by_cases sq : P^2 ∣ a^3-4
  · let t := 3*a^2+3*a*P+P^2
    have et : (a+P)^3-4=(a^3-4)+P*t := by dsimp [t]; ring
    have pt : ¬ P ∣ t := by
      intro ht
      have d : P ∣ 3*a^2 := by
        have d0 : P ∣ 3*a*P+P^2 := ⟨3*a+P,by ring⟩
        have e : t-(3*a*P+P^2)=3*a^2 := by dsimp [t]; ring
        rw [←e]
        exact dvd_sub ht d0
      have prime : Prime P := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
      exact (prime.dvd_mul.mp d).elim
        (SixGapUnforced.small_not_dvd pl (d:=3) (by decide) (by decide))
        (fun d => an (prime.dvd_of_dvd_pow d))
    refine ⟨a+P,by omega,by rw [et]; exact dvd_add ad (dvd_mul_right _ _),?_⟩
    intro hh
    rw [et] at hh
    have dt : P^2 ∣ P*t := by simpa only [add_sub_cancel_left] using dvd_sub hh sq
    obtain ⟨j,hj⟩ := dt
    exact pt ⟨j,mul_left_cancel₀ pn (by linear_combination hj)⟩
  · exact ⟨a,ap,ad,sq⟩

def hasClassTwo (K : ℚ) : Prop :=
  ∃ X : ℚ, 0 < X ∧ (K+2)^2 = X^3+K^2

theorem hasClassTwo_nontorsion {K : ℚ} (kn : K ≠ 0) (nc : ¬∃ k : ℚ, K=k^3)
    (mark : hasClassTwo K) :
    ∃ P : WholeSquareMordellSquareTorsion.RatPoint K, ¬ IsOfFinAddOrder P := by
  obtain ⟨X,xp,e⟩ := mark
  let nonsing := WholeSquareMordellSquareTorsion.nonsingular kn e
  exact ⟨.some X (K+2) nonsing,
    WholeSquareMordellSquareTorsion.nontorsion_positive kn nc xp nonsing⟩

theorem norm_control (a : ℚ) :
    (normMatrix 2 0 (-1) (a/2)).det = 2*((a^3-4)/4) := by
  rw [norm_det]
  unfold normForm
  ring

theorem one_twist_escapes {p : ℕ} [Fact p.Prime] (pl : 5 < p) (pm : p%3 = 2) :
    ∃ K : ℚ, 0 < K ∧ padicValRat p K = 1 ∧ hasClassTwo K ∧
      WholeSquareParityCubeSum.ParityConclusion K := by
  obtain ⟨a,ap,ad,sq⟩ := seed_exact pl pm
  let K : ℚ := ((a:ℚ)^3-4)/4
  have ar : (2:ℚ) < a := by exact_mod_cast ap
  have ac : (8:ℚ) < (a:ℚ)^3 := by
    have e := (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) ar
    norm_num at e
    exact e
  have kp : 0 < K := by dsimp [K]; linarith
  have v0 : a^3-4 ≠ 0 := by
    intro z
    have e : (a:ℚ)^3-4 = 0 := by exact_mod_cast z
    linarith
  have lo : 1 ≤ padicValInt p (a^3-4) := by
    exact ((padicValInt_dvd_iff (p:=p) 1 _).mp (by simpa using ad)).resolve_left v0
  have hi : ¬ 2 ≤ padicValInt p (a^3-4) :=
    fun d => sq ((padicValInt_dvd_iff 2 _).mpr (Or.inr d))
  have v1 : padicValInt p (a^3-4)=1 := by omega
  have four : padicValRat p (4:ℚ) = 0 := by
    rw [show (4:ℚ) = ((4:ℤ):ℚ) by norm_num,padicValRat.of_int]
    exact_mod_cast padicValInt.eq_zero_of_not_dvd
      (SixGapUnforced.small_not_dvd pl (d:=4) (by decide) (by decide))
  have val : padicValRat p K = 1 := by
    have ke : K = ((a^3-4:ℤ):ℚ)/4 := by unfold K; push_cast; rfl
    rw [ke,padicValRat.div (by exact_mod_cast v0) (by norm_num),padicValRat.of_int,v1,four]
    norm_num
  have eq : (K+2)^2 = (a:ℚ)^3+K^2 := by unfold K; ring
  have xp : 0 < (a:ℚ) := (by norm_num : (0:ℚ)<2).trans ar
  have nc : ¬ ∃ t : ℚ, K=t^3 := by
    rintro ⟨t,tv⟩
    have v := congrArg (padicValRat p) tv
    rw [val,padicValRat.pow] at v
    push_cast at v
    omega
  have dp : 0 < K/4 := div_pos kp (by norm_num)
  have e : (K+2)^2 = (a:ℚ)^3+16*(K/4)^2 := by linear_combination eq
  have nc4 := WholeSquareParityCubeSum.no_four_cube_class dp.ne' xp e
  have sum := WholeSquareParityCubeSum.sum_from_positive_point dp.ne' xp e
  obtain ⟨u,v,up,vp,rep⟩ := WholeSquareParityCubeSum.positive_of_sum dp nc4 sum
  refine ⟨K,kp,val,⟨a,xp,eq⟩,nc,?_,sum,u,v,up,vp,?_,?_⟩
  · rintro ⟨t,tv⟩
    exact nc4 ⟨t,by rw [tv]; ring⟩
  · intro tie
    rw [←tie] at rep
    exact nc ⟨2*u,by linear_combination -4*rep⟩
  · rw [abs_of_pos dp]
    exact rep

/-- Both twist coefficients can escape a bounded prime set while admitting
the same ordinary nontrivial descent value 2 and positive cube sums. -/
theorem pair_escapes (B : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ p < q ∧
      ∃ K L : ℚ, 0 < K ∧ 0 < L ∧ padicValRat p K = 1 ∧
        padicValRat q K = 0 ∧ padicValRat q L = 1 ∧ hasClassTwo K ∧ hasClassTwo L ∧
        WholeSquareParityCubeSum.ParityConclusion K ∧
        WholeSquareParityCubeSum.ParityConclusion L := by
  obtain ⟨p,hp,pp,pm⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 5)
    (q:=3) (a:=2) (by decide) (by decide)
  have : Fact p.Prime := ⟨pp⟩
  obtain ⟨K,kp,vK,ck,cK⟩ := one_twist_escapes ((le_max_right _ _).trans_lt hp) pm
  obtain ⟨q,hq,qq,qm⟩ := Nat.forall_exists_prime_gt_and_modEq (max p (max K.num.natAbs K.den))
    (q:=3) (a:=2) (by decide) (by decide)
  have : Fact q.Prime := ⟨qq⟩
  have pq : p < q := (le_max_left _ _).trans_lt hq
  obtain ⟨L,lp,vL,cl,cL⟩ := one_twist_escapes
    (((le_max_right B 5).trans_lt hp).trans pq) qm
  exact ⟨p,q,pp,qq,(le_max_left _ _).trans_lt hp,pq,K,L,kp,lp,vK,
    valuation_zero_of_large kp.ne' ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hq))
      ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hq)),
    vL,ck,cl,cK,cL⟩

#print axioms finite_menu_iff_prime_bound
#print axioms finite_menu_iff_integral_bound
#print axioms scale_twists
#print axioms grid_classes_primitive
#print axioms branch_rep
#print axioms branch_height_absorption
#print axioms norm_det
#print axioms norm_of_mark_ratio
#print axioms grid_shared_norm
#print axioms all_grid_shared_norm
#print axioms norm_control
#print axioms hasClassTwo_nontorsion
#print axioms one_twist_escapes
#print axioms pair_escapes
end OMA.SemiMagicCubes.WholeSquareParityTwistGlobal
