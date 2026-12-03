import WholeSquareProjectiveSectionSupport

/-! A finite inversion-ratio menu and fixed prime support of one projective
transversal coordinate imply finiteness of primitive grids. -/
namespace OMA.SemiMagicCubes.WholeSquareProjectiveSupportFiniteness

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCanonicalPrimitive (transProd)
open WholeSquareCanonicalAbelianIntegral
open WholeSquareCanonicalFibres
open WholeSquareProjectiveTransversalFiniteness
open WholeSquareProjectiveSectionSupport (section_divides section_prime)
open WholeSquareProjectiveUniform (normalize normalize_inj)
open scoped BigOperators

def Supported (S : Finset ℕ) (n : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ) ∣ n → p ∈ S

def reducedSection (a : ℤ) (p : PairCoordinates) : ℤ :=
  branchValue a p.1.1.num p.2.1.num p.1.1.den p.2.1.den

/-- Rational pairs on the two elliptic curves, using their reduced
homogeneous representatives to test the ample section. -/
def supportedPairs (S : Finset ℕ) (a b c : ℤ) : Set PairCoordinates := {p |
  p.1.2^3-p.1.1^3=(b:ℚ)^3-(a:ℚ)^3 ∧
  p.2.2^3-p.2.1^3=(c:ℚ)^3-(a:ℚ)^3 ∧
  reducedSection a p ≠ 0 ∧ Supported S (reducedSection a p)}

/-- External integral-points theorem on the complement of the ample
section in the product of two fixed elliptic curves. -/
def FixedPrimeAbelianFiniteness : Prop :=
  ∀ (S : Finset ℕ) (a b c : ℤ), 0<a → a<b → a<c → (supportedPairs S a b c).Finite

private theorem scale_fraction {r : ℚ} {n k : ℤ} (kp : 0<k) (eq : r=(n:ℚ)/k) :
    ∃ t : ℤ, k=(r.den:ℤ)*t ∧ n=r.num*t := by
  have dv : (r.den:ℤ) ∣ k := by
    rw [eq,←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  obtain ⟨t,kt⟩ := dv
  refine ⟨t,kt,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  have e := (eq_div_iff (by exact_mod_cast kp.ne' : (k:ℚ)≠0)).mp eq
  calc (n:ℚ) = r*(k:ℚ) := e.symm
       _ = (r.num:ℚ)*t := by rw [kt]; push_cast; rw [←mul_assoc,Rat.mul_den_eq_num]

/-- Passing to the reduced representatives can only remove prime factors
from a nonzero section evaluated on any integral representatives. -/
theorem reduced_section_dvd {a X U H J : ℤ} {p : PairCoordinates}
    (Hp : 0<H) (Jp : 0<J) (xx : p.1.1=(X:ℚ)/H) (uu : p.2.1=(U:ℚ)/J) :
    reducedSection a p ∣ branchValue a X U H J := by
  obtain ⟨k,hk,xk⟩ := scale_fraction Hp xx
  obtain ⟨l,jl,ul⟩ := scale_fraction Jp uu
  refine ⟨(k*l)^3,?_⟩
  rw [hk,jl,xk,ul]
  unfold reducedSection branchValue
  ring

def supportedChart (S : Finset ℕ) (a b c d : ℤ) : Set (Grid ℚ) := {q |
  q 0 0=a ∧ q 0 1=b ∧ q 1 0=c ∧ q 1 1=d ∧
  (q 2 2)^3+(q 0 0)^3=(q 2 0)^3+(q 0 2)^3 ∧ exterior q ∈ supportedPairs S a b c}

theorem finite_supported_chart (abelian : FixedPrimeAbelianFiniteness) (S : Finset ℕ)
    {a b c : ℤ} (d : ℤ) (ap : 0<a) (ab : a<b) (ac : a<c) :
    (supportedChart S a b c d).Finite := by
  apply Set.Finite.of_injOn (f:=exterior) (ht:=abelian S a b c ap ab ac)
  · intro q hq
    exact hq.2.2.2.2.2
  · intro q hq w hw eq
    obtain ⟨a1,b1,c1,d1,e1,_⟩ := hq
    obtain ⟨a2,b2,c2,d2,e2,_⟩ := hw
    have X : q 2 0=w 2 0 := congrArg (fun z : PairCoordinates => z.1.1) eq
    have Y : q 2 1=w 2 1 := congrArg (fun z : PairCoordinates => z.1.2) eq
    have U : q 0 2=w 0 2 := congrArg (fun z : PairCoordinates => z.2.1) eq
    have V : q 1 2=w 1 2 := congrArg (fun z : PairCoordinates => z.2.2) eq
    have e : q 2 2=w 2 2 := by
      apply (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)).injective
      rw [X,U,a1] at e1
      rw [a2] at e2
      linarith only [e1,e2]
    funext i j
    fin_cases i <;> fin_cases j <;> first
      | exact X
      | exact Y
      | exact U
      | exact V
      | exact e
      | exact a1.trans a2.symm
      | exact b1.trans b2.symm
      | exact c1.trans c2.symm
      | exact d1.trans d2.symm

def enlarged (S : Finset ℕ) (a b c L : ℤ) : Finset ℕ :=
  S ∪ (L*(b^3-a^3)*(c^3-a^3)).natAbs.primeFactors

private theorem gcd_parts (s X Y : ℤ) (sp : 0<s) :
    0<gcd3 s X Y ∧ gcd3 s X Y ∣ s ∧ gcd3 s X Y ∣ X ∧ gcd3 s X Y ∣ Y := by
  have p := Int.gcd_pos_of_ne_zero_left X sp.ne'
  unfold gcd3
  have pos := Int.gcd_pos_of_ne_zero_left Y (show (Int.gcd s X:ℤ)≠0 by exact_mod_cast p.ne')
  have d := Int.gcd_dvd_left (Int.gcd s X : ℤ) Y
  exact ⟨by exact_mod_cast pos,d.trans (Int.gcd_dvd_left s X),
    d.trans (Int.gcd_dvd_right s X),Int.gcd_dvd_right _ _⟩

/-- Entry into the fixed-ring chart uses the exact selected transversal
coordinate, not a bound for it. No primitivity assumption on this chart
is required. -/
theorem grid_to_supported_chart (S : Finset ℕ) {g : Grid ℤ} (pos : ∀ i j, 0<g i j)
    {D s a b c d L K : ℤ} (gp : 0<D) (sp : 0<s) (lp : 0<L)
    (ab : a<b) (ac : a<c) (ks : Supported S K)
    (sa : g 0 0=s*a) (sb : g 0 1=s*b) (sc : g 1 0=s*c) (sd : g 1 1=s*d)
    (la : a∣L) (lb : b∣L) (lc : c∣L) (ld : d∣L) (dv : ∀ σ, D ∣ transProd g σ)
    (row : (g 2 1)^3-(g 2 0)^3=(b^3-a^3)*s^3)
    (col : (g 1 2)^3-(g 0 2)^3=(c^3-a^3)*s^3)
    (last : (g 2 2)^3+(g 0 0)^3=(g 2 0)^3+(g 0 2)^3)
    (score : g 0 1*g 1 0*g 2 2=K*D) :
    (fun i j => (g i j:ℚ)/s) ∈ supportedChart (enlarged S a b c L) a b c d := by
  let h := gcd3 s (g 2 0) (g 2 1)
  let j := gcd3 s (g 0 2) (g 1 2)
  obtain ⟨hp,hs,hx,_⟩ := gcd_parts s (g 2 0) (g 2 1) sp
  obtain ⟨jp,js,ju,_⟩ := gcd_parts s (g 0 2) (g 1 2) sp
  obtain ⟨n,x,u,np,_,fe,xd,ud,div⟩ := section_divides pos gp sp lp ab ac
    sa sb sc sd la lb lc ld dv row col last score
  change branchValue a (g 2 0/h) (g 0 2/j) (s/h) (s/j)=n^3 at fe
  have scl : (s:ℚ)≠0 := by exact_mod_cast sp.ne'
  have axial {t v : ℤ} (eq : v=s*t) : (v:ℚ)/s=t := by
    apply (div_eq_iff scl).mpr
    exact_mod_cast eq.trans (mul_comm s t)
  let q : Grid ℚ := fun i j => (g i j:ℚ)/s
  refine ⟨axial sa,axial sb,axial sc,axial sd,?_,?_,?_,?_,?_⟩
  · simp only [div_pow,←add_div]
    exact congrArg (fun z : ℚ => z/(s:ℚ)^3) (by exact_mod_cast last)
  · change ((g 2 1:ℚ)/s)^3-((g 2 0:ℚ)/s)^3=(b:ℚ)^3-(a:ℚ)^3
    field_simp [scl]
    exact_mod_cast (by simpa only [mul_comm] using row :
      (g 2 1)^3-(g 2 0)^3=s^3*(b^3-a^3))
  · change ((g 1 2:ℚ)/s)^3-((g 0 2:ℚ)/s)^3=(c:ℚ)^3-(a:ℚ)^3
    field_simp [scl]
    exact_mod_cast (by simpa only [mul_comm] using col :
      (g 1 2)^3-(g 0 2)^3=s^3*(c^3-a^3))
  all_goals
    have part {w z : ℤ} (wp : 0<w) (ds : w∣s) (dz : w∣z) :
        (z:ℚ)/s=((z/w:ℤ):ℚ)/(s/w:ℤ) := by
      have ws := Int.ediv_pos_of_pos_of_dvd sp wp.le ds
      apply (div_eq_div_iff scl (by exact_mod_cast ws.ne')).mpr
      have e : z*(s/w)=(z/w)*s := by
        linear_combination (z/w)*(Int.ediv_mul_cancel ds) -
          (s/w)*(Int.ediv_mul_cancel dz)
      exact_mod_cast e
    have d := reduced_section_dvd (a:=a) (p:=exterior q)
      (Int.ediv_pos_of_pos_of_dvd sp hp.le hs) (Int.ediv_pos_of_pos_of_dvd sp jp.le js)
      (part hp hs hx) (part jp js ju)
    rw [fe] at d
    first
    | intro e; rw [e,zero_dvd_iff] at d; exact (pow_pos np 3).ne' d
    | intro p pp pd
      have pn := (Nat.prime_iff_prime_int.mp pp).dvd_of_dvd_pow (pd.trans d)
      rcases section_prime pp pn div xd ud with pk | pf
      · exact Finset.mem_union_left _ (ks p pp pk)
      · have fn : L*(b^3-a^3)*(c^3-a^3) ≠ 0 := by
          have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
          exact (mul_pos (mul_pos lp (sub_pos.mpr (mono ab))) (sub_pos.mpr (mono ac))).ne'
        exact Finset.mem_union_right _ ((Nat.mem_primeFactors_of_ne_zero
          (Int.natAbs_ne_zero.mpr fn)).mpr ⟨pp,Int.natCast_dvd.mp pf⟩)

structure Inversion (σ ρ κ : Perm) : Prop where
  rows : ρ 0 < ρ 1
  columns : κ 0 < κ 1
  crossed : κ * Equiv.swap 0 1 * ρ.symm = σ

theorem every_inversion : ∀ σ : Perm, σ≠1 → ∃ ρ κ, Inversion σ ρ κ := by
  have test : ∀ σ : Perm, σ≠1 → ∃ ρ κ : Perm,
      ρ 0<ρ 1 ∧ κ 0<κ 1 ∧ κ*Equiv.swap 0 1*ρ.symm=σ := by decide
  intro σ ne
  obtain ⟨ρ,κ,r,c,h⟩ := test σ ne
  exact ⟨ρ,κ,⟨r,c,h⟩⟩

def turned (g : Grid ℤ) (ρ κ : Perm) : Grid ℤ := fun i j => g (ρ i) (κ j)

def straightRatio (g : Grid ℤ) (ρ κ : Perm) : ℚ :=
  let v := turned g ρ κ
  (v 0 0:ℚ)*v 1 1/((v 0 1:ℚ)*v 1 0)

def cornerRatios (g : Grid ℤ) (ρ κ : Perm) : ℚ × ℚ × ℚ :=
  let v := turned g ρ κ
  ((v 0 1:ℚ)/v 0 0,(v 1 0:ℚ)/v 0 0,(v 1 1:ℚ)/v 0 0)

private theorem scaled_product (g : Grid ℤ) (ρ κ τ : Perm) (a : ℤ) :
    transProd (fun i j => a*turned g ρ κ i j) τ =
      a^3*transProd g (κ * τ * ρ.symm) := by
  let f (i : Fin 3) := g i ((κ * τ * ρ.symm) i)
  have ff (i : Fin 3) : f (ρ i)=turned g ρ κ i (τ i) := by
    simp [f,turned,Equiv.Perm.mul_apply]
  have e : transProd (turned g ρ κ) τ = transProd g (κ*τ*ρ.symm) := by
    simpa only [Fin.prod_univ_three,ff,transProd,f] using Equiv.prod_comp ρ f
  rw [←e]
  unfold transProd
  ring

private theorem turned_product (g : Grid ℤ) (ρ κ τ : Perm) :
    transProd (turned g ρ κ) τ = transProd g (κ*τ*ρ.symm) := by
  simpa only [one_mul,one_pow] using scaled_product g ρ κ τ 1

private theorem rectangle {g : Grid ℤ} (hg : g ∈ candidates) (ρ κ : Perm) (a : ℤ)
    (i k j l : Fin 3) :
    (a*turned g ρ κ i j)^3+(a*turned g ρ κ k l)^3 =
      (a*turned g ρ κ i l)^3+(a*turned g ρ κ k j)^3 := by
  have z := hg.1.2.2.2.2
  unfold turned
  linear_combination a^3*(z (ρ i) (κ j)+z (ρ k) (κ l)-z (ρ i) (κ l)-z (ρ k) (κ j))

theorem ratio_den_support {g : Grid ℤ} (hg : g ∈ candidates) {σ ρ κ : Perm}
    (inv : Inversion σ ρ κ) {S : Finset ℕ} (ks : Supported S (projectiveCoordinate g σ)) :
    ∀ p : ℕ, p.Prime → p ∣ (straightRatio g ρ κ).den → p ∈ S := by
  let v := turned g ρ κ
  let D : ℤ := transversalContent g
  let K := projectiveCoordinate g σ
  have D0 : (D:ℚ)≠0 := by
    dsimp [D]
    exact_mod_cast (content_pos hg.1.2.1).ne'
  have eq : transProd g σ=K*D := (Int.ediv_mul_cancel (content_dvd g σ)).symm
  obtain ⟨l,hl⟩ := content_dvd g (κ * (1:Perm) * ρ.symm)
  have swap : transProd v (Equiv.swap 0 1)=transProd g σ :=
    (turned_product g ρ κ _).trans (congrArg (transProd g) inv.crossed)
  have ev : (v 2 2 : ℚ)≠0 := by exact_mod_cast (hg.1.2.1 (ρ 2) (κ 2)).ne'
  have re : straightRatio g ρ κ=((transProd v 1:ℤ):ℚ)/transProd v (Equiv.swap 0 1) := by
    change (v 0 0:ℚ)*v 1 1/((v 0 1:ℚ)*v 1 0)=
      ((v 0 0*v 1 1*v 2 2:ℤ):ℚ)/(v 0 1*v 1 0*v 2 2:ℤ)
    push_cast
    exact (mul_div_mul_right _ _ ev).symm
  have f : straightRatio g ρ κ=(l:ℚ)/K := by
    rw [re,swap,turned_product g ρ κ 1,eq,hl]
    push_cast
    change (D:ℚ)*l/((K:ℚ)*D)=(l:ℚ)/K
    rw [mul_comm (D:ℚ),mul_div_mul_right _ _ D0]
  have dv : ((straightRatio g ρ κ).den:ℤ) ∣ K := by
    rw [f,←Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  exact fun p pp pd => ks p pp ((Int.natCast_dvd_natCast.mpr pd).trans dv)

private theorem corner_fibre {g : Grid ℤ} (hg : g ∈ candidates) {σ ρ κ : Perm}
    (inv : Inversion σ ρ κ) :
    0<straightRatio g ρ κ ∧ straightRatio g ρ κ<1 ∧
      cornerRatios g ρ κ ∈
        (fun p : ℚ × ℚ => (p.1,p.2,straightRatio g ρ κ*p.1*p.2)) '' fibre (straightRatio g ρ κ) := by
  let v := turned g ρ κ
  let a : ℚ := v 0 0
  let b : ℚ := v 0 1
  let c : ℚ := v 1 0
  let d : ℚ := v 1 1
  have pos (i j : Fin 3) : (0:ℚ)<v i j := by exact_mod_cast hg.1.2.1 (ρ i) (κ j)
  have ab : a<b := by
    dsimp [a,b,v,turned]
    exact_mod_cast hg.1.2.2.1 (ρ 0) inv.columns
  have ac : a<c := by
    dsimp [a,c,v,turned]
    exact_mod_cast hg.1.2.2.2.1 (κ 0) inv.rows
  have eq : d^3+a^3=c^3+b^3 := by
    dsimp [a,b,c,d]
    exact_mod_cast (show (v 1 1)^3+(v 0 0)^3=(v 1 0)^3+(v 0 1)^3 by
      simpa only [one_mul] using rectangle hg ρ κ 1 1 0 1 0)
  obtain ⟨r0,r1,fr⟩ := ordered_rectangle (pos 0 0) (pos 0 1) (pos 1 0) (pos 1 1) ab ac eq
  refine ⟨r0,r1,⟨(b/a,c/a),fr,?_⟩⟩
  change (b/a,c/a,(a*d/(b*c))*(b/a)*(c/a))=(b/a,c/a,d/a)
  have ha : a≠0 := (pos 0 0).ne'
  have hb : b≠0 := (pos 0 1).ne'
  have hc : c≠0 := (pos 1 0).ne'
  have e : (a*d/(b*c))*(b/a)*(c/a)=d/a := by
    field_simp [ha,hb,hc]
  rw [e]

def shapeSlice (S : Finset ℕ) (σ ρ κ : Perm) (w : ℚ × ℚ × ℚ) : Set (Grid ℤ) :=
  {g ∈ candidates | Supported S (projectiveCoordinate g σ) ∧ cornerRatios g ρ κ=w}

/-- Choose any actual member as the integral corner representative. The
subsequent scaling works even if those corners are not primitive. -/
theorem finite_shape_slice (abelian : FixedPrimeAbelianFiniteness) (S : Finset ℕ)
    {σ ρ κ : Perm} (inv : Inversion σ ρ κ) (w : ℚ × ℚ × ℚ) :
    (shapeSlice S σ ρ κ w).Finite := by
  classical
  by_cases ne : (shapeSlice S σ ρ κ w).Nonempty
  · obtain ⟨g0,g0m⟩ := ne
    let a := turned g0 ρ κ 0 0
    let b := turned g0 ρ κ 0 1
    let c := turned g0 ρ κ 1 0
    let d := turned g0 ρ κ 1 1
    let L := a*b*c*d
    have ap : 0<a := g0m.1.1.2.1 _ _
    have bp : 0<b := g0m.1.1.2.1 _ _
    have cp : 0<c := g0m.1.1.2.1 _ _
    have dp : 0<d := g0m.1.1.2.1 _ _
    have ab : a<b := g0m.1.1.2.2.1 (ρ 0) inv.columns
    have ac : a<c := g0m.1.1.2.2.2.1 (κ 0) inv.rows
    have lp : 0<L := mul_pos (mul_pos (mul_pos ap bp) cp) dp
    have a0 : (a:ℚ)≠0 := by exact_mod_cast ap.ne'
    let C := enlarged S a b c L
    let q (g : Grid ℤ) : Grid ℚ := fun i j =>
      ((a*turned g ρ κ i j:ℤ):ℚ)/turned g ρ κ 0 0
    apply Set.Finite.of_injOn (f:=q) (ht:=finite_supported_chart abelian C d ap ab ac)
    · intro g hg
      let v := turned g ρ κ
      let z : Grid ℤ := fun i j => a*v i j
      let s := v 0 0
      let D : ℤ := a^3*(transversalContent g:ℤ)
      let K := projectiveCoordinate g σ
      have sp : 0<s := hg.1.1.2.1 _ _
      have s0 : (s:ℚ)≠0 := by exact_mod_cast sp.ne'
      have gp : 0<D := mul_pos (pow_pos ap 3) (content_pos hg.1.1.2.1)
      have pos (i j : Fin 3) : 0<z i j := mul_pos ap (hg.1.1.2.1 _ _)
      have sh := hg.2.2.trans g0m.2.2.symm
      have sca {f y : ℤ} (he : (f:ℚ)/s=y/a) : a*f=s*y := by
        have E := (div_eq_div_iff s0 a0).mp he
        exact_mod_cast (by simpa only [mul_comm] using E : (a:ℚ)*f=s*y)
      have sb : z 0 1=s*b := sca (congrArg Prod.fst sh)
      have sc : z 1 0=s*c := sca (congrArg (fun p => p.2.1) sh)
      have sd : z 1 1=s*d := sca (congrArg (fun p => p.2.2) sh)
      have sa : z 0 0=s*a := mul_comm _ _
      have dv (τ : Perm) : D ∣ transProd z τ := by
        rw [show transProd z τ = a^3*transProd g (κ*τ*ρ.symm) from scaled_product g ρ κ τ a]
        exact mul_dvd_mul_left _ (content_dvd _ _)
      have score : z 0 1*z 1 0*z 2 2=K*D := by
        change transProd z (Equiv.swap 0 1)=K*D
        rw [show transProd z (Equiv.swap 0 1)=a^3*transProd g σ by
          rw [scaled_product,inv.crossed]]
        have e : K*(transversalContent g:ℤ)=transProd g σ := Int.ediv_mul_cancel (content_dvd g σ)
        unfold D
        rw [←e]
        ring
      have row : (z 2 1)^3-(z 2 0)^3=(b^3-a^3)*s^3 := by
        have e := rectangle hg.1 ρ κ a 2 0 1 0
        change (z 2 1)^3+(z 0 0)^3=(z 2 0)^3+(z 0 1)^3 at e
        rw [sa,sb] at e
        linear_combination e
      have col : (z 1 2)^3-(z 0 2)^3=(c^3-a^3)*s^3 := by
        have e := rectangle hg.1 ρ κ a 1 0 2 0
        change (z 1 2)^3+(z 0 0)^3=(z 1 0)^3+(z 0 2)^3 at e
        rw [sa,sc] at e
        linear_combination e
      have la : a∣L := ⟨b*c*d,by unfold L; ring⟩
      have lb : b∣L := ⟨a*c*d,by unfold L; ring⟩
      have lc : c∣L := ⟨a*b*d,by unfold L; ring⟩
      have ld : d∣L := ⟨a*b*c,by unfold L; ring⟩
      exact grid_to_supported_chart S pos gp sp lp ab ac hg.2.1
        sa sb sc sd la lb lc ld dv row col (rectangle hg.1 ρ κ a 2 0 2 0) score
    · intro g hg t ht eq
      apply normalize_inj hg.1 ht.1
      have back (u : Grid ℤ) (hu : u ∈ candidates) (i j : Fin 3) :
          q u (ρ.symm i) (κ.symm j)/q u (ρ.symm 0) (κ.symm 0)=
            WholeSquareProjectiveUniform.normalize u i j := by
        have s0 : (turned u ρ κ 0 0:ℚ)≠0 := by exact_mod_cast (hu.1.2.1 (ρ 0) (κ 0)).ne'
        unfold q WholeSquareProjectiveUniform.normalize
        push_cast
        simp only [turned,Equiv.apply_symm_apply] at s0 ⊢
        rw [div_div_div_cancel_right₀ s0,mul_div_mul_left _ _ a0]
      funext i j
      rw [←back g hg.1 i j,←back t ht.1 i j,eq]
  · have e : shapeSlice S σ ρ κ w = ∅ := Set.not_nonempty_iff_eq_empty.mp ne
    rw [e]
    exact Set.finite_empty

def supportedGrids (S : Finset ℕ) (T : Set ℚ) : Set (Grid ℤ) :=
  {g ∈ candidates | ∃ σ ρ κ, Inversion σ ρ κ ∧
    Supported S (projectiveCoordinate g σ) ∧ straightRatio g ρ κ ∈ T}

theorem finite_supported_nonidentity (curves : FibreFinite)
    (abelian : FixedPrimeAbelianFiniteness) (S : Finset ℕ) {T : Set ℚ} (ft : T.Finite) :
    (supportedGrids S T).Finite := by
  classical
  let M := ⋃ r ∈ T ∩ Set.Ioo 0 1,
    (fun p : ℚ × ℚ => (p.1,p.2,r*p.1*p.2)) '' fibre r
  have fm : M.Finite :=
    (ft.inter_of_left _).biUnion fun r hr => (curves r hr.2.1 hr.2.2).image _
  let slices := ⋃ o : Perm × Perm × Perm, ⋃ _h : Inversion o.1 o.2.1 o.2.2,
    ⋃ w ∈ M, shapeSlice S o.1 o.2.1 o.2.2 w
  have fs : slices.Finite := Set.finite_iUnion fun o => Set.finite_iUnion fun h =>
    fm.biUnion fun w _ => finite_shape_slice abelian S h w
  apply fs.subset
  rintro g ⟨hg,σ,ρ,κ,inv,ks,rt⟩
  obtain ⟨rp,rl,mem⟩ := corner_fibre hg inv
  refine Set.mem_iUnion.mpr ⟨(σ,ρ,κ),Set.mem_iUnion.mpr ⟨inv,?_⟩⟩
  exact Set.mem_iUnion₂.mpr ⟨cornerRatios g ρ κ,
    Set.mem_iUnion₂.mpr ⟨straightRatio g ρ κ,⟨rt,rp,rl⟩,mem⟩,⟨hg,ks,rfl⟩⟩

#print axioms reduced_section_dvd
#print axioms finite_supported_chart
#print axioms grid_to_supported_chart
#print axioms every_inversion
#print axioms ratio_den_support
#print axioms finite_shape_slice
#print axioms finite_supported_nonidentity

end OMA.SemiMagicCubes.WholeSquareProjectiveSupportFiniteness
