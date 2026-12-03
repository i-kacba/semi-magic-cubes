import WholeSquareSexticHeightFloor
import WholeSquareProjectiveTransversalSeparation

/-! The mixed step bound in each ordered complementary rectangle, at the
one common normalization of all six transversal products. -/
namespace OMA.SemiMagicCubes.WholeSquarePivotWeight

open ResearchClaims WholeSquareCanonicalPrimitive WholeSquareProjectiveTransversalFiniteness
open WholeSquareProjectiveTransversalGrowth WholeSquarePhysicalTransversalBridge
open WholeSquareSexticHeightFloor (smallerArm largerArm lowerMiddle identityWeight arm_interval)

abbrev Cell := Fin 3 × Fin 3

/-- In the first two positions are the complementary indices in increasing order. -/
def order : Fin 3 → Perm := ![Equiv.addRight 1, rightSwap, 1]

def chart {R : Type} (g : Grid R) (p : Cell) : Grid R :=
  fun i j => g (order p.1 i) (order p.2 j)

def perm (p : Cell) (σ : Perm) : Perm := order p.2 * σ * (order p.1).symm

def diagonal (g : Grid ℤ) (p : Cell) := score g (perm p 1)
def crossed (g : Grid ℤ) (p : Cell) := score g (perm p leftSwap)
def relativeGcd (g : Grid ℤ) (p : Cell) := (diagonal g p).gcd (crossed g p)
def numerator (g : Grid ℤ) (p : Cell) := diagonal g p / relativeGcd g p
def weight (g : Grid ℤ) (p : Cell) := numerator g p * diagonal g p
def minimumWeight (g : Grid ℤ) := (Finset.univ.image (weight g)).min' (Finset.univ_nonempty.image _)

private theorem complement_lt (i : Fin 3) : order i 0 < order i 1 := by
  fin_cases i <;> decide

private theorem last_eq (i : Fin 3) : order i 2 = i := by
  fin_cases i <;> decide

private theorem covers_last (i : Fin 3) : order i 1 = 2 ∨ order i 2 = 2 := by
  fin_cases i <;> decide

theorem reindexed_product (g : Grid ℤ) (p : Cell) (σ : Perm) :
    transProd (chart g p) σ = transProd g (perm p σ) := by
  let t (i : Fin 3) := g i (perm p σ i)
  have eq (i : Fin 3) : t (order p.1 i)=chart g p i (σ i) := by
    simp [t,chart,perm,Equiv.Perm.mul_apply]
  simpa only [Fin.prod_univ_three,eq,transProd,t] using Equiv.prod_comp (order p.1) t

theorem score_pair {g : Grid ℤ} (hg : SortedRootGrid g) (p : Cell) :
    (transversalContent g:ℤ)*(diagonal g p:ℤ) = a (chart g p)*d (chart g p)*Z (chart g p) ∧
      (transversalContent g:ℤ)*(crossed g p:ℤ) = b (chart g p)*c (chart g p)*Z (chart g p) := by
  have l := score_product hg (perm p 1)
  have r := score_product hg (perm p leftSwap)
  rw [←reindexed_product] at l r
  exact ⟨l,r⟩

theorem relative_exact {g : Grid ℤ} (hg : SortedRootGrid g) (p : Cell) :
    Int.gcd (a (chart g p)*d (chart g p)*Z (chart g p)) (b (chart g p)*c (chart g p)*Z (chart g p)) =
      transversalContent g*relativeGcd g p := by
  obtain ⟨q,r⟩ := score_pair hg p
  rw [←q,←r]
  simp [Int.gcd,relativeGcd,Int.natAbs_mul,Nat.gcd_mul_left]

theorem edge_charts :
    ∀ σ τ : Perm, (∃ i : Fin 3, σ i=τ i) → σ≠τ →
      ∃ p : Cell, (perm p 1=σ ∧ perm p leftSwap=τ) ∨ (perm p 1=τ ∧ perm p leftSwap=σ) := by
  decide

theorem diagonal_lt_crossed {g : Grid ℤ} (hg : SortedRootGrid g) (p : Cell) :
    diagonal g p < crossed g p := by
  let v := chart g p
  have eq : a v^3+d v^3=b v^3+c v^3 :=
    (AxialSearch.rectangle hg (order p.1 0) (order p.1 1) (order p.2 0) (order p.2 1)).trans
      (add_comm _ _)
  have ab : a v < b v := hg.2.2.1 _ (complement_lt p.2)
  have ac : a v < c v := hg.2.2.2.1 _ (complement_lt p.1)
  have det := (WholeSquareUniformGap.minor (hg.2.1 _ _) (hg.2.1 _ _) ab ac eq).1
  have zp : 0 < Z v := hg.2.1 _ _
  have cmp := mul_lt_mul_of_pos_right (sub_pos.mp det) zp
  change a (chart g p)*d (chart g p)*Z (chart g p) <
    b (chart g p)*c (chart g p)*Z (chart g p) at cmp
  obtain ⟨l,r⟩ := score_pair hg p
  rw [←l,←r] at cmp
  exact_mod_cast (mul_lt_mul_iff_right₀ (WholeSquareProjectiveTransversalFiniteness.content_pos hg.2.1)).mp cmp

private theorem ratio_eq {g : Grid ℤ} (hg : SortedRootGrid g) (p : Cell) :
    (numerator g p:ℤ)*(b (chart g p)*c (chart g p)) =
      ((crossed g p / relativeGcd g p:ℕ):ℤ)*(a (chart g p)*d (chart g p)) := by
  let G := transversalContent g
  let K := diagonal g p
  let P := crossed g p
  let q := relativeGcd g p
  let v := chart g p
  have kp : 0 < K := score_pos hg _
  have qp : 0 < q := Nat.gcd_pos_of_pos_left _ kp
  have kd : numerator g p*q=K := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have pd : (P/q)*q=P := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have kd' : (numerator g p:ℤ)*(q:ℤ)=(K:ℤ) := by exact_mod_cast kd
  have pd' : ((P/q:ℕ):ℤ)*(q:ℤ)=(P:ℤ) := by exact_mod_cast pd
  obtain ⟨l,r⟩ := score_pair hg p
  change (G:ℤ)*(K:ℤ)=a v*d v*Z v at l
  change (G:ℤ)*(P:ℤ)=b v*c v*Z v at r
  change (numerator g p:ℤ)*(b v*c v)=((P/q:ℕ):ℤ)*(a v*d v)
  have z : 0 < Z v := hg.2.1 _ _
  have q0 : (q:ℤ)≠0 := by exact_mod_cast qp.ne'
  apply mul_right_cancel₀ (mul_ne_zero z.ne' q0)
  linear_combination
    (q:ℤ)*((numerator g p:ℤ)*(-r)+((P/q:ℕ):ℤ)*l)+(G:ℤ)*(P:ℤ)*kd'-(G:ℤ)*(K:ℤ)*pd'

private theorem numerator_pos {g : Grid ℤ} (hg : SortedRootGrid g) (p : Cell) : 0 < numerator g p := by
  have eq : numerator g p*relativeGcd g p=diagonal g p :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have pos : 0 < diagonal g p := score_pos hg _
  rw [←eq] at pos
  exact Nat.pos_of_mul_pos_right pos

theorem mixed_quotient {g : Grid ℤ} (hg : SortedRootGrid g) (p : Cell) :
    let v := chart g p
    ∃ J : ℤ, 0 < J ∧ (weight g p:ℤ)*b v*c v*WholeSquarePhysicalTransversalBridge.verticalStep v*WholeSquarePhysicalTransversalBridge.horizontalStep v = d v*Z v*J := by
  let v := chart g p
  let G : ℤ := transversalContent g
  let n : ℤ := numerator g p
  let m : ℤ := (crossed g p / relativeGcd g p : ℕ)
  let K : ℤ := diagonal g p
  let A := n*a v*b v*c v
  have eq : n*(b v*c v)=m*(a v*d v) := ratio_eq hg p
  have dv (σ : Perm) : G ∣ transProd v σ := by
    rw [reindexed_product]
    exact content_dvd g _
  let S := rightSwap
  let R := leftSwap
  have x : G ∣ A*(f v*i v) := by
    have t := (dv S).mul_left (n*b v*c v)
    change G ∣ (n*b v*c v)*(a v*f v*i v) at t
    convert t using 1
    dsimp [A]
    ring
  have y : G ∣ A*(f v*h v) := by
    have t := (dv (R*S)).mul_left (n*a v*c v)
    change G ∣ (n*a v*c v)*(b v*f v*h v) at t
    convert t using 1
    dsimp [A]
    ring
  have z : G ∣ A*(e v*i v) := by
    have t := (dv (S*R)).mul_left (n*a v*b v)
    change G ∣ (n*a v*b v)*(e v*c v*i v) at t
    convert t using 1
    dsimp [A]
    ring
  have t : G ∣ A*(e v*h v) := by
    have t0 := (dv (Equiv.swap 0 2)).mul_left (m*a v^2)
    change G ∣ (m*a v^2)*(e v*d v*h v) at t0
    convert t0 using 1
    dsimp [A]
    linear_combination (a v*e v*h v)*eq
  have expansion : A*WholeSquarePhysicalTransversalBridge.verticalStep v*WholeSquarePhysicalTransversalBridge.horizontalStep v =
      (A*(f v*i v)-A*(f v*h v))-(A*(e v*i v)-A*(e v*h v)) := by
    unfold WholeSquarePhysicalTransversalBridge.verticalStep WholeSquarePhysicalTransversalBridge.horizontalStep
    ring
  have div : G ∣ A*WholeSquarePhysicalTransversalBridge.verticalStep v*WholeSquarePhysicalTransversalBridge.horizontalStep v := by
    rw [expansion]
    exact dvd_sub (dvd_sub x y) (dvd_sub z t)
  obtain ⟨J,hJ⟩ := div
  have prod : G*K=a v*d v*Z v := (score_pair hg p).1
  have ap : 0 < a v := hg.2.1 _ _
  have dp : 0 < d v := hg.2.1 _ _
  have bp : 0 < b v := hg.2.1 _ _
  have cp : 0 < c v := hg.2.1 _ _
  have zp : 0 < Z v := hg.2.1 _ _
  have u : 0 < WholeSquarePhysicalTransversalBridge.verticalStep v := sub_pos.mpr (hg.2.2.2.1 _ (complement_lt p.1))
  have w : 0 < WholeSquarePhysicalTransversalBridge.horizontalStep v := sub_pos.mpr (hg.2.2.1 _ (complement_lt p.2))
  have np : 0 < n := by
    change 0 < (numerator g p:ℤ)
    exact_mod_cast numerator_pos hg p
  have kp : 0 < K := by
    change 0 < (score g (perm p 1):ℤ)
    exact_mod_cast score_pos hg (perm p 1)
  have out : n*K*b v*c v*WholeSquarePhysicalTransversalBridge.verticalStep v*WholeSquarePhysicalTransversalBridge.horizontalStep v=d v*Z v*J := by
    apply mul_left_cancel₀ ap.ne'
    dsimp [A] at hJ
    linear_combination K*hJ+J*prod
  have positive : 0 < n*K*b v*c v*WholeSquarePhysicalTransversalBridge.verticalStep v*WholeSquarePhysicalTransversalBridge.horizontalStep v := by positivity
  refine ⟨J,pos_of_mul_pos_right (out ▸ positive) (mul_pos dp zp).le,?_⟩
  simpa only [weight,Nat.cast_mul] using out

theorem mixed_height_all {g : Grid ℤ} (hg : SortedRootGrid g) (p : Cell) :
    let v := chart g p
    d v*Z v*(f v*i v)^2 < (weight g p:ℤ)*(b v*c v)^4 := by
  let v := chart g p
  change d v*Z v*(f v*i v)^2 < (weight g p:ℤ)*(b v*c v)^4
  have pos (i j : Fin 3) : 0 < v i j := hg.2.1 _ _
  have fi : e v < f v := hg.2.2.2.1 _ (complement_lt p.1)
  have hi : h v < i v := hg.2.2.1 _ (complement_lt p.2)
  have vc : f v^3-e v^3=c v^3-a v^3 := by
    change g (order p.1 1) (order p.2 2)^3-g (order p.1 0) (order p.2 2)^3 =
      g (order p.1 1) (order p.2 0)^3-g (order p.1 0) (order p.2 0)^3
    linear_combination AxialSearch.rectangle hg (order p.1 1) (order p.1 0) (order p.2 2) (order p.2 0)
  have hc : i v^3-h v^3=b v^3-a v^3 := by
    change g (order p.1 2) (order p.2 1)^3-g (order p.1 2) (order p.2 0)^3 =
      g (order p.1 0) (order p.2 1)^3-g (order p.1 0) (order p.2 0)^3
    linear_combination AxialSearch.rectangle hg (order p.1 2) (order p.1 0) (order p.2 1) (order p.2 0)
  have x : WholeSquarePhysicalTransversalBridge.verticalStep v*f v^2 < c v^3 := by
    have h := (WholeSquareFarArmSteps.gap_bounds (pos 0 2) fi).1
    change WholeSquarePhysicalTransversalBridge.verticalStep v*f v^2 < f v^3-e v^3 at h
    linarith only [h,vc,pow_pos (pos 0 0) 3]
  have y : WholeSquarePhysicalTransversalBridge.horizontalStep v*i v^2 < b v^3 := by
    have step := (WholeSquareFarArmSteps.gap_bounds (pos 2 0) hi).1
    change WholeSquarePhysicalTransversalBridge.horizontalStep v*i v^2 < i v^3-h v^3 at step
    linarith only [step,hc,pow_pos (pos 0 0) 3]
  have xp : 0 < WholeSquarePhysicalTransversalBridge.verticalStep v*f v^2 := mul_pos (sub_pos.mpr fi) (sq_pos_of_pos (pos 1 2))
  have yp : 0 < WholeSquarePhysicalTransversalBridge.horizontalStep v*i v^2 := mul_pos (sub_pos.mpr hi) (sq_pos_of_pos (pos 2 1))
  have wp : 0 < (weight g p:ℤ)*b v*c v := by
    have w : 0 < (weight g p:ℤ) := by
      exact_mod_cast Nat.mul_pos (numerator_pos hg p) (score_pos hg (perm p 1))
    exact mul_pos (mul_pos w (pos 0 1)) (pos 1 0)
  obtain ⟨J,Jp,Jv⟩ := mixed_quotient hg p
  have basic : d v*Z v ≤ (weight g p:ℤ)*b v*c v*WholeSquarePhysicalTransversalBridge.verticalStep v*WholeSquarePhysicalTransversalBridge.horizontalStep v := by
    rw [Jv]
    exact le_mul_of_one_le_right (mul_pos (pos 1 1) (pos 2 2)).le (by omega)
  calc
    _ ≤ ((weight g p:ℤ)*b v*c v*WholeSquarePhysicalTransversalBridge.verticalStep v*WholeSquarePhysicalTransversalBridge.horizontalStep v)*(f v*i v)^2 :=
      mul_le_mul_of_nonneg_right basic (sq_nonneg _)
    _ = ((weight g p:ℤ)*b v*c v)*((WholeSquarePhysicalTransversalBridge.verticalStep v*f v^2)*(WholeSquarePhysicalTransversalBridge.horizontalStep v*i v^2)) := by ring
    _ < ((weight g p:ℤ)*b v*c v)*(c v^3*b v^3) :=
      mul_lt_mul_of_pos_left (mul_lt_mul'' x y xp.le yp.le) wp
    _ = _ := by ring

private theorem pair_prod (x y : ℤ) : min x y*max x y=x*y := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,mul_comm]

private theorem pair_cube (x y : ℤ) : (min x y)^3+(max x y)^3=x^3+y^3 := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,add_comm]

def centre (g : Grid ℤ) (p : Cell) := min (d (chart g p)) (Z (chart g p))

/-- In every chart the last row/column pair contains the true maximum.
Which diagonal carries it determines the direction of the interval. -/
theorem all_pivot_interval {g : Grid ℤ} (hg : SortedRootGrid g) (p : Cell) :
    let v := chart g p
    ((max (d v) (Z v)=Z g ∧ centre g p^3+Z g^2 < smallerArm v^3) ∨
      (largerArm v=Z g ∧ smallerArm v^3+Z g^2 < centre g p^3)) ∧
      Z g^3*centre g p*smallerArm v^2 < 2*(weight g p:ℤ)*(b v*c v)^4 := by
  let v := chart g p
  let δ := centre g p
  let U := smallerArm v
  let z := Z g
  let D := max (d v) (Z v)
  let M := largerArm v
  have zp : 0 < z := hg.2.1 2 2
  have δp : 0 < δ := lt_min (hg.2.1 _ _) (hg.2.1 _ _)
  have up : 0 < U := lt_min (hg.2.1 _ _) (hg.2.1 _ _)
  have mp : 0 < M := (hg.2.1 (order p.1 1) (order p.2 2)).trans_le (le_max_left _ _)
  have dp : 0 < D := (hg.2.1 (order p.1 1) (order p.2 1)).trans_le (le_max_left _ _)
  have mx (i j : Fin 3) : v i j ≤ z :=
    ((hg.2.2.2.1 _).monotone (Fin.le_last _)).trans ((hg.2.2.1 _).monotone (Fin.le_last _))
  have dz : D ≤ z := max_le (mx 1 1) (mx 2 2)
  have mz : M ≤ z := max_le (mx 1 2) (mx 2 1)
  have either : D=z ∨ M=z := by
    rcases covers_last p.1 with h|h <;> rcases covers_last p.2 with j|j
    · exact Or.inl (le_antisymm dz (show z ≤ max (v 1 1) (v 2 2) by
        have q : v 1 1=z := by simp [v,chart,z,Z,h,j]
        exact q.symm.le.trans (le_max_left _ _)))
    · exact Or.inr (le_antisymm mz (show z ≤ max (v 1 2) (v 2 1) by
        have q : v 1 2=z := by simp [v,chart,z,Z,h,j]
        exact q.symm.le.trans (le_max_left _ _)))
    · exact Or.inr (le_antisymm mz (show z ≤ max (v 1 2) (v 2 1) by
        have q : v 2 1=z := by simp [v,chart,z,Z,h,j]
        exact q.symm.le.trans (le_max_right _ _)))
    · exact Or.inl (le_antisymm dz (show z ≤ max (v 1 1) (v 2 2) by
        have q : v 2 2=z := by simp [v,chart,z,Z,h,j]
        exact q.symm.le.trans (le_max_right _ _)))
  have distinct : D≠M := by
    have inj : v.Injective2 := by
      intro i j k l he
      obtain ⟨x,y⟩ := hg.1 he
      exact ⟨(order p.1).injective x,(order p.2).injective y⟩
    intro eq
    change max (v 1 1) (v 2 2)=max (v 1 2) (v 2 1) at eq
    rcases max_choice (v 1 1) (v 2 2) with hu|hu <;>
      rcases max_choice (v 1 2) (v 2 1) with hw|hw <;>
      rw [hu,hw] at eq <;> have q := inj eq <;> omega
  have sum : δ^3+D^3=U^3+M^3 := by
    change (min (d v) (Z v))^3+(max (d v) (Z v))^3 =
      (min (f v) (i v))^3+(max (f v) (i v))^3
    rw [pair_cube,pair_cube]
    exact (AxialSearch.rectangle hg (order p.1 1) (order p.1 2) (order p.2 1) (order p.2 2)).trans
      (add_comm _ _)
  have bound := mixed_height_all hg p
  change d v*Z v*(f v*i v)^2 < (weight g p:ℤ)*(b v*c v)^4 at bound
  have exp : δ*D*(U*M)^2 < (weight g p:ℤ)*(b v*c v)^4 := by
    change (min (d v) (Z v)*max (d v) (Z v))*
      (min (f v) (i v)*max (f v) (i v))^2 < _
    rwa [pair_prod,pair_prod]
  change ((D=z ∧ δ^3+z^2 < U^3) ∨ (M=z ∧ U^3+z^2 < δ^3)) ∧
    z^3*δ*U^2 < 2*(weight g p:ℤ)*(b v*c v)^4
  have cb := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  rcases either with eq|eq
  · have zm : M < z := lt_of_le_of_ne mz (fun e => distinct (eq.trans e.symm))
    have gap := (WholeSquareFarArmSteps.gap_bounds mp zm).1
    have step := mul_le_mul_of_nonneg_right (show 1 ≤ z-M by omega) (sq_nonneg z)
    rw [eq] at sum exp
    refine ⟨Or.inl ⟨eq,by linarith only [gap,step,sum]⟩,?_⟩
    have u3 : U^3 ≤ M^3 := cb.monotone ((min_le_left _ _).trans (le_max_left _ _))
    have c : z^3 < 2*M^3 := by linarith only [sum,u3,pow_pos δp 3]
    have m : z^2 < 2*M^2 := by
      apply lt_of_mul_lt_mul_right (a:=z) _ zp.le
      have p := mul_le_mul_of_nonneg_left mz (show 0 ≤ 2*M^2 by positivity)
      linarith only [c,p]
    have m' := mul_lt_mul_of_pos_left m (show 0 < δ*z*U^2 by positivity)
    linear_combination (norm := (ring_nf; omega)) m'+2*exp
  · have zd : D < z := lt_of_le_of_ne dz (fun e => distinct (e.trans eq.symm))
    have gap := (WholeSquareFarArmSteps.gap_bounds dp zd).1
    have step := mul_le_mul_of_nonneg_right (show 1 ≤ z-D by omega) (sq_nonneg z)
    rw [eq] at sum exp
    refine ⟨Or.inr ⟨eq,by linarith only [gap,step,sum]⟩,?_⟩
    have d3 : δ^3 ≤ D^3 := cb.monotone ((min_le_left _ _).trans (le_max_left _ _))
    have c : z^3 < 2*D^3 := by linarith only [sum,d3,pow_pos up 3]
    have m : z < 2*D := by
      apply lt_of_mul_lt_mul_right (a:=z^2) _ (sq_nonneg z)
      have q := pow_le_pow_left₀ dp.le dz 2
      have p := mul_le_mul_of_nonneg_left q (show 0 ≤ 2*D by positivity)
      linarith only [c,p]
    have m' := mul_lt_mul_of_pos_left m (show 0 < δ*U^2*z^2 by positivity)
    linear_combination (norm := (ring_nf; omega)) m'+2*exp

theorem minimum_attained (g : Grid ℤ) : ∃ p : Cell, minimumWeight g=weight g p := by
  obtain ⟨p,_,hp⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image (weight g)) _)
  exact ⟨p,hp.symm⟩

theorem minimum_le (g : Grid ℤ) (p : Cell) : minimumWeight g ≤ weight g p :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩)

theorem geometric_lower {g : Grid ℤ} (hg : SortedRootGrid g) :
    ∃ p : Cell, minimumWeight g=weight g p ∧
      Z g^3*centre g p*smallerArm (chart g p)^2 < 2*(minimumWeight g:ℤ)*
        (b (chart g p)*c (chart g p))^4 := by
  obtain ⟨p,hp⟩ := minimum_attained g
  exact ⟨p,hp,by rw [hp]; exact (all_pivot_interval hg p).2⟩

theorem identity_le_min {g : Grid ℤ} (hg : SortedRootGrid g) : score g 1 ≤ minimumWeight g := by
  obtain ⟨p,hp⟩ := minimum_attained g
  have h : diagonal g p ≤ weight g p := by
    unfold weight
    exact Nat.le_mul_of_pos_left _ (numerator_pos hg p)
  rw [hp]
  apply le_trans _ h
  change score g 1 ≤ score g (perm p 1)
  by_cases e : perm p 1=1
  · rw [e]
  · exact (adjacent_minimum hg).1.le.trans ((adjacent_minimum hg).2.1 _ e)

theorem identity_of_pivot (p : Cell) : perm p 1=1 ↔ p.1=p.2 := by
  obtain ⟨r,c⟩ := p
  fin_cases r <;> fin_cases c <;> decide

theorem minimum_le_identity_square (g : Grid ℤ) : minimumWeight g ≤ (score g 1)^2 := by
  let p : Cell := (2,2)
  have e : perm p 1=1 := (identity_of_pivot p).mpr rfl
  calc _ ≤ weight g p := minimum_le g p
    _ = numerator g p*score g 1 := by unfold weight diagonal; rw [e]
    _ ≤ _ := by
      rw [pow_two]
      apply Nat.mul_le_mul_right
      unfold numerator diagonal
      rw [e]
      exact Nat.div_le_self _ _

theorem away_from_identity {g : Grid ℤ} (hg : SortedRootGrid g) (p : Cell) (off : p.1≠p.2) :
    adjacentMin g ≤ weight g p := by
  have h := (adjacent_minimum hg).2.1 (perm p 1) (fun eq => off ((identity_of_pivot p).mp eq))
  exact h.trans (Nat.le_mul_of_pos_left _ (numerator_pos hg p))

theorem finite_off_diagonal_minimum
    (curves : WholeSquareCanonicalFibres.FibreFinite)
    (abelian : WholeSquareCanonicalAbelianIntegral.AbelianIntegralFiniteness) (B : ℕ) :
    {g ∈ WholeSquarePrimitiveFiniteness.candidates | minimumWeight g ≤ B ∧
      ∃ p : Cell, p.1≠p.2 ∧ minimumWeight g=weight g p}.Finite := by
  apply (finite_bounded_projective_nonidentity curves abelian (B:ℤ)).subset
  rintro g ⟨hg,hB,p,off,eq⟩
  obtain ⟨_,_,σ,ne,es⟩ := adjacent_minimum hg.1
  have cap := (away_from_identity hg.1 p off).trans (eq ▸ hB)
  rw [es] at cap
  refine ⟨hg,σ,ne,?_⟩
  rw [←score_eq hg.1]
  exact_mod_cast cap

private theorem product_le_centre {g : Grid ℤ} (hg : SortedRootGrid g) (p : Cell) :
    b (chart g p)*c (chart g p) ≤ d (chart g p)^2 := by
  let v := chart g p
  have vb : b v ≤ d v := (hg.2.2.2.1 _ (complement_lt p.1)).le
  have vc : c v ≤ d v := (hg.2.2.1 _ (complement_lt p.2)).le
  rw [pow_two]
  exact mul_le_mul vb vc (hg.2.1 _ _).le (hg.2.1 _ _).le

/-- The centre and both arms belong to the same chart as the minimal weight. -/
theorem cutoff_at_minimum {g : Grid ℤ} (hg : SortedRootGrid g) (p : Cell) {B I : ℤ}
    (bp : 0 < B) (hmin : weight g p=minimumWeight g) (cap : (minimumWeight g:ℤ) ≤ B)
    (ord : d (chart g p) ≤ Z (chart g p))
    (large : Z g ≤ 2*smallerArm (chart g p)) (low : d (chart g p)^3 ≤ I*Z g^2) :
    Z g < 8^3*B^3*I^7 := by
  let v := chart g p
  let z := Z g
  let U := smallerArm v
  let D := d v
  have zp : 0 < z := hg.2.1 2 2
  have dp : 0 < D := hg.2.1 _ _
  have bcp : 0 < b v*c v := mul_pos (hg.2.1 _ _) (hg.2.1 _ _)
  have exp := (all_pivot_interval hg p).2
  unfold centre at exp
  rw [min_eq_left ord,hmin] at exp
  change z^3*D*U^2 < 2*(minimumWeight g:ℤ)*(b v*c v)^4 at exp
  have pow := pow_le_pow_left₀ bcp.le (product_le_centre hg p) 4
  have area : (b v*c v)^4 ≤ D^8 := pow.trans_eq (by ring)
  have ex : z^3*D*U^2 < 2*B*D^8 := by
    refine exp.trans_le ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left cap (by decide)) area (pow_nonneg bcp.le 4)
      (by positivity)
  have sq := pow_le_pow_left₀ zp.le large 2
  have x := mul_le_mul_of_nonneg_left sq (show 0 ≤ z^3*D by positivity)
  change z^3*D*z^2 ≤ z^3*D*(2*U)^2 at x
  have y : z^5 < 8*B*D^7 := by
    apply (mul_lt_mul_iff_left₀ dp).mp
    have h := x.trans_lt (show z^3*D*(2*U)^2 < (8*B*D^7)*D by
      linear_combination (norm := (ring_nf; omega)) 4*ex)
    linear_combination (norm := (ring_nf; omega)) h
  have h := pow_lt_pow_left₀ y (pow_nonneg zp.le 5) (by decide : 3≠0)
  have d7 := pow_le_pow_left₀ (pow_nonneg dp.le 3) low 7
  change (D^3)^7 ≤ (I*z^2)^7 at d7
  have z15 : z^15 < (8^3*B^3*I^7)*z^14 := by
    calc
      _ = (z^5)^3 := by ring
      _ < _ := h
      _ = (8^3*B^3)*(D^3)^7 := by ring
      _ ≤ (8^3*B^3)*(I*z^2)^7 := mul_le_mul_of_nonneg_left d7 (by positivity)
      _ = _ := by ring
  change z < 8^3*B^3*I^7
  apply (mul_lt_mul_iff_left₀ (pow_pos zp 14)).mp
  linear_combination (norm := (ring_nf; omega)) z15

/-- A sublinear comparison in the escape regime, retaining the actual
smaller arm. The numerator and the centre are from the native chart. -/
theorem separation_weight_budget {g : Grid ℤ} (hg : SortedRootGrid g) :
    Z g^3*(adjacentMin g:ℤ)^7 <
      4*identityWeight g*(score g 1:ℤ)^7*smallerArm g^5 := by
  let z := Z g
  let S : ℤ := adjacentMin g
  let K : ℤ := score g 1
  let U := smallerArm g
  let L := lowerMiddle g
  let D := d g
  let N := identityWeight g
  have zp : 0 < z := hg.2.1 2 2
  have up : 0 < U := lt_min (hg.2.1 1 2) (hg.2.1 2 1)
  have dp : 0 < D := hg.2.1 1 1
  have lp : 0 < L := lt_min (hg.2.1 0 1) (hg.2.1 1 0)
  have sp : 0 < S := by
    change 0 < (adjacentMin g:ℤ)
    exact_mod_cast (score_pos hg 1).trans (adjacent_minimum hg).1
  have np : 0 ≤ N := by unfold N identityWeight; positivity
  have sep := (WholeSquareProjectiveTransversalSeparation.separation_window hg).1
  have le : D*S ≤ K*U := by
    have h : (adjacentMin g:ℚ) ≤ (score g 1:ℚ)*
        WholeSquareProjectiveTransversalSeparation.rightSeparation g :=
      sep.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    unfold WholeSquareProjectiveTransversalSeparation.rightSeparation at h
    rw [←mul_div_assoc,le_div_iff₀ (show (0:ℚ)<g 1 1 by exact_mod_cast dp)] at h
    have out : (S:ℚ)*(D:ℚ) ≤ (K:ℚ)*(U:ℚ) := by
      simpa only [S,D,K,U,smallerArm,Int.cast_min,Int.cast_natCast] using h
    simpa only [mul_comm D S] using (show S*D ≤ K*U by exact_mod_cast out)
  have r := arm_interval hg
  have lo : z^3*U^2 < 4*N*D^7 := by
    refine r.2.2.2.2.2.2.2.2.trans_le ?_
    have u := pow_le_pow_left₀ lp.le r.2.1.le 4
    calc 4*N*D^3*L^4 ≤ (4*N*D^3)*D^4 :=
      mul_le_mul_of_nonneg_left u (by positivity)
      _ = _ := by ring
  have h := mul_lt_mul_of_pos_right lo (pow_pos sp 7)
  have s := pow_le_pow_left₀ (mul_nonneg dp.le sp.le) le 7
  have b : (4*N*D^7)*S^7 ≤ (4*N)*(K*U)^7 := by
    calc _ = (4*N)*(D*S)^7 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left s (by positivity)
  have out := h.trans_le b
  change z^3*S^7 < 4*N*K^7*U^5
  apply (mul_lt_mul_iff_left₀ (pow_pos up 2)).mp
  linear_combination (norm := (ring_nf; omega)) out

theorem global_lower_budget {g : Grid ℤ} (hg : SortedRootGrid g) :
    (adjacentMin g:ℤ)^7 < 4*(minimumWeight g:ℤ)^9*Z g^2 := by
  let k : ℤ := score g 1
  let M : ℤ := minimumWeight g
  let U := smallerArm g
  let z := Z g
  have zp : 0 < z := hg.2.1 2 2
  have kp : 0 ≤ k := Int.natCast_nonneg _
  have mp : 0 ≤ M := Int.natCast_nonneg _
  have up : 0 ≤ U := le_min (hg.2.1 1 2).le (hg.2.1 2 1).le
  have uz : U ≤ z := (min_le_left _ _).trans (hg.2.2.2.1 2 (by decide : (1:Fin 3)<2)).le
  have km : k ≤ M := by
    change (score g 1:ℤ) ≤ (minimumWeight g:ℤ)
    exact_mod_cast identity_le_min hg
  have n : ((leftRatio g).num.natAbs:ℤ) ≤ k := by
    change ((leftRatio g).num.natAbs:ℤ) ≤ (score g 1:ℤ)
    exact_mod_cast Nat.le_of_dvd (score_pos hg 1) (show (leftRatio g).num.natAbs ∣ score g 1 from
      ⟨leftDepth g,(actual_depths hg).1.trans (Nat.mul_comm _ _)⟩)
  have w : identityWeight g*(score g 1:ℤ)^7 ≤ k^9 := by
    unfold identityWeight
    change (((leftRatio g).num.natAbs:ℤ)*k)*k^7 ≤ k^9
    calc
      _ = ((leftRatio g).num.natAbs:ℤ)*k^8 := by ring
      _ ≤ k*k^8 := mul_le_mul_of_nonneg_right n (pow_nonneg kp 8)
      _ = _ := by ring
  have w' := w.trans (pow_le_pow_left₀ kp km 9)
  have h := (separation_weight_budget hg).trans_le (show
    4*identityWeight g*(score g 1:ℤ)^7*U^5 ≤ (4*M^9)*z^5 by
    calc
      _ = (4*(identityWeight g*(score g 1:ℤ)^7))*U^5 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left w' (by decide))
        (pow_le_pow_left₀ up uz 5) (pow_nonneg up 5) (mul_nonneg (by decide) (pow_nonneg mp 9)))
  change (adjacentMin g:ℤ)^7 < 4*M^9*z^2
  apply (mul_lt_mul_iff_left₀ (pow_pos zp 3)).mp
  change z^3*(adjacentMin g:ℤ)^7 < (4*M^9)*z^5 at h
  linear_combination (norm := (ring_nf; omega)) h

#print axioms relative_exact
#print axioms edge_charts
#print axioms diagonal_lt_crossed
#print axioms mixed_quotient
#print axioms mixed_height_all
#print axioms all_pivot_interval
#print axioms geometric_lower
#print axioms identity_le_min
#print axioms minimum_le_identity_square
#print axioms finite_off_diagonal_minimum
#print axioms cutoff_at_minimum
#print axioms separation_weight_budget
#print axioms global_lower_budget

end OMA.SemiMagicCubes.WholeSquarePivotWeight
