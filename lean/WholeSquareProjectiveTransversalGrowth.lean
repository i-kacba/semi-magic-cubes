import WholeSquareProjectiveTransversalFiniteness
import WholeSquareCyclicGrowth

/-! The two adjacent projective transversal coordinates and the common
factor left after both ratios have been reduced. -/
namespace OMA.SemiMagicCubes.WholeSquareProjectiveTransversalGrowth

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareCanonicalPrimitive
open WholeSquareCanonicalAbelianIntegral WholeSquareCanonicalFibres
open WholeSquareProjectiveTransversalFiniteness

abbrev leftSwap : Perm := Equiv.swap 0 1
abbrev rightSwap : Perm := Equiv.swap 1 2

def score (g : Grid ℤ) (σ : Perm) : ℕ := (transProd g σ).natAbs / transversalContent g

def leftRatio (g : Grid ℤ) : ℚ := (g 0 0:ℚ)*g 1 1/((g 0 1:ℚ)*g 1 0)
def rightRatio (g : Grid ℤ) : ℚ := (g 1 1:ℚ)*g 2 2/((g 1 2:ℚ)*g 2 1)

def leftDepth (g : Grid ℤ) : ℕ := (score g 1).gcd (score g leftSwap)
def rightDepth (g : Grid ℤ) : ℕ := (score g 1).gcd (score g rightSwap)
def commonDepth (g : Grid ℤ) : ℕ := (leftDepth g).gcd (rightDepth g)
def adjacentMin (g : Grid ℤ) : ℕ := min (score g leftSwap) (score g rightSwap)

theorem score_eq (hg : SortedRootGrid g) (σ : Perm) :
    (score g σ : ℤ) = projectiveCoordinate g σ := by
  have pos : 0 < transProd g σ := mul_pos (mul_pos (hg.2.1 _ _) (hg.2.1 _ _)) (hg.2.1 _ _)
  rw [score,projectiveCoordinate,Int.natCast_div,Int.natAbs_of_nonneg pos.le]

theorem score_product (hg : SortedRootGrid g) (σ : Perm) :
    (transversalContent g:ℤ)*(score g σ:ℤ)=transProd g σ := by
  rw [score_eq hg,projectiveCoordinate,mul_comm,Int.ediv_mul_cancel (content_dvd _ _)]

private theorem score_cmp (hg : SortedRootGrid g) {σ τ : Perm}
    (h : transProd g σ < transProd g τ) : score g σ < score g τ := by
  apply Int.ofNat_lt.mp
  apply (mul_lt_mul_iff_right₀ (content_pos hg.2.1)).mp
  rwa [score_product hg,score_product hg]

theorem perms :
    ∀ σ : Perm, σ=1 ∨ σ=leftSwap ∨ σ=rightSwap ∨
      σ=rightSwap*leftSwap ∨ σ=leftSwap*rightSwap ∨ σ=Equiv.swap 0 2 := by decide

private theorem score_order (hg : SortedRootGrid g) :
    let k := score g 1
    let p := score g leftSwap
    let q := score g rightSwap
    let u := score g (rightSwap*leftSwap)
    let v := score g (leftSwap*rightSwap)
    let r := score g (Equiv.swap 0 2)
    k<p ∧ k<q ∧ p<u ∧ q<u ∧ p<v ∧ q<v ∧ u<r ∧ v<r := by
  obtain ⟨_,ax,ay,xb,yb,xc,yc,bz,cz⟩ := WholeSquareCyclicGrowth.comparisons hg
  have cv : transProd g (leftSwap*rightSwap)=WholeSquareCyclicGrowth.c g := by
    change g 0 1*g 1 2*g 2 0=g 2 0*g 0 1*g 1 2
    ring
  exact ⟨score_cmp hg ax,score_cmp hg ay,score_cmp hg xb,score_cmp hg yb,
    score_cmp hg (by rw [cv]; exact xc),score_cmp hg (by rw [cv]; exact yc),
    score_cmp hg bz,score_cmp hg (by rw [cv]; exact cz)⟩

/-- The minimum over all five nonidentity permutations is attained at one
of the two adjacent transpositions. The identity coordinate is strictly smaller. -/
theorem adjacent_minimum (hg : SortedRootGrid g) :
    score g 1 < adjacentMin g ∧
      (∀ σ : Perm, σ≠1 → adjacentMin g ≤ score g σ) ∧
      (∃ σ : Perm, σ≠1 ∧ adjacentMin g=score g σ) := by
  obtain ⟨kp,kq,pu,qu,pv,qv,ur,vr⟩ := score_order hg
  refine ⟨lt_min kp kq,?_,?_⟩
  · intro σ h
    rcases perms σ with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h rfl).elim
    · exact min_le_left _ _
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans pu.le
    · exact (min_le_left _ _).trans pv.le
    · exact (min_le_left _ _).trans (pu.trans ur).le
  · rcases le_total (score g leftSwap) (score g rightSwap) with le|le
    · exact ⟨leftSwap,by decide,min_eq_left le⟩
    · exact ⟨rightSwap,by decide,min_eq_right le⟩

theorem score_pos (hg : SortedRootGrid g) (σ : Perm) : 0 < score g σ := by
  have pos : 0 < transProd g σ := mul_pos (mul_pos (hg.2.1 _ _) (hg.2.1 _ _)) (hg.2.1 _ _)
  rw [←score_product hg σ] at pos
  exact_mod_cast pos_of_mul_pos_right pos (content_pos hg.2.1).le

theorem ratio_score (hg : SortedRootGrid g) :
    leftRatio g=(score g 1:ℚ)/score g leftSwap ∧
    rightRatio g=(score g 1:ℚ)/score g rightSwap := by
  have exactRatio (τ : Perm) :
      (transProd g 1:ℚ)/(transProd g τ:ℚ)=(score g 1:ℚ)/score g τ := by
    rw [←score_product hg 1,←score_product hg τ]
    push_cast
    exact mul_div_mul_left _ _ (by exact_mod_cast (content_pos hg.2.1).ne')
  constructor
  · rw [←exactRatio]
    change leftRatio g=((g 0 0*g 1 1*g 2 2:ℤ):ℚ)/((g 0 1*g 1 0*g 2 2:ℤ):ℚ)
    push_cast
    exact (mul_div_mul_right _ _ (by exact_mod_cast (hg.2.1 2 2).ne')).symm
  · rw [←exactRatio]
    change rightRatio g=((g 0 0*g 1 1*g 2 2:ℤ):ℚ)/((g 0 0*g 1 2*g 2 1:ℤ):ℚ)
    push_cast
    simpa only [rightRatio,mul_assoc] using (mul_div_mul_left
      ((g 1 1:ℚ)*g 2 2) ((g 1 2:ℚ)*g 2 1)
      (by exact_mod_cast (hg.2.1 0 0).ne')).symm

private theorem reduced_ratio {k p : ℕ} (pp : 0<p) {r : ℚ}
    (eq : r=(k:ℚ)/p) :
    k=k.gcd p*r.num.natAbs ∧ p=k.gcd p*r.den := by
  have ee : r = Rat.divInt (k : ℤ) (p : ℤ) := by
    simpa only [Rat.divInt_eq_div,Int.cast_natCast] using eq
  obtain ⟨s,sk,sp⟩ := Rat.num_den_mk (d:=(p:ℤ)) (by exact_mod_cast pp.ne') ee
  have kn := congrArg Int.natAbs sk
  have pn := congrArg Int.natAbs sp
  simp only [Int.natAbs_natCast,Int.natAbs_mul] at kn pn
  have gc : k.gcd p=s.natAbs := by
    conv_lhs => rw [kn,pn]
    rw [Nat.gcd_mul_left, r.reduced.gcd_eq_one, mul_one]
  rw [gc]
  exact ⟨kn,pn⟩

/-- The reduced numerator times the relative pair gcd is always the
identity coordinate. The reduced denominator times that gcd is the swap. -/
theorem actual_depths (hg : SortedRootGrid g) :
    score g 1=leftDepth g*(leftRatio g).num.natAbs ∧
    score g 1=rightDepth g*(rightRatio g).num.natAbs ∧
    score g leftSwap=leftDepth g*(leftRatio g).den ∧
    score g rightSwap=rightDepth g*(rightRatio g).den := by
  obtain ⟨a,b⟩ := ratio_score hg
  obtain ⟨ak,ap⟩ := reduced_ratio (score_pos hg leftSwap) a
  obtain ⟨bk,bp⟩ := reduced_ratio (score_pos hg rightSwap) b
  exact ⟨ak,bk,ap,bp⟩

private theorem opposite_depths {k x y n₁ n₂ : ℕ} (kp : 0<k)
    (hx : k=x*n₁) (hy : k=y*n₂) :
    let c := n₁.gcd n₂
    let m := x.gcd y
    k=m*(n₁.lcm n₂) ∧ x=m*(n₂/c) ∧ y=m*(n₁/c) := by
  let c := n₁.gcd n₂
  let L := n₁.lcm n₂
  have np₁ : 0<n₁ := Nat.pos_of_dvd_of_pos ⟨x, hx.trans (Nat.mul_comm _ _)⟩ kp
  have np₂ : 0<n₂ := Nat.pos_of_dvd_of_pos ⟨y, hy.trans (Nat.mul_comm _ _)⟩ kp
  have cp : 0<c := Nat.gcd_pos_of_pos_left _ np₁
  have ld : L∣k := Nat.lcm_dvd ⟨x,hx.trans (Nat.mul_comm _ _)⟩ ⟨y,hy.trans (Nat.mul_comm _ _)⟩
  obtain ⟨t,kt⟩ := ld
  have cx : c*(n₁/c)=n₁ := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _))
  have cy : c*(n₂/c)=n₂ := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _))
  have one : L=(n₂/c)*n₁ := by
    apply Nat.eq_of_mul_eq_mul_left cp
    calc c*L = n₁*n₂ := Nat.gcd_mul_lcm _ _
      _ = c*((n₂/c)*n₁) := by rw [←mul_assoc,cy,Nat.mul_comm]
  have two : L=(n₁/c)*n₂ := by
    apply Nat.eq_of_mul_eq_mul_left cp
    calc c*L = n₁*n₂ := Nat.gcd_mul_lcm _ _
      _ = c*((n₁/c)*n₂) := by rw [←mul_assoc,cx]
  have xd : x=t*(n₂/c) := by
    apply Nat.eq_of_mul_eq_mul_right np₁
    calc x*n₁ = k := hx.symm
      _ = L*t := kt
      _ = _ := by rw [one]; ac_rfl
  have yd : y=t*(n₁/c) := by
    apply Nat.eq_of_mul_eq_mul_right np₂
    calc y*n₂ = k := hy.symm
      _ = L*t := kt
      _ = _ := by rw [two]; ac_rfl
  have gcdxy : x.gcd y=t := by
    have co : Nat.Coprime (n₁/c) (n₂/c) := Nat.coprime_div_gcd_div_gcd cp
    rw [xd,yd,Nat.gcd_mul_left,co.symm.gcd_eq_one,mul_one]
  rw [gcdxy]
  exact ⟨kt.trans (Nat.mul_comm _ _),xd,yd⟩

/-- The common depth and the relatively prime parts of the opposite
numerators give the exact factorization of the minimum. -/
theorem minimum_factorization (hg : SortedRootGrid g) :
    let r₁ := leftRatio g
    let r₂ := rightRatio g
    let c := r₁.num.natAbs.gcd r₂.num.natAbs
    let m := commonDepth g
    score g 1=m*(r₁.num.natAbs.lcm r₂.num.natAbs) ∧
    leftDepth g=m*(r₂.num.natAbs/c) ∧ rightDepth g=m*(r₁.num.natAbs/c) ∧
    adjacentMin g=m*min (r₁.den*(r₂.num.natAbs/c)) (r₂.den*(r₁.num.natAbs/c)) := by
  dsimp only
  obtain ⟨l,r,p,q⟩ := actual_depths hg
  obtain ⟨a,b,c⟩ := opposite_depths (score_pos hg 1) l r
  refine ⟨a,b,c,?_⟩
  unfold adjacentMin
  rw [p,q,←Nat.mul_min_mul_left]
  apply congrArg₂ min
  · exact (congrArg (fun d => d*(leftRatio g).den) b).trans (by unfold commonDepth; ac_rfl)
  · exact (congrArg (fun d => d*(rightRatio g).den) c).trans (by unfold commonDepth; ac_rfl)

/-- One reduced denominator and a bound for its relative pair gcd suffice.
With a bound on the opposite reduced numerator, controlling the smaller
common depth is enough. -/
theorem finite_left_with_opposite_numerator (curves : FibreFinite)
    (abelian : AbelianIntegralFiniteness) (D C M : ℕ) :
    {g ∈ candidates | (leftRatio g).den≤D ∧
      (rightRatio g).num.natAbs≤C ∧ commonDepth g≤M}.Finite := by
  apply (finite_bounded_projective_nonidentity curves abelian ((M*C*D:ℕ):ℤ)).subset
  rintro g ⟨hg,hd,hn,hm⟩
  obtain ⟨_,ld,_,_⟩ := minimum_factorization hg.1
  obtain ⟨_,_,p,_⟩ := actual_depths hg.1
  have dep : leftDepth g≤M*C := by
    rw [ld]
    exact Nat.mul_le_mul hm ((Nat.div_le_self _ _).trans hn)
  have cap : score g leftSwap≤M*C*D := by rw [p]; exact Nat.mul_le_mul dep hd
  refine ⟨hg,leftSwap,by decide,?_⟩
  rw [←score_eq hg.1]
  exact_mod_cast cap

/-- A bound for the identity coordinate suffices once either adjacent
reduced denominator is bounded. -/
theorem finite_bounded_identity_one_denominator (curves : FibreFinite)
    (abelian : AbelianIntegralFiniteness) (K D : ℕ) :
    {g ∈ candidates | score g 1≤K ∧ min (leftRatio g).den (rightRatio g).den≤D}.Finite := by
  apply (finite_bounded_projective_nonidentity curves abelian ((K*D:ℕ):ℤ)).subset
  rintro g ⟨hg,hk,hd⟩
  obtain ⟨_,_,p,q⟩ := actual_depths hg.1
  rcases min_le_iff.mp hd with hl|hr
  · refine ⟨hg,leftSwap,by decide,?_⟩
    rw [←score_eq hg.1]
    exact_mod_cast (show score g leftSwap≤K*D by
      rw [p]
      exact Nat.mul_le_mul ((Nat.gcd_le_left _ (score_pos hg.1 1)).trans hk) hl)
  · refine ⟨hg,rightSwap,by decide,?_⟩
    rw [←score_eq hg.1]
    exact_mod_cast (show score g rightSwap≤K*D by
      rw [q]
      exact Nat.mul_le_mul ((Nat.gcd_le_left _ (score_pos hg.1 1)).trans hk) hr)

#print axioms adjacent_minimum
#print axioms ratio_score
#print axioms actual_depths
#print axioms minimum_factorization
#print axioms finite_left_with_opposite_numerator
#print axioms finite_bounded_identity_one_denominator
end OMA.SemiMagicCubes.WholeSquareProjectiveTransversalGrowth
