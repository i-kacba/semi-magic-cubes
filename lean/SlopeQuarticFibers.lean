import RowSlopePositive
import ThreeRationalTranslates

/-! A single quartic per ratio of cube gaps. Each positive slope on it determines
the class of the first cube gap modulo positive rational cubes. -/

namespace OMA.SemiMagicCubes.SlopeQuarticFibers

open RowSlopeSquare ThreeRationalTranslates

/-- The gap ratio is K/H and the root-step ratio is (b-a)/(c-a). -/
def OnBranch (k q y : ℚ) : Prop :=
  0 < q ∧ q < 1 ∧ 1 < k*q ∧ k*q^3 < 1 ∧
  0 < y ∧ y^2 = disc 1 k q 1 ∧ 0 < branch 1 k q 1 y

def firstGap (k q y : ℚ) : ℚ :=
  (branch 1 k q 1 y+q)^3-(branch 1 k q 1 y)^3

theorem firstGap_pos {k q y : ℚ} (p : OnBranch k q y) : 0 < firstGap k q y := by
  apply sub_pos.mpr
  apply (Odd.strictMono_pow (R := ℚ) (by decide : Odd 3))
  linarith only [p.1]

theorem ordinate_unique {k q y u : ℚ} (p : OnBranch k q y) (r : OnBranch k q u) :
    y=u := by
  obtain ⟨_,_,_,_,yp,ys,_⟩ := p
  obtain ⟨_,_,_,_,up,us,_⟩ := r
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ys.trans us.symm) with h|h
  · exact h
  · linarith only [yp,up,h]

private theorem scale_disc (H k q : ℚ) : disc H (H*k) q 1 = H^2*disc 1 k q 1 := by
  unfold disc
  ring

private theorem scale_branch {H : ℚ} (hn : H ≠ 0) (k q y : ℚ) :
    branch H (H*k) q 1 (H*y) = branch 1 k q 1 y := by
  unfold branch
  simp only [one_pow, mul_one]
  rw [show H*y-3*(H*k*q^2-H)=H*(y-3*(k*q^2-1)) by ring,
      show 6*(H*k*q-H)=H*(6*(k*q-1)) by ring]
  exact mul_div_mul_left _ _ hn

/-- The same quartic works at every positive rational scale H. -/
theorem row_iff_quartic {H k q : ℚ} (hp : 0<H) (qp : 0<q) (q1 : q<1) :
    HasRow H (H*k) q 1 ↔ ∃ y d : ℚ, OnBranch k q y ∧ 0<d ∧ d^3*firstGap k q y=H := by
  rw [row_iff_positive hp qp q1]
  simp only [mul_one,one_pow,mul_assoc]
  constructor
  · rintro ⟨lo,hi,y,yp,ys,bp,d,dp,eq⟩
    let u := y/H
    have hu : H*u=y := by dsimp [u]; field_simp
    have sb := scale_branch hp.ne' k q u
    rw [hu] at sb
    refine ⟨u,d,⟨qp,q1,?_,?_,div_pos yp hp,?_,sb ▸ bp⟩,dp,?_⟩
    · exact lt_of_mul_lt_mul_left (by simpa using lo : H*1 < H*(k*q)) (le_of_lt hp)
    · exact lt_of_mul_lt_mul_left (by simpa using hi : H*(k*q^3)<H*1) (le_of_lt hp)
    · rw [scale_disc,←hu,mul_pow] at ys
      exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne') ys
    · simpa only [firstGap,←sb] using eq
  · rintro ⟨u,d,⟨_,_,lo,hi,up,us,bp⟩,dp,eq⟩
    refine ⟨by simpa using mul_lt_mul_of_pos_left lo hp,
      by simpa using mul_lt_mul_of_pos_left hi hp,H*u,mul_pos hp up,?_,?_,d,dp,?_⟩
    · rw [mul_pow,us,scale_disc]
    · simpa only [scale_branch hp.ne'] using bp
    · simpa only [scale_branch hp.ne',firstGap] using eq

private theorem start_lift {H K t : ℚ} (hp : 0<H) (hk : H<K) (ht : t ∈ starts H K) :
    ∃ x d q : ℚ, x^3=t ∧ 0<x ∧ 0<d ∧ 0<q ∧ q<1 ∧
      (x+q*d)^3=x^3+H ∧ (x+1*d)^3=x^3+K := by
  obtain ⟨tp,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := ht
  have mono := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
  have ap : 0<a := mono.lt_iff_lt.mp (by simpa [ha] using tp)
  have ab : a<b := mono.lt_iff_lt.mp (by linarith only [ha,hb,hp])
  have bc : b<c := mono.lt_iff_lt.mp (by linarith only [hb,hc,hk])
  have dc := sub_pos.mpr (ab.trans bc)
  refine ⟨a,c-a,(b-a)/(c-a),ha,ap,dc,div_pos (sub_pos.mpr ab) dc,
    (div_lt_one dc).mpr (by linarith),?_,?_⟩
  · rw [div_mul_cancel₀ _ dc.ne',add_sub_cancel,ha,hb]
  · simpa [ha] using hc

/-- Three distinct starts for the same gaps are equivalent to three distinct normalized slopes. -/
theorem official_iff_three_slopes :
    (type_of% @MagicSquares.exists_semi_magic_square_cubes) ↔
      ∃ H k : ℚ, 0<H ∧ 1<k ∧ ∃ q : Fin 3 → ℚ, Function.Injective q ∧
        ∀ i, 0<q i ∧ q i<1 ∧ HasRow H (H*k) (q i) 1 := by
  rw [official_iff_three_starts]
  constructor
  · rintro ⟨H,K,hp,hk,t,ti,ht⟩
    choose x d q eq xp dp qp q1 b c using fun i => start_lift hp hk (ht i)
    refine ⟨H,K/H,hp,(one_lt_div hp).mpr hk,q,?_,?_⟩
    · intro i j he
      apply ti
      have bj := b j
      rw [←he] at bj
      have h := unique_lift (qp i) (q1 i) (xp i) (dp i) (b i) (c i)
        (xp j) (dp j) bj (c j)
      rw [←eq i,←eq j,h.1]
    · intro i
      rw [show H*(K/H)=K by field_simp]
      exact ⟨qp i,q1 i,x i,d i,xp i,dp i,b i,c i⟩
  · rintro ⟨H,k,hp,hk,q,qi,rows⟩
    choose x d xp dp b c using fun i => (rows i).2.2
    have mono := Odd.strictMono_pow (R := ℚ) (by decide : Odd 3)
    refine ⟨H,H*k,hp,by simpa using mul_lt_mul_of_pos_left hk hp,fun i => (x i)^3,?_,?_⟩
    · intro i j e
      have xeq := mono.injective e
      have beq := mono.injective ((b i).trans ((congrArg (· + H) e).trans (b j).symm))
      have ceq := mono.injective ((c i).trans ((congrArg (· + H*k) e).trans (c j).symm))
      have deq : d i=d j := by linarith only [ceq,xeq]
      apply qi
      apply mul_right_cancel₀ (dp j).ne'
      rw [xeq,deq] at beq
      exact add_left_cancel beq
    · intro i
      exact ⟨pow_pos (xp i) _,⟨x i,rfl⟩,⟨_,b i⟩,⟨_,c i⟩⟩

/-- The common scale has been eliminated: all three first gaps have the same rational cube class. -/
theorem official_iff_quartic_triple :
    (type_of% @MagicSquares.exists_semi_magic_square_cubes) ↔
      ∃ k : ℚ, 1<k ∧ ∃ q y : Fin 3 → ℚ, Function.Injective q ∧
        (∀ i, OnBranch k (q i) (y i)) ∧ ∀ i, ∃ d : ℚ, 0<d ∧
          d^3*firstGap k (q i) (y i)=firstGap k (q 0) (y 0) := by
  rw [official_iff_three_slopes]
  constructor
  · rintro ⟨H,k,hp,hk,q,qi,rows⟩
    choose y d pts dp eq using fun i =>
      (row_iff_quartic hp (rows i).1 (rows i).2.1).mp (rows i).2.2
    refine ⟨k,hk,q,y,qi,pts,fun i => ⟨d i/d 0,div_pos (dp i) (dp 0),?_⟩⟩
    rw [div_pow]
    field_simp [(dp 0).ne']
    linear_combination eq i-eq 0
  · rintro ⟨k,hk,q,y,qi,pts,scales⟩
    have hp := firstGap_pos (pts 0)
    refine ⟨_,k,hp,hk,q,qi,fun i => ⟨(pts i).1,(pts i).2.1,?_⟩⟩
    obtain ⟨d,hd,eq⟩ := scales i
    exact (row_iff_quartic hp (pts i).1 (pts i).2.1).mpr ⟨y i,d,pts i,hd,eq⟩

/-- The first gap is linear in the ordinate after clearing its pole at kq=1. -/
theorem firstGap_formula {k q y : ℚ} (hn : k*q ≠ 1) (ys : y^2=disc 1 k q 1) :
    2*(k*q-1)^2*firstGap k q y =
      q*(1-q)*(y+(1+2*(k-1)*q-k*q^2)) := by
  have eq : 12*(k*q-1)^2*firstGap k q y -
      6*q*(1-q)*(y+(1+2*(k-1)*q-k*q^2)) = q*(y^2-disc 1 k q 1) := by
    unfold firstGap branch disc
    simp only [one_pow,mul_one]
    field_simp [sub_ne_zero.mpr hn]
    ring
  rw [ys,sub_self,mul_zero] at eq
  linarith only [eq]

/-- Multiplication by twice a cube converts the first gap to a polynomial on the quartic. -/
def classPolynomial (k q y : ℚ) : ℚ :=
  q*(1-q)*(k*q-1)*(y+1+2*(k-1)*q-k*q^2)

theorem classPolynomial_eq {k q y : ℚ} (p : OnBranch k q y) :
    classPolynomial k q y = 2*(k*q-1)^3*firstGap k q y := by
  obtain ⟨_,_,lo,_,_,ys,_⟩ := p
  unfold classPolynomial
  linear_combination -(k*q-1)*firstGap_formula lo.ne' ys

theorem onBranch_iff {k q y : ℚ} : OnBranch k q y ↔
    0<q ∧ q<1 ∧ 1<k*q ∧ k*q^3<1 ∧ 0<y ∧ y^2=disc 1 k q 1 := by
  constructor
  · rintro ⟨a,b,c,d,e,f,_⟩
    exact ⟨a,b,c,d,e,f⟩
  · rintro ⟨a,b,c,d,e,f⟩
    refine ⟨a,b,c,d,e,f,?_⟩
    have sq : y^2-(3*(k*q^2-1))^2 = 12*(k*q-1)*(1-k*q^3) := by
      rw [f]; unfold disc; ring
    have larger : 0 < y^2-(3*(k*q^2-1))^2 :=
      sq ▸ mul_pos (mul_pos (by norm_num) (sub_pos.mpr c)) (sub_pos.mpr d)
    have lt : 3*(k*q^2-1) < y := by
      by_contra! h
      have small := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3*(k*q^2-1)+y by linarith)
      nlinarith only [larger,small]
    unfold branch
    simp only [one_pow,mul_one]
    exact div_pos (sub_pos.mpr lt) (mul_pos (by norm_num) (sub_pos.mpr c))

/-- Polynomial equations and strict inequalities suffice, with a single gap ratio and no common scale. -/
theorem official_iff_polynomial_triple :
    (type_of% @MagicSquares.exists_semi_magic_square_cubes) ↔
      ∃ k : ℚ, 1<k ∧ ∃ q y : Fin 3 → ℚ, Function.Injective q ∧
        (∀ i, 0<q i ∧ q i<1 ∧ 1<k*q i ∧ k*q i^3<1 ∧ 0<y i ∧
          (y i)^2=disc 1 k (q i) 1) ∧ ∀ i, ∃ d : ℚ, 0<d ∧
          d^3*classPolynomial k (q i) (y i)=classPolynomial k (q 0) (y 0) := by
  rw [official_iff_quartic_triple]
  constructor
  · rintro ⟨k,hk,q,y,qi,p,cls⟩
    refine ⟨k,hk,q,y,qi,fun i => onBranch_iff.mp (p i),?_⟩
    intro i
    obtain ⟨d,hd,ed⟩ := cls i
    have den := sub_pos.mpr (p i).2.2.1
    have num := sub_pos.mpr (p 0).2.2.1
    refine ⟨d*((k*q 0-1)/(k*q i-1)),mul_pos hd (div_pos num den),?_⟩
    rw [classPolynomial_eq (p i),classPolynomial_eq (p 0),←ed]
    field_simp [den.ne']
  · rintro ⟨k,hk,q,y,qi,pts,cls⟩
    have p i := onBranch_iff.mpr (pts i)
    refine ⟨k,hk,q,y,qi,p,?_⟩
    intro i
    obtain ⟨d,hd,ed⟩ := cls i
    have den := sub_pos.mpr (p 0).2.2.1
    have num := sub_pos.mpr (p i).2.2.1
    refine ⟨d*((k*q i-1)/(k*q 0-1)),mul_pos hd (div_pos num den),?_⟩
    rw [classPolynomial_eq (p i),classPolynomial_eq (p 0)] at ed
    field_simp [den.ne']
    linear_combination ed/2

/-- Slopes giving a specified positive rational cube class on the quartic for k. -/
def slopesInClass (k C : ℚ) : Set ℚ := {q | ∃ y d : ℚ, OnBranch k q y ∧
  0<d ∧ d^3*classPolynomial k q y=C}

/-- A uniform two-point bound, with no bound on slope heights, is exactly nonexistence. -/
theorem no_official_iff_two :
    (¬ (type_of% @MagicSquares.exists_semi_magic_square_cubes)) ↔
      ∀ k C : ℚ, 1<k → 0<C → (slopesInClass k C).encard ≤ 2 := by
  constructor
  · intro hn k C hk _hp
    by_contra! h
    have three : 3 ≤ (slopesInClass k C).encard :=
      (ENat.add_one_le_iff (by decide : (2 : ℕ∞) ≠ ⊤)).mpr h
    have size : (Set.univ : Set (Fin 3)).encard ≤ (slopesInClass k C).encard := by simpa using three
    obtain ⟨q,hq,inj⟩ := Set.finite_univ.exists_injOn_of_encard_le size
    choose y d pts dp eq using fun i => hq (Set.mem_univ i)
    apply hn
    apply official_iff_polynomial_triple.mpr
    refine ⟨k,hk,q,y,Set.injOn_univ.mp inj,fun i => onBranch_iff.mp (pts i),?_⟩
    intro i
    refine ⟨d i/d 0,div_pos (dp i) (dp 0),?_⟩
    rw [div_pow]
    field_simp [(dp 0).ne']
    linear_combination eq i-eq 0
  · intro bound sq
    obtain ⟨k,hk,q,y,hi,pts,cls⟩ := official_iff_polynomial_triple.mp sq
    have pt i := onBranch_iff.mpr (pts i)
    let C := classPolynomial k (q 0) (y 0)
    have cp : 0<C := by
      dsimp only [C]
      rw [classPolynomial_eq (pt 0)]
      exact mul_pos (mul_pos (by norm_num) (pow_pos (sub_pos.mpr (pt 0).2.2.1) _)) (firstGap_pos (pt 0))
    have subset : Set.range q ⊆ slopesInClass k C := by
      rintro _ ⟨i,rfl⟩
      obtain ⟨d,hd,ed⟩ := cls i
      exact ⟨y i,d,pt i,hd,ed⟩
    have absurd := hi.encard_range.trans (Set.encard_le_encard subset) |>.trans (bound k C hk cp)
    norm_num at absurd

/-- The product attached to opposite ordinates is a square times q²−q+1. -/
theorem opposite_product {k q y : ℚ} (hn : k*q ≠ 1) (ys : y^2=disc 1 k q 1) :
    (k*q-1)^2*(firstGap k q y*firstGap k q (-y)) = (q*(1-q))^2*(q^2-q+1) := by
  let U := 1+2*(k-1)*q-k*q^2
  have pos := firstGap_formula hn ys
  have neg := firstGap_formula hn (y := -y) (by simpa only [neg_sq] using ys)
  change 2*(k*q-1)^2*firstGap k q y=q*(1-q)*(y+U) at pos
  change 2*(k*q-1)^2*firstGap k q (-y)=q*(1-q)*(-y+U) at neg
  have prod := congrArg₂ (· * ·) pos neg
  have factor : U^2-y^2=4*(k*q-1)^2*(q^2-q+1) := by rw [ys]; unfold U disc; ring
  have nz : 4*(k*q-1)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_ne_zero.mpr hn))
  apply mul_left_cancel₀ nz
  linear_combination prod+(q*(1-q))^2*factor

/-- The two known rows give different slopes in the same class, so a bound of one fails. -/
theorem two_slopes_same_class :
    let k : ℚ := 65624/1147
    OnBranch k (31/182) (209739/23569) ∧ OnBranch k (1/8) (74361/9176) ∧
      (31/182:ℚ) ≠ 1/8 ∧
      (12/13:ℚ)^3*firstGap k (1/8) (74361/9176)=firstGap k (31/182) (209739/23569) := by
  norm_num [OnBranch,firstGap,branch,disc]

/-- The value two is attained as a lower bound in the precise counting criterion. -/
theorem two_in_one_class : ∃ C : ℚ, 0<C ∧ 2 ≤ (slopesInClass (65624/1147) C).encard := by
  let k : ℚ := 65624/1147
  let C := classPolynomial k (31/182) (209739/23569)
  obtain ⟨p,r,ne,_⟩ := two_slopes_same_class
  refine ⟨C,by norm_num [C,k,classPolynomial],?_⟩
  apply (ENat.add_one_le_iff (by decide : (1:ℕ∞) ≠ ⊤)).mpr
  apply Set.one_lt_encard_iff.mpr
  exact ⟨31/182,1/8,⟨209739/23569,1,p,by norm_num,by simp [C,k]⟩,
    ⟨74361/9176,23405/17836,r,by norm_num,by norm_num [C,k,classPolynomial]⟩,ne⟩

#print axioms two_in_one_class
#print axioms firstGap_formula
#print axioms classPolynomial_eq
#print axioms onBranch_iff
#print axioms official_iff_polynomial_triple
#print axioms no_official_iff_two
#print axioms opposite_product
#print axioms two_slopes_same_class
#print axioms firstGap_pos
#print axioms ordinate_unique
#print axioms row_iff_quartic
#print axioms official_iff_three_slopes
#print axioms official_iff_quartic_triple

end OMA.SemiMagicCubes.SlopeQuarticFibers
