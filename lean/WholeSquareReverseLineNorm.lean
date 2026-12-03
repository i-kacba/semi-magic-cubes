import WholeSquareReverseRowConjugateControl
import WholeSquarePhysicalScale

/-! Quadratic norms for a primitive cube line and a height bound from any
one row and one column in a primitive grid. -/
namespace OMA.SemiMagicCubes.WholeSquareReverseLineNorm
open ResearchClaims PrimitiveRoots WholeSquareRunge WholeSquareSingleLineHeight
open WholeSquareReverseRowHeight WholeSquareReverseRowConjugate WholeSquarePhysicalScale
open WholeSquareArrangementCross

def normBound (K m n : ℤ) := 9*K*m*(n-m)*(m^2-m*n+n^2)

/-- The three quadratic factors of the cube differences have a single
common multiplier after removing the content of the line equation. -/
theorem line_norms {x y z t m n K L : ℤ} (xp : 0 < x) (tp : 0 < t)
    (mp : 0 < m) (mn : m < n) (kp : 0 < K) (co : IsCoprime z t)
    (left : y=x+t*m) (right : z=x+t*n) (ratio : K*(y^3-x^3)=L*(z^3-x^3)) :
    let G := coefficientContent K L m n
    let d : ℤ := Int.gcd (x+y+z) (z*n+x*(n-m))
    G*(z^2+x*z+x^2)=3*K*m*(n-m)*d ∧
    G*(y^2+x*y+x^2)=3*L*n*(n-m)*d ∧
    G*(z^2+y*z+y^2)=3*(K-L)*m*n*d ∧
    G*(z^2+x*z+x^2) ∣ normBound K m n ∧
    0 < G ∧ z^2*G < normBound K m n := by
  let G := coefficientContent K L m n
  let S := x+y+z
  let d : ℤ := Int.gcd S (z*n+x*(n-m))
  let C := z^2+x*z+x^2
  let B := y^2+x*y+x^2
  let D := z^2+y*z+y^2
  have yp : 0 < y := by rw [left]; positivity
  have np := mp.trans mn
  have lp : 0 < n-m := sub_pos.mpr mn
  have zp : 0 < z := by rw [right]; positivity
  have sp : 0 < S := by dsimp [S]; positivity
  have dp : 0 < d := by dsimp [d]; exact_mod_cast Int.gcd_pos_of_ne_zero_left _ sp.ne'
  have f := conjugate_factor xp tp mp mn kp co left right ratio
  have A : leading K L m n=G*t*(S/d) := f.1
  have gp : 0 < G := (reduced_endpoint tp co left right ratio
    (endpoint_divisor xp tp mp mn kp co left right ratio).2.1).1
  have dS : (S/d)*d=S := Int.ediv_mul_cancel (Int.gcd_dvd_left ..)
  have rel : K*m*B=L*n*C := by
    apply mul_left_cancel₀ tp.ne'
    dsimp [B,C]
    rw [left,right] at ratio ⊢
    linear_combination ratio
  have diff : C-B=t*(n-m)*S := by dsimp [C,B,S]; rw [left,right]; ring
  have ai : 3*(K*m-L*n)*d=G*t*S := by
    change leading K L m n*d=_
    rw [A,mul_assoc (G*t),dS]
  have c : G*C=3*K*m*(n-m)*d := by
    apply mul_left_cancel₀ (mul_ne_zero tp.ne' sp.ne')
    linear_combination -C*ai + 3*d*rel + 3*d*K*m*diff
  have b : G*B=3*L*n*(n-m)*d := by
    apply mul_left_cancel₀ (mul_ne_zero kp.ne' mp.ne')
    linear_combination G*rel + L*n*c
  have lin : (n-m)*D=n*C-m*B := by
    dsimp [D,C,B]; rw [left,right]; ring
  have e : G*D=3*(K-L)*m*n*d := by
    apply mul_left_cancel₀ (sub_pos.mpr mn).ne'
    linear_combination G*lin + n*c - m*b
  have dq : d ∣ 3*(m^2-m*n+n^2) := by
    have q : n^2-n*(n-m)+(n-m)^2=m^2-m*n+n^2 := by ring
    rw [←q]; exact f.2.2.2.2.2.2.2.2.2.1
  obtain ⟨s,hs⟩ := dq
  have divides : G*C ∣ normBound K m n := ⟨s,by
    rw [c]; dsimp [normBound]; linear_combination 3*K*m*(n-m)*hs⟩
  have qp : 0 < m^2-m*n+n^2 := by
    rw [show m^2-m*n+n^2=m^2+n*(n-m) by ring]; positivity
  have ub : 0 < normBound K m n := by dsimp [normBound]; exact mul_pos (mul_pos (by positivity) (sub_pos.mpr mn)) qp
  have small : z^2*G < G*C := by
    rw [mul_comm (z^2)]; apply mul_lt_mul_of_pos_left _ gp
    dsimp [C]; linarith only [mul_pos xp zp,sq_nonneg x]
  exact ⟨c,b,e,divides,gp,small.trans_le (Int.le_of_dvd ub divides)⟩

private theorem row_endpoint {g : Grid ℤ} (hg : SortedRootGrid g) (i : I)
    {h K L m n : ℤ} (cube : Horizontal g h L K) (kp : 0 < K)
    (mp : 0 < m) (mn : m < n) (co : IsCoprime m n)
    (steps : n*(g i 1-g i 0)=m*(g i 2-g i 0)) :
    0 < coefficientContent K L m n ∧
    (rowHeight g i : ℤ)^2*coefficientContent K L m n < normBound K m n := by
  let a := g i 0
  let b := g i 1
  let c := g i 2
  have np := mp.trans mn
  have rise : 0 < c-a := sub_pos.mpr (hg.2.2.1 i (by decide : (0:I)<2))
  obtain ⟨s,es⟩ : n∣c-a := co.symm.dvd_of_dvd_mul_left ⟨b-a,steps.symm⟩
  have sp := pos_of_mul_pos_right (es ▸ rise) np.le
  obtain ⟨d,z,t,dp,zp,tp,ec,et,cz⟩ := reduced (hg.2.1 i 2) sp
  let x := z-t*n
  let y := z-t*(n-m)
  have ea : a=d*x := by dsimp [x]; change c=d*z at ec; linear_combination ec-es-n*et
  have first : b-a=s*m := by
    apply mul_left_cancel₀ np.ne'
    change n*(b-a)=m*(c-a) at steps
    linear_combination steps+m*es
  have eb : b=d*y := by dsimp [x,y] at *; linear_combination first+ea+m*et
  have xp : 0 < x := pos_of_mul_pos_right (ea ▸ hg.2.1 i 0) dp.le
  have relation : K*(b^3-a^3)=L*(c^3-a^3) := by
    have e := AxialSearch.rectangle hg i 2 1 0
    have f := AxialSearch.rectangle hg i 2 2 0
    dsimp [a,b,c]; linear_combination K*e-L*f+K*cube.1-L*cube.2
  change c=d*z at ec
  rw [ea,eb,ec] at relation
  have ratio : K*(y^3-x^3)=L*(z^3-x^3) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 dp.ne'); linear_combination relation
  have bound := line_norms xp tp mp mn kp cz (by dsimp [x,y];ring : y=x+t*m)
    (by dsimp [x];ring : z=x+t*n) ratio
  have common : d.natAbs ∣ rowScale g i :=
    Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ⟨x,ea⟩)
      (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ⟨y,eb⟩) (Int.natAbs_dvd_natAbs.mpr ⟨z,ec⟩))
  have cp : 0 < rowScale g i := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (hg.2.1 i 0).ne')
  have lower := Nat.le_of_dvd cp common
  have hz : (rowHeight g i : ℤ) ≤ z := by
    have hz' : rowHeight g i ≤ z.natAbs := by
      change c.natAbs / rowScale g i ≤ z.natAbs
      exact (Nat.div_le_div_left lower (Int.natAbs_pos.mpr dp.ne')).trans
        (by rw [ec,Int.natAbs_mul,Nat.mul_div_cancel_left _ (Int.natAbs_pos.mpr dp.ne')])
    exact_mod_cast (show (rowHeight g i : ℤ) ≤ z.natAbs by exact_mod_cast hz').trans_eq
      (Int.natAbs_of_nonneg zp.le)
  exact ⟨bound.2.2.2.2.1,(mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hz 2) bound.2.2.2.2.1.le).trans_lt bound.2.2.2.2.2⟩

theorem quartic_norm (K m n : ℤ) (kp : 0 < K) :
    16*normBound K m n ≤ 27*K*n^4 := by
  have id : 27*K*n^4-16*normBound K m n=
      9*K*(n-2*m)^2*(2*n^2+(n-2*m)^2) := by unfold normBound; ring
  apply sub_nonneg.mp
  rw [id]
  positivity

/-- Only one ordinary slope on each axis is used. The shared gcd at their
intersection is retained in the lower bound. -/
theorem crossed_norm_bound {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    (i j : I) {h k K L M N p q a b : ℤ}
    (hc : Horizontal g h L K) (vc : Horizontal (fun r c => g c r) k N M)
    (kp : 0 < K) (Mp : 0 < M) (pp : 0 < p) (pq : p < q) (pc : IsCoprime p q)
    (ap : 0 < a) (ab : a < b) (ac : IsCoprime a b)
    (hs : q*(g i 1-g i 0)=p*(g i 2-g i 0))
    (vs : b*(g 1 j-g 0 j)=a*(g 2 j-g 0 j)) :
    (g 2 2*(crossGcd g i j : ℤ))^2*
      (coefficientContent K L p q*coefficientContent M N a b) <
      normBound K p q*normBound M a b ∧
    (∀ B : ℤ, K ≤ B → M ≤ B → q ≤ B → b ≤ B → 16*g 2 2 < 27*B^5) ∧
    ∀ C : ℤ, K*M*(q*b)^4 ≤ C*g 2 2*(crossGcd g i j : ℤ)^2*
      (coefficientContent K L p q*coefficientContent M N a b) → 256*g 2 2 < 729*C := by
  obtain ⟨gp,hp⟩ := row_endpoint hg i hc kp pp pq pc hs
  obtain ⟨gv,hv⟩ := row_endpoint (AxialSearch.transpose_grid hg) j vc Mp ap ab ac vs
  let r : ℤ := rowHeight g i
  let s : ℤ := colHeight g j
  change s^2*coefficientContent M N a b < _ at hv
  change r^2*coefficientContent K L p q < _ at hp
  have cross := WholeSquarePhysicalScale.crossed_height hg prim i j
  have c : g 2 2*(crossGcd g i j : ℤ) ≤ r*s := by
    have e : ((g 2 2).natAbs:ℤ)*(crossGcd g i j : ℤ) ≤ r*s := by
      dsimp only [r,s]
      exact_mod_cast cross
    rwa [Int.natAbs_of_nonneg (hg.2.1 2 2).le] at e
  have gp' := mul_pos gp gv
  have sq := pow_le_pow_left₀ (mul_nonneg (hg.2.1 2 2).le (by positivity)) c 2
  have prod := mul_lt_mul'' hp hv (mul_nonneg (sq_nonneg r) gp.le) (mul_nonneg (sq_nonneg s) gv.le)
  have strict : (g 2 2*(crossGcd g i j : ℤ))^2*
      (coefficientContent K L p q*coefficientContent M N a b) <
      normBound K p q*normBound M a b := calc
    _ ≤ (r*s)^2*(coefficientContent K L p q*coefficientContent M N a b) :=
      mul_le_mul_of_nonneg_right sq gp'.le
    _ = _ := by ring
    _ < _ := prod
  have zpos := hg.2.1 2 2
  have budget := mul_le_mul (quartic_norm K p q kp) (quartic_norm M a b Mp)
    (mul_nonneg (by decide : (0:ℤ)≤16) ((mul_nonneg (sq_nonneg s) gv.le).trans hv.le))
    (mul_nonneg (by positivity) (pow_nonneg (pp.trans pq).le 4))
  have small := mul_lt_mul_of_pos_left strict (by decide : (0:ℤ)<256)
  have coarse : 256*(g 2 2*(crossGcd g i j : ℤ))^2*
      (coefficientContent K L p q*coefficientContent M N a b) < 729*K*M*(q*b)^4 := by
    linear_combination small + budget
  refine ⟨strict,?_,?_⟩
  · intro B KB MB qB bB
    have Bp := kp.trans_le KB
    have cn : crossGcd g i j ≠ 0 := by
      intro zero
      have eq := cell_factors hg prim i j
      rw [zero,mul_zero] at eq
      exact (Int.natAbs_pos.mpr (hg.2.1 i j).ne').ne' eq
    have one : (1:ℤ) ≤ crossGcd g i j := by exact_mod_cast Nat.pos_of_ne_zero cn
    have one' : (1:ℤ) ≤ coefficientContent K L p q*coefficientContent M N a b := by omega
    have zm := mul_le_mul_of_nonneg_left one zpos.le
    rw [mul_one] at zm
    have zm' := pow_le_pow_left₀ zpos.le zm 2
    have wt := mul_le_mul zm' one' (by decide : (0:ℤ)≤1) (sq_nonneg _)
    rw [mul_one] at wt
    have kk := mul_le_mul KB MB Mp.le Bp.le
    have bb := mul_le_mul qB bB (ap.trans ab).le Bp.le
    have large := mul_le_mul kk (pow_le_pow_left₀ (mul_nonneg (pp.trans pq).le (ap.trans ab).le) bb 4)
      (pow_nonneg (mul_nonneg (pp.trans pq).le (ap.trans ab).le) 4) (mul_nonneg Bp.le Bp.le)
    apply (sq_lt_sq₀ (by positivity : 0 ≤ 16*g 2 2) (by positivity : 0 ≤ 27*B^5)).mp
    linear_combination 256*wt + coarse + 729*large
  intro C cap
  have last := mul_le_mul_of_nonneg_left cap (by decide : (0:ℤ)≤729)
  apply lt_of_mul_lt_mul_right (a:=g 2 2*(crossGcd g i j : ℤ)^2*
    (coefficientContent K L p q*coefficientContent M N a b)) _ (by positivity)
  linear_combination small + budget + last

/-- On the primitive line (r²,r(r+1),(r+1)²) the bound after division
by the coefficient content stays within a factor nine of the squared height. -/
theorem progression_norm {r : ℤ} (rp : 0 < r) :
    let K := r^3+(r+1)^3
    let L := r^3
    let n := 2*r+1
    let z := (r+1)^2
    let G := coefficientContent K L r n
    G=3*r*(r+1)*n ∧ G*z^2 < normBound K r n ∧ normBound K r n < 9*G*z^2 := by
  let K := r^3+(r+1)^3
  let L := r^3
  let n := 2*r+1
  let G := coefficientContent K L r n
  have fact := (square_root_sharp rp).1
  change endpointFactor K L r n=G*(r+1)^2*(r+1) at fact
  have ge : G=3*r*(r+1)*n := by
    apply mul_right_cancel₀ (by positivity : (r+1)^3 ≠ 0)
    dsimp [K,L,n,endpointFactor] at fact ⊢
    linear_combination -fact
  change G=_ ∧ G*((r+1)^2)^2 < _ ∧ _ < 9*G*((r+1)^2)^2
  rw [ge]
  refine ⟨rfl,?_,?_⟩ <;> apply sub_pos.mp <;> dsimp [K,n,normBound] <;> ring_nf <;> positivity

#print axioms progression_norm
#print axioms line_norms
#print axioms quartic_norm
#print axioms crossed_norm_bound
end OMA.SemiMagicCubes.WholeSquareReverseLineNorm
