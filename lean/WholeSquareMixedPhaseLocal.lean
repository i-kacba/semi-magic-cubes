import WholeSquareRectangleGapLocal
import WholeSquareSexticPhaseNorm

/-! A phase prime may be invisible in the cubic class of the six-gap
product while occupying every mixed class. -/
namespace OMA.SemiMagicCubes.WholeSquareMixedPhaseLocal

open ResearchClaims WholeSquareRectangleGapLocal
open WholeSquareNineCornerCharts (left right pairIndex)
abbrev I := Fin 3

def rows (p : ℤ) (n : ℕ) : I→ℤ := ![0,1,p^(3*n)]
def profile (w : ℤ) : I→ℤ := ![0,1,w]
def step (p : ℤ) (n : ℕ) : ℤ := p^(6*n+1)
def cols (p w : ℤ) (n : ℕ) : I→ℤ := fun j => p^(6*n)*(1+p*profile w j)

theorem gap_values (p w : ℤ) (n : ℕ) :
    axisGap (rows p n)=![p^(3*n)-1,p^(3*n),1] ∧
    axisGap (cols p w n)=![step p n*(w-1),step p n*w,step p n] := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [axisGap,rows,cols,step,profile,left,right,pairIndex,indexPair,pow_succ] <;> ring

def localInvariant (p w : ℤ) (n : ℕ) : ℤ :=
  p^(3*n+3)*(p^(3*n)-1)*w*(w-1)

theorem normalized_product (p w : ℤ) (n : ℕ) :
    six (rows p n) (cols p w n)=(p^(3*n))^6*localInvariant p w n := by
  rw [six,(gap_values p w n).1,(gap_values p w n).2,Fin.prod_univ_three,Fin.prod_univ_three]
  simp [Matrix.cons_val_two,step,localInvariant]
  rw [show 6*n+1=3*n+3*n+1 by omega]
  simp only [pow_add]
  ring

private theorem unit_val {p : ℕ} {a : ℤ} (ha : 0<a) (hp : a<p) :
    padicValInt p a=0 :=
  padicValInt.eq_zero_of_not_dvd (fun hd => (not_le_of_gt hp) (Int.le_of_dvd ha hd))

private theorem row_sub_unit {p : ℕ} [f : Fact p.Prime] {n : ℕ} (hn : 0<n) :
    ¬ (p:ℤ) ∣ (p:ℤ)^(3*n)-1 := by
  intro hd
  have pow : (p:ℤ)∣(p:ℤ)^(3*n) := dvd_pow_self _ (by omega)
  have one : (1:ℤ)=(p:ℤ)^(3*n)-((p:ℤ)^(3*n)-1) := by ring
  exact (Nat.prime_iff_prime_int.mp f.out).not_dvd_one (one ▸ dvd_sub pow hd)

theorem all_mixed_digits {p : ℕ} [f : Fact p.Prime] {n : ℕ} (hn : 0<n)
    {w : ℤ} (wl : 1<w) (wh : w<p) (i j : I) :
    padicValInt p (axisGap (rows p n) i*axisGap (cols p w n) j)%3=1 := by
  have pn : (p:ℤ)≠0 := by exact_mod_cast f.out.ne_zero
  have tpos : 1<(p:ℤ)^(3*n) :=
    one_lt_pow₀ (by exact_mod_cast f.out.one_lt) (by omega)
  have v₀ : padicValInt p ((p:ℤ)^(3*n)-1)=0 := padicValInt.eq_zero_of_not_dvd (row_sub_unit hn)
  have v₁ : padicValInt p ((p:ℤ)^(3*n))=3*n := by
    rw [WholeSquareBlackboard.padicValInt_pow pn,padicValInt_self,mul_one]
  have hw : padicValInt p w=0 := unit_val (by omega) wh
  have hw' : padicValInt p (w-1)=0 := unit_val (by omega) (by omega)
  have st : padicValInt p (step p n)=6*n+1 := by
    rw [step,WholeSquareBlackboard.padicValInt_pow pn,padicValInt_self,mul_one]
  have stn : step p n≠0 := pow_ne_zero _ pn
  have vr : 0<axisGap (rows p n) i ∧ padicValInt p (axisGap (rows p n) i)%3=0 := by
    rw [(gap_values (p:ℤ) w n).1]
    rcases WholeSquareCubicSlopeDet.three_cases i with rfl|rfl|rfl
    · exact ⟨sub_pos.mpr tpos,by change padicValInt p ((p:ℤ)^(3*n)-1)%3=0; rw [v₀]⟩
    · refine ⟨(by decide : (0:ℤ)<1).trans tpos,?_⟩
      change padicValInt p ((p:ℤ)^(3*n))%3=0
      rw [v₁]
      omega
    · exact ⟨by change (0:ℤ)<1; decide,
        by change padicValInt p (1:ℤ)%3=0; rw [padicValInt.one]⟩
  have hpstep : 0<step p n := pow_pos (by exact_mod_cast f.out.pos) _
  have hc : 0<axisGap (cols p w n) j ∧ padicValInt p (axisGap (cols p w n) j)=6*n+1 := by
    rw [(gap_values (p:ℤ) w n).2]
    rcases WholeSquareCubicSlopeDet.three_cases j with rfl|rfl|rfl
    · refine ⟨mul_pos hpstep (by omega),?_⟩
      change padicValInt p (step p n*(w-1))=6*n+1
      rw [padicValInt.mul stn (by omega),st,hw',add_zero]
    · refine ⟨mul_pos hpstep (by omega),?_⟩
      change padicValInt p (step p n*w)=6*n+1
      rw [padicValInt.mul stn (by omega),st,hw,add_zero]
    · exact ⟨hpstep,st⟩
  rw [padicValInt.mul vr.1.ne' hc.1.ne',hc.2]
  omega

def depth (n : ℕ) : I→ℕ := ![2*n,0,n]

def normalizedCube (p w : ℤ) (n : ℕ) (i j : I) : ℤ :=
  (![1+p*profile w j,1+cols p w n j,1+p^(3*n)*(1+p*profile w j)] : I→ℤ) i

def branch {p : ℕ} (z : ZMod p) (i j : I) : ZMod p :=
  (![(![1,1,z] : I→ZMod p) j,1,z^j.val] : I→ZMod p) i

theorem nine_local {p : ℕ} [Fact p.Prime] (hp : 3<p) {n : ℕ} (hn : 0<n)
    (w : ℤ) (z : ZMod p) (z3 : z^3=1) :
    ∃ x y : Grid ℤ_[p],
      (∀ i j, x i j=((p:ℕ):ℤ_[p])^(depth n i)*y i j) ∧
      (∀ i j, PadicInt.toZMod (y i j)=branch z i j) ∧
      (∀ i j, x i j^3=(values (rows p n) (cols p w n) i j:ℤ_[p])) ∧
      (∀ i j, x i j^3+x 0 0^3=x i 0^3+x 0 j^3) := by
  have z23 : (z^2)^3=1 := by rw [←pow_mul,show (2:ℕ)*3=3*2 by decide,pow_mul,z3,one_pow]
  have b3 (i j : I) : (branch z i j)^3=1 := by
    fin_cases i <;> fin_cases j <;> simp [branch,Matrix.cons_val_two,z3,z23]
  have B (i j : I) : (normalizedCube p w n i j:ZMod p)=1 := by
    have H (k : ℕ) (hk : k≠0) : (((p:ℤ)^k:ℤ):ZMod p)=0 := by
      push_cast
      rw [ZMod.natCast_self,zero_pow hk]
    fin_cases i <;> simp [normalizedCube,cols,Matrix.cons_val_two,H,show 6*n≠0 by omega,show 3*n≠0 by omega]
  have lift (i j : I) : ∃ t : ℤ_[p], t^3=(normalizedCube p w n i j:ℤ_[p]) ∧
      PadicInt.toZMod t=branch z i j := by
    let a : ℤ := (branch z i j).val
    have ae : (a:ZMod p)=branch z i j := by simp [a]
    have an : (a:ZMod p)≠0 := by
      intro h
      have h₃ := b3 i j
      rw [←ae,h,zero_pow (by decide : (3:ℕ)≠0)] at h₃
      exact zero_ne_one h₃
    have three : (3:ZMod p)≠0 := by
      intro h
      have d := (ZMod.natCast_eq_zero_iff 3 p).mp h
      exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) d)
    obtain ⟨t,c,d⟩ := RowPrimePatternControl.root_near (u:=normalizedCube p w n i j) (A:=a)
      (by push_cast; exact mul_ne_zero three (pow_ne_zero _ an))
      (by push_cast; rw [ae,b3,B,sub_self])
    exact ⟨t,c,d.trans ae⟩
  choose y cy ry using lift
  let x (i j : I) : ℤ_[p] := (p:ℤ_[p])^(depth n i)*y i j
  have cub (i j : I) : x i j^3=(values (rows p n) (cols p w n) i j:ℤ_[p]) := by
    rw [show x i j=(p:ℤ_[p])^(depth n i)*y i j from rfl,mul_pow,cy,←pow_mul]
    fin_cases i <;> simp [depth,normalizedCube,values,rows,cols,Matrix.cons_val_two]
    all_goals
      first
      | rw [show (2*n)*3=6*n by omega]; exact Or.inl rfl
      | rw [show 6*n=3*n+3*n by omega,pow_add]; ring
  refine ⟨x,y,fun _ _ => rfl,ry,cub,?_⟩
  intro i j
  simp only [cub,values,Int.cast_add]
  ring

/-- The normalized six-gap invariant can be a cube in the same local
field in which every one of the nine mixed exponents has digit one. -/
theorem invariant_cube {p : ℕ} [Fact p.Prime] (hp : 3<p) {n : ℕ} (hn : 0<n)
    {w : ℤ} (hw : (w:ZMod p)^2-(w:ZMod p)+1=0) :
    ∃ r : ℤ_[p], r^3=(localInvariant p w n:ℤ_[p]) := by
  let U : ℤ := ((p:ℤ)^(3*n)-1)*w*(w-1)
  have zp : ((p:ℤ):ZMod p)=0 := by simp
  have unit : (U:ZMod p)=1 := by
    simp only [U,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_one,zp,
      zero_pow (show 3*n≠0 by omega),zero_sub]
    linear_combination -hw
  have three : (3:ZMod p)≠0 := by
    intro h
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  obtain ⟨a,ha,_⟩ := RowPrimePatternControl.root_near (u:=U) (A:=1)
    (by simpa using three) (by simp [unit])
  refine ⟨(p:ℤ_[p])^(n+1)*a,?_⟩
  rw [mul_pow,ha,←pow_mul,show (n+1)*3=3*n+3 by omega]
  simp only [localInvariant,U,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  ring

def jet {R : Type} [CommRing R] (z s w a b c : R) : Grid R :=
  ![![a,b,c],![1,1,1],![1,z*(1+s),z^2*(1+s*w)]]

theorem first_coefficient {R : Type} [CommRing R] (z s w a b c : R) (z3 : z^3=1) :
    WholeSquareSexticPhaseNorm.even (jet z s w a b c)-
      z*WholeSquareSexticPhaseNorm.odd (jet z s w a b c)=
      s*(z^2*a*(w-1)-b*w+z*c) := by
  change a*1*(z^2*(1+s*w))+b*1*1+c*1*(z*(1+s)) -
    z*(a*1*(z*(1+s))+b*1*(z^2*(1+s*w))+c*1*1)=_
  linear_combination -b*(1+s*w)*z3

/-- The two active line depths alone put their width cube into the
intrinsic invariant. This uses the joint axial depth and the full gcd. -/
theorem width_budget {p : ℕ} [Fact p.Prime] {k f : ℕ} {H D X : ℤ}
    (hn : H≠0) (xn : X≠0) (eq : D=H^6*X)
    (scale : padicValInt p H ≤ k+2*f)
    (gap : (p:ℤ)^(3*f+9*(k+f)) ∣ D) :
    (p:ℤ)^(3*k) ∣ X := by
  have dn : D≠0 := by rw [eq]; exact mul_ne_zero (pow_ne_zero 6 hn) xn
  have lo := ((padicValInt_dvd_iff (p:=p) _ _).mp gap).resolve_left dn
  rw [eq,padicValInt.mul (pow_ne_zero 6 hn) xn,
    WholeSquareBlackboard.padicValInt_pow hn] at lo
  exact (padicValInt_dvd_iff (p:=p) _ _).mpr (Or.inr (by omega))

#print axioms gap_values
#print axioms normalized_product
#print axioms all_mixed_digits
#print axioms nine_local
#print axioms first_coefficient
#print axioms invariant_cube
#print axioms width_budget

end OMA.SemiMagicCubes.WholeSquareMixedPhaseLocal
