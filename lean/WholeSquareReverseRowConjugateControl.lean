import WholeSquareReverseRowConjugate

/-! Quadratic growth of the remaining quotient on complete lines with
fixed rational endpoints, and the condition for gluing conjugate lines. -/
namespace OMA.SemiMagicCubes.WholeSquareReverseRowConjugate

def conjugateNumerator (S N : ℤ) : ℤ := N/(Int.gcd S N : ℤ)

theorem conjugate_scale {c S N : ℤ} (cp : 0 < c) (sp : 0 < S) :
    conjugateNumerator (c*S) (c*N)=conjugateNumerator S N := by
  let d : ℤ := Int.gcd S N
  let v := conjugateNumerator S N
  have ep : v*d=N := Int.ediv_mul_cancel (Int.gcd_dvd_right ..)
  have dn : d≠0 := by
    dsimp [d]
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left N sp.ne').ne'
  have cg : (Int.gcd (c*S) (c*N):ℤ)=c*d := by
    rw [Int.gcd_mul_left,Nat.cast_mul,←Int.eq_natAbs_of_nonneg cp.le]
  unfold conjugateNumerator
  rw [cg]
  change c*N/(c*d)=v
  exact Int.ediv_eq_of_eq_mul_right (mul_ne_zero cp.ne' dn)
    (by linear_combination -c*ep)

/-- For fixed endpoints a,b and a middle root with reduced denominator d,
the conjugate numerator grows at least quadratically in d. A common
content of the three integer roots can be divided out by conjugate_scale. -/
theorem fixed_endpoints_control {a b d y t m n : ℤ}
    (ap : 0 < a) (ab : a < b) (dp : 0 < d) (lo : a*d < y) (hi : y < b*d)
    (co : IsCoprime y d) (tp : 0 < t)
    (left : y=a*d+t*m) (right : b*d=a*d+t*n) :
    let S := a*d+y+b*d
    let N := (b*d)*n+(a*d)*(n-m)
    let C := a^2+a*b+b^2
    b*d^2 < C*conjugateNumerator S N ∧
      conjugateNumerator S N ≤ (b*d)^2 := by
  dsimp only
  let S := a*d+y+b*d
  let N := (b*d)*n+(a*d)*(n-m)
  let C := a^2+a*b+b^2
  let g : ℤ := Int.gcd S N
  let v := conjugateNumerator S N
  have ep : v*g=N := Int.ediv_mul_cancel (Int.gcd_dvd_right ..)
  have yp := (mul_pos ap dp).trans lo
  have bp := ap.trans ab
  have sp : 0 < S := by dsimp [S]; positivity
  have gp : 0 < g := by
    dsimp [g]
    exact_mod_cast Int.gcd_pos_of_ne_zero_left N sp.ne'
  obtain ⟨r,s,rs⟩ := co
  have ct : IsCoprime t d := ⟨r*m,s+r*a,by linear_combination rs-r*left⟩
  have tb : t∣b-a := by
    apply ct.dvd_of_dvd_mul_right
    exact ⟨n,by linear_combination right⟩
  have tbound : t ≤ b-a := Int.le_of_dvd (sub_pos.mpr ab) tb
  have cs : IsCoprime S d := ⟨r,s-r*(a+b),by dsimp [S]; linear_combination rs⟩
  obtain ⟨f,h,e⟩ := cs
  obtain ⟨k,hk⟩ : g∣S := Int.gcd_dvd_left ..
  have cg : IsCoprime g d := ⟨f*k,h,by linear_combination e-f*hk⟩
  have eval : t*N=(b*d)^2-a*d*y := by
    dsimp [N]
    linear_combination -(b*d)*right+(a*d)*(left-right)
  have cg' : g∣C := by
    apply (cg.pow_right (n:=2)).dvd_of_dvd_mul_right
    rw [show C*d^2=t*N+(a*d)*S by rw [eval]; dsimp [C,S]; ring]
    exact dvd_add ((Int.gcd_dvd_right S N).mul_left _) ((Int.gcd_dvd_left S N).mul_left _)
  have cp : 0 < C := by dsimp [C]; positivity
  have gbound := Int.le_of_dvd cp cg'
  have low : b*(b-a)*d^2 < t*N := by
    rw [eval]
    have p := mul_lt_mul_of_pos_left hi (mul_pos ap dp)
    nlinarith only [p]
  have np := pos_of_mul_pos_right (lt_trans (by positivity : 0 < b*(b-a)*d^2) low) tp.le
  have vp : 0 < v := pos_of_mul_pos_left (by rw [ep]; exact np) gp.le
  have ncap : N ≤ C*v := by
    rw [←ep,mul_comm v g]
    exact mul_le_mul_of_nonneg_right gbound vp.le
  have final : (b*d^2)*(b-a) < (C*v)*(b-a) := calc
    _ = b*(b-a)*d^2 := by ring
    _ < t*N := low
    _ ≤ (b-a)*(C*v) := mul_le_mul tbound ncap np.le (sub_nonneg.mpr ab.le)
    _ = _ := by ring
  refine ⟨lt_of_mul_lt_mul_right final (sub_nonneg.mpr ab.le),?_⟩
  have one : (1:ℤ) ≤ t := by omega
  have one' : (1:ℤ) ≤ g := by omega
  calc
    v = v*1 := by ring
    _ ≤ v*g := mul_le_mul_of_nonneg_left one' vp.le
    _ = N := ep
    _ = 1*N := by ring
    _ ≤ t*N := mul_le_mul_of_nonneg_right one np.le
    _ ≤ (b*d)^2 := by rw [eval]; exact sub_le_self _ (by positivity)

open WholeSquareReverseRowHeight in
/-- The primitive geometric progression (r²,r(r+1),(r+1)²) attains
z=v² after all coefficient content has been removed. -/
theorem square_root_sharp {r : ℤ} (rp : 0 < r) :
    let x := r^2
    let y := r*(r+1)
    let z := (r+1)^2
    let K := r^3+(r+1)^3
    let L := r^3
    let n := 2*r+1
    let G := coefficientContent K L r n
    endpointFactor K L r n = G*z*(r+1) ∧ z=(r+1)^2 := by
  dsimp only
  let x := r^2
  let y := r*(r+1)
  let z := (r+1)^2
  let K := r^3+(r+1)^3
  let L := r^3
  let n := 2*r+1
  let G := coefficientContent K L r n
  let S := x+y+z
  let N := z*n+x*(n-r)
  have f := conjugate_factor (x:=x) (y:=y) (z:=z) (t:=1) (m:=r) (n:=n) (K:=K) (L:=L)
    (pow_pos rp 2) (by decide) rp (by dsimp [n]; omega) (by dsimp [K]; positivity)
    ⟨0,1,by ring⟩ (by dsimp [x,y]; ring) (by dsimp [x,z,n]; ring)
    (by dsimp [x,y,z,K,L]; ring)
  dsimp only at f
  have sp : 0 < S := by dsimp [S,x,y,z]; positivity
  have ne : N=S*(r+1) := by dsimp [N,S,x,y,z,n]; ring
  have gcd : (Int.gcd S N:ℤ)=S := Int.gcd_eq_left_iff_dvd sp.le |>.mpr ⟨r+1,ne⟩
  have v : N/(Int.gcd S N:ℤ)=r+1 := by rw [gcd,ne,Int.mul_ediv_cancel_left _ sp.ne']
  have out := f.2.2.1
  change endpointFactor K L r n=G*z*(N/(Int.gcd S N:ℤ)) at out
  rw [v] at out
  exact ⟨out,rfl⟩

/-- Apply the line estimate to the three primitive endpoints in either
orientation, using the existing product bound for the grid height. -/
theorem three_line_power {Z z₀ z₁ z₂ q₀ q₁ q₂ : ℤ}
    (p₀ : 0 < z₀) (p₁ : 0 < z₁) (p₂ : 0 < z₂) (ht : Z < z₀*z₁*z₂)
    (h₀ : z₀^3 < 9*q₀^2) (h₁ : z₁^3 < 9*q₁^2) (h₂ : z₂^3 < 9*q₂^2) :
    Z^3 < 729*(q₀*q₁*q₂)^2 := by
  have a₀ := pow_pos p₀ 3
  have a₁ := pow_pos p₁ 3
  have a₂ := pow_pos p₂ 3
  have b₀ := a₀.trans h₀
  have b₁ := a₁.trans h₁
  have e₀ := mul_lt_mul_of_pos_right h₀ (mul_pos a₁ a₂)
  have e₁ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₁ b₀) a₂
  have e₂ := mul_lt_mul_of_pos_left h₂ (mul_pos b₀ b₁)
  calc
    _ < (z₀*z₁*z₂)^3 := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)) ht
    _ = z₀^3*(z₁^3*z₂^3) := by ring
    _ < (9*q₀^2)*(z₁^3*z₂^3) := e₀
    _ = ((9*q₀^2)*z₁^3)*z₂^3 := by ring
    _ < ((9*q₀^2)*(9*q₁^2))*z₂^3 := e₁
    _ < ((9*q₀^2)*(9*q₁^2))*(9*q₂^2) := e₂
    _ = _ := by ring

def polar {R : Type} [Ring R] (x y z : R) : R := x^2-y*z
def conjugateNorm {R : Type} [Ring R] (x y z : R) : R := x^3+y^3+z^3-3*x*y*z

theorem conjugate_coordinates {x y z t m n d u v : ℤ}
    (left : y=x+t*m) (right : z=x+t*n) (ss : u*d=x+y+z)
    (nn : v*d=z*n+x*(n-m)) :
    t*d*(v-u*n)=polar x y z ∧ t*d*(v-u*(n-m))=polar y z x ∧
      t*d*v=polar z x y := by
  have e : t*(z*n+x*(n-m))=polar z x y := by
    unfold polar
    linear_combination -z*right+x*(left-right)
  have f : t*n=z-x := by linear_combination -right
  have h : t*(n-m)=z-y := by linear_combination left-right
  refine ⟨?_,?_,?_⟩
  · calc
      _ = t*(z*n+x*(n-m))-(t*n)*(x+y+z) := by
        linear_combination t*nn-t*n*ss
      _ = _ := by rw [e,f]; unfold polar; ring
  · calc
      _ = t*(z*n+x*(n-m))-(t*(n-m))*(x+y+z) := by
        linear_combination t*nn-t*(n-m)*ss
      _ = _ := by rw [e,h]; unfold polar; ring
  · rw [←e]
    linear_combination t*nn

theorem polar_gap {R : Type} [CommRing R] (x y z : R) :
    (polar z x y)^3-(polar x y z)^3=(z^3-x^3)*conjugateNorm x y z := by
  unfold polar conjugateNorm
  ring

theorem polar_involution {R : Type} [CommRing R] (x y z : R) :
    polar (polar x y z) (polar y z x) (polar z x y)=x*conjugateNorm x y z := by
  unfold polar conjugateNorm
  ring

/-- Two original parallel lines acquire the same new cube gaps after
rational rescaling precisely when their polar norms have a common cube
class. The outer equality then implies the inner equality as well. -/
theorem parallel_conjugate_gluing {x y z a b c r s : ℚ}
    (outer : z^3-x^3=c^3-a^3) (inner : y^3-x^3=b^3-a^3)
    (nz : c^3-a^3≠0) :
    (r^3*((polar z x y)^3-(polar x y z)^3)=s^3*((polar c a b)^3-(polar a b c)^3) ∧
      r^3*((polar y z x)^3-(polar x y z)^3)=s^3*((polar b c a)^3-(polar a b c)^3)) ↔
      r^3*conjugateNorm x y z=s^3*conjugateNorm a b c := by
  have f (x y z : ℚ) :
      (polar y z x)^3-(polar x y z)^3=(y^3-x^3)*conjugateNorm x y z := by
    unfold polar conjugateNorm
    ring
  rw [polar_gap,polar_gap,f,f,outer,inner]
  constructor
  · intro ⟨out,_⟩
    apply mul_left_cancel₀ nz
    linear_combination out
  · intro h
    exact ⟨by linear_combination (c^3-a^3)*h,by linear_combination (b^3-a^3)*h⟩

#print axioms conjugate_scale
#print axioms fixed_endpoints_control
#print axioms square_root_sharp
#print axioms three_line_power
#print axioms conjugate_coordinates
#print axioms polar_gap
#print axioms polar_involution
#print axioms parallel_conjugate_gluing

end OMA.SemiMagicCubes.WholeSquareReverseRowConjugate
