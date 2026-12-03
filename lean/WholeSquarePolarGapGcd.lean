import Mathlib

/-! Exact cancellation in a primitive polar line, including the prime 3. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarGapGcd

def Q (m n : ℤ) := m^2-m*n+n^2
def lineS (x t m n : ℤ) := 3*x+t*(m+n)
def lineN (x t m n : ℤ) := (2*n-m)*x+t*n^2
def normA (x t m : ℤ) := 3*x^2+3*x*t*m+t^2*m^2

theorem prime_to_steps {m n : ℤ} (co : IsCoprime m n) :
    IsCoprime (Q m n) m ∧ IsCoprime (Q m n) n ∧ IsCoprime (Q m n) (n-m) := by
  obtain ⟨a,b,e⟩ := co.symm.pow_left (m:=2)
  obtain ⟨c,d,f⟩ := co.pow_left (m:=2)
  have cl : IsCoprime m (n-m) := by
    obtain ⟨r,s,h⟩ := co
    exact ⟨r+s,s,by linear_combination h⟩
  obtain ⟨r,s,h⟩ := cl.pow_left (m:=2)
  refine ⟨⟨a,b-a*(m-n),?_⟩,⟨c,d-c*(n-m),?_⟩,⟨r,s-r*n,?_⟩⟩
  · unfold Q
    linear_combination e
  · unfold Q
    linear_combination f
  · unfold Q
    linear_combination h

private theorem k3 {a : ℤ} (h : ¬ (3:ℤ) ∣ a) : IsCoprime a 3 := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have ds : Int.gcd a 3 ∣ 3 := by exact_mod_cast Int.gcd_dvd_right a 3
  rcases (Nat.dvd_prime Nat.prime_three).mp ds with e|e
  · exact e
  · have l := Int.gcd_dvd_left a 3
    rw [e] at l
    exact (h l).elim

private theorem residue_three :
    ∀ m n x t : ZMod 3, (m≠0 ∨ n≠0) → m^2-m*n+n^2=0 →
      3*x^2+3*x*t*n+t^2*n^2=0 → t=0 ∧ m+n=0 := by
  decide +kernel

private theorem residue_nine :
    ∀ m n : ZMod 9, m^2-m*n+n^2=0 → m^3=0 ∧ n^3=0 := by
  decide +kernel

theorem Q_not_nine {m n : ℤ} (co : IsCoprime m n) : ¬ (9:ℤ)∣Q m n := by
  intro h
  have h9 := (ZMod.intCast_zmod_eq_zero_iff_dvd (Q m n) 9).mpr h
  simp only [Q,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow] at h9
  obtain ⟨a,b⟩ := residue_nine (m:ZMod 9) (n:ZMod 9) h9
  have e : (9:ℤ)∣m^3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; exact a)
  have f : (9:ℤ)∣n^3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast; exact b)
  have p := Nat.prime_iff_prime_int.mp Nat.prime_three
  exact p.not_isUnit (co.isUnit_of_dvd'
    (p.dvd_of_dvd_pow ((by decide : (3:ℤ)∣9).trans e))
    (p.dvd_of_dvd_pow ((by decide : (3:ℤ)∣9).trans f)))

private theorem cast_unit_pair {m n : ℤ} (co : IsCoprime m n) :
    (m:ZMod 3)≠0 ∨ (n:ZMod 3)≠0 := by
  by_contra! h
  obtain ⟨a,b,e⟩ := co
  have u := congrArg (Int.castRingHom (ZMod 3)) e
  simp [h.1,h.2] at u

private theorem three_branch {x t m n : ℤ} (co : IsCoprime m n)
    (Q3 : (3:ℤ)∣Q m n) (B3 : (3:ℤ)∣normA x t n) :
    (3:ℤ)∣t ∧ (3:ℤ)∣m+n := by
  have a := (ZMod.intCast_zmod_eq_zero_iff_dvd (Q m n) 3).mpr Q3
  have b := (ZMod.intCast_zmod_eq_zero_iff_dvd (normA x t n) 3).mpr B3
  simp only [Q,normA,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at a b
  obtain ⟨c,d⟩ := residue_three (m:ZMod 3) (n:ZMod 3) (x:ZMod 3) (t:ZMod 3)
    (cast_unit_pair co) a b
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp c,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; exact d)⟩

private theorem three_lines {x t m n : ℤ} (ht : (3:ℤ)∣t) (hs : (3:ℤ)∣m+n) :
    (3:ℤ)∣lineS x t m n ∧ (3:ℤ)∣lineN x t m n := by
  unfold lineS lineN
  have id : (2*n-m)=3*n-(m+n) := by ring
  rw [id]
  exact ⟨dvd_add (dvd_mul_right ..) (ht.mul_right _),
    dvd_add ((dvd_sub (dvd_mul_right ..) hs).mul_right _) (ht.mul_right _)⟩

private theorem two_dvd_linear {a b k e : ℤ} (co : IsCoprime a b)
    (ha : k∣a*e) (hb : k∣b*e) : k∣e := by
  obtain ⟨r,s,eq⟩ := co
  rw [show e=r*(a*e)+s*(b*e) by linear_combination -e*eq]
  exact dvd_add (ha.mul_left _) (hb.mul_left _)

theorem primitive_line_content {x y z t m n : ℤ} (co : IsCoprime m n)
    (left : y=x+t*m) (right : z=x+t*n) :
    (Int.gcd x (Int.gcd y z:ℤ):ℤ)=(Int.gcd x t:ℤ) := by
  let D : ℤ := Int.gcd x (Int.gcd y z:ℤ)
  let d : ℤ := Int.gcd x t
  have Dx : D∣x := Int.gcd_dvd_left ..
  obtain ⟨Dy,Dz⟩ := Int.dvd_coe_gcd_iff.mp
    (show D∣(Int.gcd y z:ℤ) from Int.gcd_dvd_right ..)
  have a : D∣m*t := by
    rw [show m*t=y-x by linear_combination -left]
    exact dvd_sub Dy Dx
  have b : D∣n*t := by
    rw [show n*t=z-x by linear_combination -right]
    exact dvd_sub Dz Dx
  have dt : d∣t := Int.gcd_dvd_right ..
  have dx : d∣x := Int.gcd_dvd_left ..
  have dy : d∣y := by rw [left]; exact dvd_add dx (dt.mul_right _)
  have dz : d∣z := by rw [right]; exact dvd_add dx (dt.mul_right _)
  exact Int.dvd_antisymm (by positivity) (by positivity)
    (Int.dvd_coe_gcd Dx (two_dvd_linear co a b))
    (Int.dvd_coe_gcd dx (Int.dvd_coe_gcd dy dz))

theorem adjugate_dvd_Q {x t m n : ℤ} (co : IsCoprime x t) :
    (Int.gcd (lineS x t m n) (lineN x t m n):ℤ) ∣ Q m n := by
  let S := lineS x t m n
  let N := lineN x t m n
  let d : ℤ := Int.gcd S N
  have ds : d∣S := Int.gcd_dvd_left ..
  have dn : d∣N := Int.gcd_dvd_right ..
  have a : d∣x*Q m n := by
    rw [show x*Q m n=n^2*S-(m+n)*N by dsimp [Q,S,N,lineS,lineN]; ring]
    exact dvd_sub (ds.mul_left _) (dn.mul_left _)
  have b : d∣t*Q m n := by
    rw [show t*Q m n=3*N-(2*n-m)*S by dsimp [Q,S,N,lineS,lineN]; ring]
    exact dvd_sub (dn.mul_left _) (ds.mul_left _)
  exact two_dvd_linear co a b

private theorem reverse_at_units {x t m n f : ℤ} (ct : IsCoprime x t)
    (l : IsCoprime (Q m n) (n-m)) (f3 : IsCoprime f 3)
    (fq : f∣Q m n) (fa : f∣normA x t m) (fb : f∣normA x t n) :
    f∣lineS x t m n ∧ f∣lineN x t m n := by
  let S := lineS x t m n
  let N := lineN x t m n
  have ts : f∣t*S := by
    apply (l.of_isCoprime_of_dvd_left fq).dvd_of_dvd_mul_right
    rw [show t*S*(n-m)=normA x t n-normA x t m by dsimp [S,lineS,normA]; ring]
    exact dvd_sub fb fa
  have tn : f∣3*t*N := by
    rw [show 3*t*N=(2*n-m)*(t*S)+t^2*Q m n by dsimp [S,N,lineS,lineN,Q]; ring]
    exact dvd_add (ts.mul_left _) (fq.mul_left _)
  have xs : f∣x*(3*S) := by
    rw [show x*(3*S)=3*normA x t n-3*t*N by dsimp [S,N,lineS,lineN,normA]; ring]
    exact dvd_sub (fb.mul_left _) tn
  have tr : f∣t*(3*S) := by rw [show t*(3*S)=3*(t*S) by ring]; exact ts.mul_left _
  have s : f∣S := f3.dvd_of_dvd_mul_left (two_dvd_linear ct xs tr)
  refine ⟨s,f3.dvd_of_dvd_mul_left ?_⟩
  rw [show 3*N=(2*n-m)*S+t*Q m n by dsimp [S,N,Q,lineS,lineN]; ring]
  exact dvd_add (s.mul_left _) (fq.mul_left _)

private theorem reverse_divisors {x t m n f : ℤ} (ct : IsCoprime x t) (co : IsCoprime m n)
    (fq : f∣Q m n) (fa : f∣normA x t m) (fb : f∣normA x t n) :
    f∣lineS x t m n ∧ f∣lineN x t m n := by
  have l := (prime_to_steps co).2.2
  by_cases f3 : (3:ℤ)∣f
  · have f₃ := f3
    obtain ⟨k,hk⟩ := f3
    have d : k∣f := ⟨3,by rw [hk,mul_comm]⟩
    have nc : ¬(3:ℤ)∣k := by
      intro r
      apply Q_not_nine co
      rw [hk] at fq
      have h : (9:ℤ)∣3*k := by simpa only [show (3:ℤ)*3=9 by decide] using mul_dvd_mul (dvd_refl (3:ℤ)) r
      exact h.trans fq
    have a := reverse_at_units ct l (k3 nc) (d.trans fq) (d.trans fa) (d.trans fb)
    have b := three_branch co (f₃.trans fq) (f₃.trans fb)
    have c := three_lines (x:=x) b.1 b.2
    rw [hk]
    exact ⟨(k3 nc).symm.mul_dvd c.1 a.1,(k3 nc).symm.mul_dvd c.2 a.2⟩
  · exact reverse_at_units ct l (k3 f3) fq fa fb

/-- The polar reduction is exactly the part of h/t supported to
the depths in Q, with no exception at the ramified prime. -/
theorem exact_polar_content {x y z t m n : ℤ} (tp : 0 < t)
    (ct : IsCoprime x t) (co : IsCoprime m n)
    (left : y=x+t*m) (right : z=x+t*n) :
    let h : ℤ := Int.gcd (y^3-x^3) (z^3-x^3)
    (Int.gcd (x+y+z) (z*n+x*(n-m)):ℤ) = (Int.gcd (Q m n) (h/t):ℤ) := by
  let h : ℤ := Int.gcd (y^3-x^3) (z^3-x^3)
  let S := lineS x t m n
  let N := lineN x t m n
  let A := normA x t m
  let B := normA x t n
  let d : ℤ := Int.gcd S N
  let c : ℤ := Int.gcd (Q m n) (h/t)
  have aa : y^3-x^3=t*(m*A) := by rw [left]; dsimp [A,normA]; ring
  have bb : z^3-x^3=t*(n*B) := by rw [right]; dsimp [B,normA]; ring
  have hg : h/t=(Int.gcd (m*A) (n*B):ℤ) := by
    dsimp [h]
    rw [aa,bb,Int.gcd_mul_left,Nat.cast_mul,←Int.eq_natAbs_of_nonneg tp.le,Int.mul_ediv_cancel_left _ tp.ne']
  have dQ : d∣Q m n := adjugate_dvd_Q (m:=m) (n:=n) ct
  have ds : d∣S := Int.gcd_dvd_left ..
  have dn : d∣N := Int.gcd_dvd_right ..
  have db : d∣B := by
    rw [show B=x*S+t*N by dsimp [B,S,N,normA,lineS,lineN]; ring]
    exact dvd_add (ds.mul_left _) (dn.mul_left _)
  have da : d∣A := by
    rw [show A=B-(t*(n-m))*S by dsimp [A,B,S,normA,lineS]; ring]
    exact dvd_sub db (ds.mul_left _)
  have dc : d∣c := by
    apply Int.dvd_coe_gcd dQ
    rw [hg]
    exact Int.dvd_coe_gcd (da.mul_left _) (db.mul_left _)
  have cq : c∣Q m n := Int.gcd_dvd_left ..
  have ch : c∣h/t := Int.gcd_dvd_right ..
  rw [hg] at ch
  obtain ⟨ca,cb⟩ := Int.dvd_coe_gcd_iff.mp ch
  have p := prime_to_steps co
  have ac := (p.1.of_isCoprime_of_dvd_left cq).dvd_of_dvd_mul_left ca
  have bc := (p.2.1.of_isCoprime_of_dvd_left cq).dvd_of_dvd_mul_left cb
  have cd := reverse_divisors ct co cq ac bc
  have eq : d=c := Int.dvd_antisymm (by dsimp [d]; positivity) (by dsimp [c]; positivity)
    dc (Int.dvd_coe_gcd cd.1 cd.2)
  have es : x+y+z=S := by rw [left,right]; dsimp [S,lineS]; ring
  have en : z*n+x*(n-m)=N := by rw [right]; dsimp [N,lineN]; ring
  rw [es,en]
  exact eq

theorem at_three {x t m n : ℤ} (ct : IsCoprime x t) (co : IsCoprime m n) :
    ((3:ℤ) ∣ (Int.gcd (lineS x t m n) (lineN x t m n):ℤ)) ↔
      (3:ℤ)∣t ∧ (3:ℤ)∣m+n := by
  constructor
  · intro h
    obtain ⟨hs,hn⟩ := Int.dvd_coe_gcd_iff.mp h
    have e : normA x t n=x*lineS x t m n+t*lineN x t m n := by
      unfold normA lineS lineN
      ring
    apply three_branch co (h.trans (adjugate_dvd_Q ct))
    rw [e]
    exact dvd_add (hs.mul_left _) (hn.mul_left _)
  · intro h
    obtain ⟨hs,hn⟩ := three_lines (x:=x) h.1 h.2
    exact Int.dvd_coe_gcd hs hn

theorem endpoint_coprime {x z t m n : ℤ} (ct : IsCoprime x t) (co : IsCoprime m n)
    (right : z=x+t*n) :
    IsCoprime (Int.gcd (lineS x t m n) (lineN x t m n):ℤ) z := by
  let d : ℤ := Int.gcd (lineS x t m n) (lineN x t m n)
  let f : ℤ := Int.gcd d z
  have fd : f∣d := Int.gcd_dvd_left ..
  have fz : f∣z := Int.gcd_dvd_right ..
  have fQ : f∣Q m n := fd.trans (adjugate_dvd_Q ct)
  have fn : f∣lineN x t m n := fd.trans (Int.gcd_dvd_right ..)
  have el : lineN x t m n=z*n+x*(n-m) := by unfold lineN; linear_combination -n*right
  rw [el] at fn
  have fx : f∣x := by
    apply ((prime_to_steps co).2.2.of_isCoprime_of_dvd_left fQ).dvd_of_dvd_mul_right
    rw [show x*(n-m)=(z*n+x*(n-m))-z*n by ring]
    exact dvd_sub fn (fz.mul_right _)
  have ft : f∣t := by
    apply ((prime_to_steps co).2.1.of_isCoprime_of_dvd_left fQ).dvd_of_dvd_mul_right
    rw [show t*n=z-x by linear_combination -right]
    exact dvd_sub fz fx
  have one : f∣1 := by
    obtain ⟨r,s,e⟩ := ct
    rw [←e]
    exact dvd_add (fx.mul_left _) (ft.mul_left _)
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  apply Nat.dvd_one.mp
  change Int.gcd d z ∣ 1
  exact Int.natCast_dvd_natCast.mp (show (Int.gcd d z:ℤ)∣(1:ℤ) from one)

#print axioms prime_to_steps
#print axioms Q_not_nine
#print axioms primitive_line_content
#print axioms adjugate_dvd_Q
#print axioms exact_polar_content
#print axioms at_three
#print axioms endpoint_coprime

end OMA.SemiMagicCubes.WholeSquarePolarGapGcd
