import RowDifferenceLabelHeightBound
import RowDifferenceLabelHeightNorm

/-! Quadratic height in the fourth pencil. Its rational base point on the fixed
cubic lies on the line a+b+c=0. -/

namespace OMA.SemiMagicCubes.RowLabelDenominators.Row.Differences

theorem fourth_base_point (H K L : ℚ) :
    let a := H+K
    let b := K-2*H
    let c := H-2*K
    (K-H)*a^3-K*b^3+H*c^3=0 ∧ L*(a+b+c)+3*H*(c-a)=3*K*(b-a) := by
  dsimp; constructor <;> ring

/-- The fourth reduced label is a root of a quadratic whose coefficients depend
only on the coprime slope and the fixed gaps. -/
theorem sum_quadratic {r : Row} (s : r.Differences) :
    let T := 2*(s.E:ℚ)*(s.q+s.v:ℚ)-3*(r.K*(s.q:ℚ)^2-r.H*(s.v:ℚ)^2)
    (s.norm:ℚ)*(r.label 3)^2-3*T*r.label 3+9*(s.E:ℚ)^2=0 := by
  let S : ℚ := 3*(r.a:ℚ)+(s.q+s.v:ℚ)*s.h
  let T : ℚ := 2*(s.E:ℚ)*(s.q+s.v:ℚ)-3*(r.K*(s.q:ℚ)^2-r.H*(s.v:ℚ)^2)
  have e : (s.E:ℚ)+r.H*(s.v:ℚ)=r.K*(s.q:ℚ) := by exact_mod_cast s.E_eq
  have b : (r.b:ℚ)=r.a+(s.q:ℚ)*s.h := by exact_mod_cast s.b_eq
  have c : (r.c:ℚ)=r.a+(s.v:ℚ)*s.h := by exact_mod_cast s.c_eq_a
  have sl : r.label 3*S=3*s.E*(s.h:ℚ) := by
    have l := r.label_line 3
    change r.label 3*(r.a+r.b+(r.c:ℚ))+3*r.H*((r.c:ℚ)-r.a)=3*r.K*((r.b:ℚ)-r.a) at l
    rw [b,c] at l
    dsimp [S]
    linear_combination l-3*(s.h:ℚ)*e
  have eq : (s.E:ℚ)*((r.a+(s.v:ℚ)*s.h)^2+(r.a+(s.v:ℚ)*s.h)*r.a+r.a^2)=
      r.K*(s.q:ℚ)*s.t*s.h*(r.a+(r.a+(s.q:ℚ)*s.h)+(r.a+(s.v:ℚ)*s.h)) := by
    exact_mod_cast s.residual (Nat.mul_one r.a) (Nat.mul_one s.h)
  have q : (s.E:ℚ)*S^2-T*S*s.h+s.E*(s.norm:ℚ)*(s.h:ℚ)^2=0 := by
    dsimp [S,T,norm,v] at e eq ⊢
    push_cast at e eq ⊢
    linear_combination 3*eq-3*((s.q:ℚ)+s.t)*(3*(r.a:ℚ)+(2*(s.q:ℚ)+s.t)*s.h)*(s.h:ℚ)*e
  have sp : 0 < S := by dsimp [S]; have := r.ha; positivity
  change (s.norm:ℚ)*(r.label 3)^2-3*T*r.label 3+9*(s.E:ℚ)^2=0
  apply mul_right_cancel₀ (pow_ne_zero 2 sp.ne')
  calc
    _ = (s.norm:ℚ)*(r.label 3*S)^2-3*T*(r.label 3*S)*S+9*(s.E:ℚ)^2*S^2 := by ring
    _ = _ := by rw [sl]; linear_combination 9*(s.E:ℚ)*q

private theorem tangent_congruence {F : Type*} [CommRing F] {a x z H K n d : F}
    (sum : 3*a+x+z=0) (lin : 3*H*z=3*K*x)
    (quad : n*(3*a^2+3*a*x+x^2)+3*H*d*z*x=3*H*d*z^2) :
    9*(n*(H^2+K*(K-H))-9*H*K*(K-H)*d)*x^2=0 := by
  have nf : n*(x^2-x*z+z^2)=9*H*d*z*(z-x) := by
    linear_combination 3*quad-n*(3*a+2*x-z)*sum
  calc
    _ = n*(9*H^2*x^2-3*H*x*(3*K*x)+(3*K*x)^2)-
        9*H*d*(3*K*x)*(3*K*x-3*H*x) := by ring
    _ = 0 := by rw [←lin]; linear_combination 9*H^2*nf

/-- Cancel the common factor of the sum and the difference along the pencil. -/
private theorem common_dvd {a b x z H K n d l : ℕ} (b_eq : b=a+x)
    (sum : d*l=3*a+x+z) (lin : n*l+3*H*z=3*K*x) :
    l.gcd x ∣ 9*H*(a.gcd b) := by
  let g := l.gcd x
  have gl : g∣l := Nat.gcd_dvd_left ..
  have gx : g∣x := Nat.gcd_dvd_right ..
  have gz : g∣3*H*z := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right gl n)).mpr
    (lin ▸ dvd_mul_of_dvd_right gx (3*K))
  have gd : g∣3*H*(d*l) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right gl d) _
  rw [sum,show 3*H*(3*a+x+z)=9*H*a+(3*H*x+3*H*z) by ring] at gd
  have ga := (Nat.dvd_add_iff_left (dvd_add (dvd_mul_of_dvd_right gx (3*H)) gz)).mpr gd
  have gb : g∣9*H*b := by rw [b_eq,Nat.mul_add]; exact dvd_add ga (dvd_mul_of_dvd_right gx _)
  simpa only [Nat.gcd_mul_left] using Nat.dvd_gcd ga gb

private theorem mod_dvd {a x z H K n d l : ℕ} (hk : H ≤ K)
    (sum : d*l=3*a+x+z) (lin : n*l+3*H*z=3*K*x)
    (quad : n*(3*a^2+3*a*x+x^2)+3*H*d*z*x=3*H*d*z^2) :
    let T : ℤ := 9*((n:ℤ)*(H^2+K*(K-H:ℕ))-9*H*K*(K-H:ℕ)*d)
    l∣T.natAbs*(l.gcd x)^2 := by
  let T : ℤ := 9*((n:ℤ)*(H^2+K*(K-H:ℕ))-9*H*K*(K-H:ℕ)*d)
  have f := congrArg (fun u : ℕ => (u:ZMod l)) sum
  have g := congrArg (fun u : ℕ => (u:ZMod l)) lin
  have e := congrArg (fun u : ℕ => (u:ZMod l)) quad
  push_cast at f g e
  simp only [ZMod.natCast_self,mul_zero,zero_add] at f g
  have z0 := tangent_congruence f.symm g e
  have zz : ((T*(x:ℤ)^2:ℤ):ZMod l)=0 := by
    dsimp [T]; push_cast [Nat.cast_sub hk]; exact z0
  have di := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zz
  have dn : l∣T.natAbs*(x*x) := by
    simpa [pow_two,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr di
  have dg := Nat.dvd_mul_gcd_iff_dvd_mul.mpr dn
  have gg := Nat.gcd_mul_right_dvd_mul_gcd l x x
  change l∣T.natAbs*(l.gcd x)^2
  rw [pow_two]
  exact dg.trans (Nat.mul_dvd_mul_left T.natAbs gg)

/-- The fourth line also has an effective quadratic bound in its reduced
denominator. The exceptional tangent label has denominator dividing R. -/
theorem sum_label_height (r : Row) :
    let R := r.H^2+r.K*(r.K-r.H)
    let G := 9*r.H*r.K*(r.K-r.H)
    let M := (9*r.H^2)^2*(9*(6*r.K*R+G))+2187*r.K^4*R
    r.w < M*(r.rootDen 3)^6 := by
  let s := r.differences
  let x := s.q*s.h
  let t := s.t*s.h
  let z := s.v*s.h
  let S := r.a+r.b+r.c
  let n := (r.label 3).num.natAbs
  let d := (r.label 3).den
  let R := r.H^2+r.K*(r.K-r.H)
  let G := 9*r.H*r.K*(r.K-r.H)
  let M := (9*r.H^2)^2*(9*(6*r.K*R+G))+2187*r.K^4*R
  change r.w < M*(r.rootDen 3)^6
  have b : r.b=r.a+x := s.b_eq
  have c : r.c=r.a+z := s.c_eq_a
  have c' : r.c=r.b+t := s.c_eq
  have v : z=x+t := by dsimp [z,x,t,v]; ring
  have xp : 0 < x := Nat.mul_pos s.qp s.hp
  have sp : 0 < S := by dsimp [S]; have := r.ha; omega
  have dp : 0 < d := (r.label 3).den_pos
  have rp : 0 < R := by dsimp [R]; have := r.gaps.1; positivity
  have cop : d.Coprime n := (r.label 3).reduced.symm
  have nr : (n:ℚ)=r.label 3*d := by
    have j := Int.natAbs_of_nonneg (Rat.num_pos.mpr (r.label_pos 3)).le
    exact (Int.cast_natCast _).symm.trans ((congrArg (fun u : ℤ => (u:ℚ)) j).trans (r.label 3).mul_den_eq_num.symm)
  have nb : n ≤ 6*r.K*d := by
    exact_mod_cast nr.le.trans (mul_le_mul_of_nonneg_right (r.label_le 3) (by positivity))
  have zz : (z:ℚ)=r.c-(r.a:ℚ) := by
    rw [←Nat.cast_sub (r.ab.trans r.bc).le]; exact_mod_cast (show z=r.c-r.a by omega)
  have xx : (x:ℚ)=r.b-(r.a:ℚ) := by
    rw [←Nat.cast_sub r.ab.le]; exact_mod_cast (show x=r.b-r.a by omega)
  have lineN : n*S+d*(3*r.H*z)=d*(3*r.K*x) := by
    have law := r.label_line 3
    change r.label 3*(r.a+r.b+(r.c:ℚ))+3*r.H*((r.c:ℚ)-r.a)=3*r.K*((r.b:ℚ)-r.a) at law
    have eq : (n:ℚ)*(S:ℚ)+(d:ℚ)*(3*r.H*(z:ℚ))=d*(3*r.K*(x:ℚ)) := by
      rw [nr,xx,zz]; dsimp [S]; push_cast
      linear_combination (d:ℚ)*law
    exact_mod_cast eq
  have ds : d∣S := cop.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left (dvd_mul_right ..)).mpr
    (lineN ▸ dvd_mul_right ..))
  obtain ⟨l,sl⟩ := ds
  have sum : d*l=3*r.a+x+z := by rw [←sl]; dsimp [S]; rw [b,c]; ring
  have lin : n*l+3*r.H*z=3*r.K*x := by
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [sl] at lineN
    linear_combination lineN
  have other : r.other 3=x*t*z := by
    change (r.b-r.a)*(r.c-r.b)*(r.c-r.a)=_
    have ab : r.b-r.a=x := by omega
    have bc : r.c-r.b=t := by omega
    have ac : r.c-r.a=z := by omega
    rw [ab,bc,ac]
  have nw : n*r.w^3=3*d*x*t*z := by
    have eq : (n:ℚ)*(r.w:ℚ)^3=3*d*(x:ℚ)*t*z := by
      rw [nr,r.label_eq,other]; push_cast
      field_simp [show (r.w:ℚ)≠0 by exact_mod_cast r.hw.ne']
    exact_mod_cast eq
  have qx : (3*r.a^2+3*r.a*x+x^2)*x=r.H*r.w^3 := by
    have e := r.hb
    rw [b] at e
    linear_combination e
  have quad : n*(3*r.a^2+3*r.a*x+x^2)+3*r.H*d*z*x=3*r.H*d*z^2 := by
    apply Nat.eq_of_mul_eq_mul_right xp
    rw [v] at nw ⊢
    linear_combination n*qx+r.H*nw
  have div := mod_dvd r.gaps.2.le sum lin quad
  have gabpos := Nat.gcd_pos_of_pos_left r.b r.ha
  have ga := r.projection_compare.2
  have gab := Nat.le_of_dvd r.gaps.1 ((dvd_pow_self _ (by decide : 3≠0)).trans ga)
  have gcd_bound : l.gcd x ≤ 9*r.H^2 := by
    have pos := mul_pos (mul_pos (by decide : 0<9) r.gaps.1) gabpos
    have gl := Nat.le_of_dvd pos (common_dvd b sum lin)
    exact gl.trans ((Nat.mul_le_mul_left _ gab).trans_eq (by ring))
  have fixed : d=(r.rootDen 3)^3 := r.label_den 3
  suffices hh : r.w < M*d^2 by simpa [fixed,←pow_mul] using hh
  by_cases tangent : n*R=G*d
  · have rd : d∣R := cop.dvd_of_dvd_mul_left (tangent ▸ dvd_mul_left ..)
    have rb := Nat.le_of_dvd rp rd
    have old := r.relative_height 3
    have old' : r.w < 2187*r.K^4*d^3 := by simpa [fixed,←pow_mul] using old
    apply old'.trans_le
    calc
      _ = (2187*r.K^4*d)*d^2 := by ring
      _ ≤ (2187*r.K^4*R)*d^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rb)
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  · let T : ℤ := 9*((n*R:ℕ)-(G*d:ℕ):ℤ)
    change l∣T.natAbs*(l.gcd x)^2 at div
    have tp : 0<T.natAbs := by
      apply Int.natAbs_pos.mpr
      dsimp [T]
      apply mul_ne_zero (by decide)
      exact sub_ne_zero.mpr (by exact_mod_cast tangent)
    have gb := Nat.gcd_pos_of_pos_right l xp
    have lb := Nat.le_of_dvd (mul_pos tp (pow_pos gb 2)) div
    have coeff : T.natAbs ≤ 9*(6*r.K*R+G)*d := by
      dsimp [T]
      rw [Int.natAbs_mul]
      change 9*_ ≤ _
      have tri := Int.natAbs_sub_le (n*R:ℕ) (G*d:ℕ)
      simp only [Int.natAbs_natCast] at tri
      calc
        _ ≤ 9*(n*R+G*d) := Nat.mul_le_mul_left _ tri
        _ ≤ 9*((6*r.K*d)*R+G*d) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ nb) _)
        _ = _ := by ring
    have ws : r.w < S := by
      apply r.projection_compare.1.trans_le
      rw [show (r.a:ℚ)/r.b=mkRat (r.a:ℤ) r.b by simp [Rat.mkRat_eq_div],Rat.den_mkRat,
        if_neg (r.ha.trans r.ab).ne',Int.natAbs_natCast]
      exact (Nat.div_le_self ..).trans (by dsimp [S]; omega)
    rw [sl] at ws
    apply ws.trans_le
    calc
      d*l ≤ d*((9*(6*r.K*R+G)*d)*(9*r.H^2)^2) :=
        Nat.mul_le_mul_left _ (lb.trans (Nat.mul_le_mul coeff (Nat.pow_le_pow_left gcd_bound _)))
      _ = ((9*r.H^2)^2*(9*(6*r.K*R+G)))*d^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right ..)

/-- The uniform exponent is six for every exclusive prime-power part. -/
theorem all_label_height (r : Row) (i : Fin 4) :
    r.w < 19683*r.K^7*(r.rootDen i)^6 := by
  let R := r.H^2+r.K*(r.K-r.H)
  let G := 9*r.H*r.K*(r.K-r.H)
  have hk := r.gaps.2.le
  have dk := Nat.sub_le r.K r.H
  have kp := r.gaps.1.trans r.gaps.2
  have kr : R ≤ 2*r.K^2 := by
    calc
      _ ≤ r.K^2+r.K*r.K := Nat.add_le_add (Nat.pow_le_pow_left hk _) (Nat.mul_le_mul_left _ dk)
      _ = _ := by ring
  have kg : G ≤ 9*r.K^3 := by
    calc
      _ ≤ 9*r.K*r.K*r.K := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)) dk
      _ = _ := by ring
  have k67 : r.K^6 ≤ r.K^7 := Nat.pow_le_pow_right kp (by decide)
  have bm : (9*r.H^2)^2*(9*(6*r.K*R+G))+2187*r.K^4*R ≤ 19683*r.K^7 := by
    calc
      _ ≤ (9*r.K^2)^2*(9*(6*r.K*(2*r.K^2)+9*r.K^3))+2187*r.K^4*(2*r.K^2) := by gcongr
      _ ≤ _ := by nlinarith only [k67]
  have small : 486*r.K^3 ≤ 19683*r.K^7 := by
    have le : r.K^3 ≤ r.K^7 := Nat.pow_le_pow_right kp (by decide)
    omega
  by_cases e : i.val < 3
  · let j : Fin 3 := ⟨i.val,e⟩
    have j' : j.castSucc=i := Fin.ext rfl
    exact (j' ▸ difference_height r j).trans_le (Nat.mul_le_mul_right _ small)
  · have j : i=3 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact (sum_label_height r).trans_le (Nat.mul_le_mul_right _ bm)

#print axioms fourth_base_point
#print axioms sum_quadratic
#print axioms sum_label_height
#print axioms all_label_height

end OMA.SemiMagicCubes.RowLabelDenominators.Row.Differences
