import WholeSquareCyclicGrowth

/-! Lower bounds and retained factors for a weighted sum ratio of cubed scores. -/
namespace OMA.SemiMagicCubes.WholeSquareScoreSumDenominator

def ratio (a x z : ℚ) : ℚ := x*(a+x)/(z*(a+z))

theorem ratio_scale {h a x z : ℚ} (hn : h≠0) (zp : 0<z) (ap : 0<a) :
    ratio (h*a) (h*x) (h*z)=ratio a x z := by
  have az := (add_pos ap zp).ne'
  unfold ratio
  rw [←mul_add,←mul_add]
  field_simp [hn,zp.ne',az]

theorem ratio_inv (a x z : ℚ) :
    (ratio a x z)⁻¹=ratio a z x := by unfold ratio; rw [inv_div]

private theorem rational_separation {q : ℚ} (hn : q≠1) :
    1≤|q-1| *(q.den:ℚ) := by
  have dp : 0<(q.den:ℚ) := by exact_mod_cast q.den_pos
  have red := (div_eq_iff dp.ne').mp (Rat.num_div_den q)
  have nn : q.num-(q.den:ℤ)≠0 := by
    intro e
    have dns : (q.num:ℚ)=(q.den:ℚ) := by exact_mod_cast sub_eq_zero.mp e
    apply hn
    exact (mul_right_cancel₀ dp.ne') (by simpa using red.symm.trans dns)
  have e : (q-1)*(q.den:ℚ)=(q.num:ℚ)-q.den := by linear_combination -red
  have i : (1:ℤ)≤|q.num-(q.den:ℤ)| := by
    have pp := abs_pos.mpr nn
    omega
  have j : (1:ℚ)≤|(q.num:ℚ)-(q.den:ℚ)| := by exact_mod_cast i
  calc
    _ ≤ |(q.num:ℚ)-(q.den:ℚ)| := j
    _ = |(q-1)*(q.den:ℚ)| := by rw [e]
    _ = _ := by rw [abs_mul,abs_of_pos dp]

private theorem gap_formula {a x z : ℚ} (ap : 0<a) (zp : 0<z) :
    ratio a x z-1=(x-z)*(a+x+z)/(z*(a+z)) := by
  unfold ratio
  field_simp [zp.ne',(add_pos ap zp).ne']
  ring

theorem denominator_comparison {a x z k : ℚ} (ap : 0<a) (xp : 0<x) (zp : 0<z)
    (xz : x≠z) (h : x≤k*z) :
    z≤(k+1)*|x-z| *((ratio a x z).den:ℚ) := by
  have kp : 0<k := pos_of_mul_pos_left (xp.trans_le h) zp.le
  have qn : ratio a x z≠1 := by
    intro e
    have l := gap_formula (x:=x) ap zp
    rw [e,sub_self] at l
    exact (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr xz) (by positivity))
      (by positivity)) l.symm
  have sep := mul_le_mul_of_nonneg_right (rational_separation qn) zp.le
  rw [one_mul] at sep
  have fac : (a+x+z)/(a+z)≤k+1 := by
    apply (div_le_iff₀ (add_pos ap zp)).mpr
    nlinarith only [h,mul_nonneg kp.le ap.le]
  have eq : |ratio a x z-1| *z=|x-z| *((a+x+z)/(a+z)) := by
    rw [gap_formula ap zp,abs_div,abs_mul,abs_of_pos (by positivity : 0<a+x+z),
      abs_of_pos (by positivity : 0<z*(a+z))]
    field_simp [zp.ne',(add_pos ap zp).ne']
  have est := mul_le_mul_of_nonneg_left fac (abs_nonneg (x-z))
  rw [←eq] at est
  have dp : 0<((ratio a x z).den:ℚ) := by exact_mod_cast (ratio a x z).den_pos
  calc
    _ ≤ (|ratio a x z-1| *((ratio a x z).den:ℚ))*z := sep
    _ = (|ratio a x z-1| *z)*((ratio a x z).den:ℚ) := by ring
    _ ≤ (|x-z| *(k+1))*((ratio a x z).den:ℚ) := mul_le_mul_of_nonneg_right est dp.le
    _ = _ := by ring

/-- This holds with either orientation of the pair and any positive pivot. -/
theorem denominator_lower {a x z : ℚ} (ap : 0<a) (xp : 0<x) (zp : 0<z)
    (xz : x≠z) : z≤3*|x-z| *((ratio a x z).den:ℚ) := by
  by_cases h : x≤2*z
  · simpa only [show (2:ℚ)+1=3 by norm_num] using denominator_comparison ap xp zp xz h
  · have h' : z≤|x-z| := by
      have e : 0≤x-z := by linarith only [lt_of_not_ge h,zp]
      rw [abs_of_nonneg e]
      linarith only [lt_of_not_ge h]
    have d : 1≤((ratio a x z).den:ℚ) := by exact_mod_cast (ratio a x z).den_pos
    have m := mul_le_mul_of_nonneg_left d (abs_nonneg (x-z))
    nlinarith only [m,h',zp]

theorem physical_orientation_lower {a x z : ℚ} (ap : 0<a) (xp : 0<x) (xz : x<z) :
    z≤2*(z-x)*((ratio a x z).den:ℚ) := by
  have h := denominator_comparison ap xp (xp.trans xz) xz.ne (k:=1) (by simpa using xz.le)
  simpa only [show (1:ℚ)+1=2 by norm_num,abs_of_neg (sub_neg.mpr xz),neg_sub] using h

theorem reciprocal_denominator {a x z : ℚ} (ap : 0<a) (xp : 0<x) (zp : 0<z) :
    (ratio a z x).den=(ratio a x z).num.natAbs := by
  rw [←ratio_inv,Rat.den_inv_of_ne_zero]
  exact (div_pos (by positivity) (by positivity)).ne'

/-- Reversing the ratio can avoid a large denominator only at the cost
of a small relative numerator score. -/
theorem reciprocal_transfer {a x z : ℚ} (ap : 0<a) (xp : 0<x) (xz : x≤z) :
    (x/z)^2*((ratio a x z).den:ℚ)≤((ratio a z x).den:ℚ) := by
  have zp := xp.trans_le xz
  have qp : 0<ratio a x z := div_pos (by positivity) (by positivity)
  let r := ratio a x z
  have nd : (r.den:ℚ)≠0 := by exact_mod_cast r.den_ne_zero
  have eq : ((ratio a z x).den:ℚ)=r*(r.den:ℚ) := by
    rw [reciprocal_denominator ap xp zp]
    change (r.num.natAbs:ℚ)=r*(r.den:ℚ)
    rw [←Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_pos.mpr qp).le]
    exact (div_eq_iff nd).mp (Rat.num_div_den r)
  rw [eq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change (x/z)^2≤ratio a x z
  have f : ratio a x z-(x/z)^2=a*x*(z-x)/(z^2*(a+z)) := by
    unfold ratio
    field_simp [zp.ne',(add_pos ap zp).ne']
    ring
  apply sub_nonneg.mp
  rw [f]
  positivity

private theorem gcd_expand (x a b : ℕ) :
    Nat.gcd x (a*b) ∣ Nat.gcd x a*Nat.gcd x b :=
  gcd_mul_dvd_mul_gcd x a b

/-- The two cross cancellations and the cancellation between the sums. -/
theorem gcd_cross {U V L M : ℕ} (uv : U.Coprime V)
    (ur : U.Coprime (Nat.gcd L M)) (vr : V.Coprime (Nat.gcd L M)) :
    Nat.gcd (U*L) (V*M)=Nat.gcd U M*Nat.gcd V L*Nat.gcd L M := by
  let P := Nat.gcd U M
  let Q := Nat.gcd V L
  let R := Nat.gcd L M
  have pu : P∣U := Nat.gcd_dvd_left _ _
  have pm : P∣M := Nat.gcd_dvd_right _ _
  have qv : Q∣V := Nat.gcd_dvd_left _ _
  have ql : Q∣L := Nat.gcd_dvd_right _ _
  have rl : R∣L := Nat.gcd_dvd_left _ _
  have rm : R∣M := Nat.gcd_dvd_right _ _
  apply Nat.dvd_antisymm
  · have l : Nat.gcd (U*L) V∣Q := by
      rw [Nat.gcd_comm (U*L) V]
      simpa only [Nat.gcd_comm V U,uv.gcd_eq_one,one_mul] using gcd_expand V U L
    have m : Nat.gcd (U*L) M∣P*R := by
      rw [Nat.gcd_comm (U*L) M]
      simpa only [Nat.gcd_comm M U,Nat.gcd_comm M L] using gcd_expand M U L
    have e := (gcd_expand (U*L) V M).trans (Nat.mul_dvd_mul l m)
    simpa only [P,Q,R,mul_comm,mul_left_comm,mul_assoc] using e
  · apply Nat.dvd_gcd
    · have h := Nat.mul_dvd_mul pu ((vr.of_dvd_left qv).mul_dvd_of_dvd_of_dvd ql rl)
      simpa only [P,Q,R,mul_assoc] using h
    · have h := Nat.mul_dvd_mul qv ((ur.of_dvd_left pu).mul_dvd_of_dvd_of_dvd pm rm)
      simpa only [P,Q,R,mul_comm,mul_left_comm,mul_assoc] using h

def cubeSum (a g u : ℕ) := a^3+g^3*u^3

private theorem sum_gcd_coprime {a g u v : ℕ} (ag : a.Coprime g) (uv : u.Coprime v) :
    (u^3).Coprime (Nat.gcd (cubeSum a g u) (cubeSum a g v)) := by
  let R := Nat.gcd (cubeSum a g u) (cubeSum a g v)
  let D := Nat.gcd (u^3) R
  have du : D∣u^3 := Nat.gcd_dvd_left _ _
  have dr : D∣R := Nat.gcd_dvd_right _ _
  have dl : D∣cubeSum a g u := dr.trans (Nat.gcd_dvd_left _ _)
  have dm : D∣cubeSum a g v := dr.trans (Nat.gcd_dvd_right _ _)
  have da : D∣a^3 :=
    (Nat.dvd_add_iff_left (du.mul_left (g^3))).mpr dl
  have dgm : D∣g^3*v^3 := (Nat.dvd_add_iff_right da).mpr dm
  have vv : D∣v^3 := ((ag.pow 3 3).of_dvd_left da).dvd_of_dvd_mul_left dgm
  exact Nat.eq_one_of_dvd_coprimes (uv.pow 3 3) du vv

theorem raw_gcd {a g u v : ℕ} (ag : a.Coprime g) (uv : u.Coprime v) :
    Nat.gcd (u^3*cubeSum a g u) (v^3*cubeSum a g v)=
      Nat.gcd (u^3) (cubeSum a g v)*Nat.gcd (v^3) (cubeSum a g u)*
        Nat.gcd (cubeSum a g u) (cubeSum a g v) :=
  gcd_cross (uv.pow 3 3) (sum_gcd_coprime ag uv)
    (by simpa only [Nat.gcd_comm] using sum_gcd_coprime ag uv.symm)

theorem common_sum_gcd {a g u v : ℕ} (ag : a.Coprime g) (uv : u≤v) :
    Nat.gcd (cubeSum a g u) (cubeSum a g v)=Nat.gcd (cubeSum a g u) (v^3-u^3) := by
  let L := cubeSum a g u
  let M := cubeSum a g v
  have e : M=L+g^3*(v^3-u^3) := by
    have h := Nat.pow_le_pow_left uv 3
    dsimp [M,L,cubeSum]
    rw [add_assoc,←Nat.mul_add,Nat.add_sub_of_le h]
  have co : L.Coprime (g^3) := by
    dsimp [L,cubeSum]
    exact (Nat.coprime_add_mul_left_left _ _ _).mpr (ag.pow 3 3)
  change Nat.gcd L M=Nat.gcd L (v^3-u^3)
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have f : Nat.gcd L M∣g^3*(v^3-u^3) :=
      (Nat.dvd_add_iff_right (Nat.gcd_dvd_left L M)).mpr (e ▸ Nat.gcd_dvd_right L M)
    exact (co.of_dvd_left (Nat.gcd_dvd_left L M)).dvd_of_dvd_mul_left f
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    rw [e]
    exact dvd_add (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).mul_left _)

private theorem den_nat_div (n d : ℕ) (dp : 0<d) :
    (((n:ℚ)/d).den)=d/Nat.gcd n d := by
  have eq : (n:ℚ)/(d:ℚ)=Rat.divInt (n:ℤ) (d:ℤ) := by
    simp only [Rat.divInt_eq_div,Int.cast_natCast]
  rw [eq,Rat.den_divInt]
  simp [Int.gcd,dp.ne',Nat.gcd_comm]

theorem exact_reduced_denominator {a g u v : ℕ} (ap : 0<a) (gp : 0<g) (vp : 0<v)
    (ag : a.Coprime g) (uv : u.Coprime v) (ord : u≤v) :
    (ratio ((a:ℚ)^3) (((g:ℚ)*u)^3) (((g:ℚ)*v)^3)).den =
      (v^3*cubeSum a g v) /
        (Nat.gcd (u^3) (cubeSum a g v)*Nat.gcd (v^3) (cubeSum a g u)*
          Nat.gcd (cubeSum a g u) (v^3-u^3)) := by
  have aq : (0:ℚ)<a := by exact_mod_cast ap
  have gq : (0:ℚ)<g := by exact_mod_cast gp
  have vq : (0:ℚ)<v := by exact_mod_cast vp
  have pos : 0<v^3*cubeSum a g v := by unfold cubeSum; positivity
  have eq : ratio ((a:ℚ)^3) (((g:ℚ)*u)^3) (((g:ℚ)*v)^3) =
      ((u^3*cubeSum a g u:ℕ):ℚ)/((v^3*cubeSum a g v:ℕ):ℚ) := by
    unfold ratio cubeSum
    push_cast
    field_simp [gq.ne',vq.ne',show (a:ℚ)^3+(g:ℚ)^3*(v:ℚ)^3≠0 by positivity,
      show (a:ℚ)^3+((g:ℚ)*v)^3≠0 by positivity]
  rw [eq,den_nat_div _ _ pos,raw_gcd ag uv,common_sum_gcd ag ord]

/-- In a primitive triple, a factor shared by the pivot and denominator
and coprime to the numerator survives to its full sixth power. -/
theorem shared_sixth {a x z e : ℕ} (zp : 0<z) (ha : e∣a) (hz : e∣z) (cop : e.Coprime x) :
    e^6∣(ratio ((a:ℚ)^3) ((x:ℚ)^3) ((z:ℚ)^3)).den := by
  let N := x^3*(a^3+x^3)
  let D := z^3*(a^3+z^3)
  let G := Nat.gcd N D
  have eq : ratio ((a:ℚ)^3) ((x:ℚ)^3) ((z:ℚ)^3)=(N:ℚ)/(D:ℚ) := by
    unfold ratio N D
    push_cast
    rfl
  have dp : 0<D := by dsimp [D]; positivity
  rw [eq,den_nat_div _ _ dp]
  have ea := pow_dvd_pow_of_dvd ha 3
  have ez := pow_dvd_pow_of_dvd hz 3
  have ed : e^6∣D := by
    rw [show e^6=e^3*e^3 by ring]
    exact Nat.mul_dvd_mul ez (dvd_add ea ez)
  have c1 : e.Coprime (a^3+x^3) :=
    (Nat.coprime_add_iff_right (ha.trans (dvd_pow_self _ (by decide : 3≠0)))).mpr (cop.pow_right 3)
  have cn : e.Coprime N := (cop.pow_right 3).mul_right c1
  have cg : (e^6).Coprime G := (cn.pow_left 6).of_dvd_right (Nat.gcd_dvd_left _ _)
  have h : e^6∣(D/G)*G := (Nat.div_mul_cancel (Nat.gcd_dvd_right N D)).symm ▸ ed
  exact cg.dvd_of_dvd_mul_right h

private theorem cast_factor {h t : ℕ} (d : h∣t) : (t:ℚ)=(h:ℚ)*(t/h:ℕ) := by
  exact_mod_cast (Nat.mul_div_cancel' d).symm

private theorem divides_after_dividing {h c a : ℕ} (hc : h∣c) (ca : c∣a) :
    c/h∣a/h := by
  obtain ⟨k,rfl⟩ := ca
  rw [mul_comm c k,Nat.mul_div_assoc _ hc]
  exact dvd_mul_left _ _

theorem raw_exact_denominator {a x z : ℕ} (ap : 0<a) (xp : 0<x) (xz : x≤z) :
    let c := Nat.gcd x z
    let h := Nat.gcd a c
    let A := a/h
    let g := c/h
    let u := x/c
    let v := z/c
    (ratio ((a:ℚ)^3) ((x:ℚ)^3) ((z:ℚ)^3)).den =
      (v^3*cubeSum A g v) /
        (Nat.gcd (u^3) (cubeSum A g v)*Nat.gcd (v^3) (cubeSum A g u)*
          Nat.gcd (cubeSum A g u) (v^3-u^3)) := by
  let c := Nat.gcd x z
  let h := Nat.gcd a c
  let A := a/h
  let g := c/h
  let u := x/c
  let v := z/c
  have cp : 0<c := Nat.gcd_pos_of_pos_left _ xp
  have hp : 0<h := Nat.gcd_pos_of_pos_left _ ap
  have hc : h∣c := Nat.gcd_dvd_right _ _
  have ha : h∣a := Nat.gcd_dvd_left _ _
  have cx : c∣x := Nat.gcd_dvd_left _ _
  have cz : c∣z := Nat.gcd_dvd_right _ _
  have Ap : 0<A := Nat.div_pos (Nat.le_of_dvd ap ha) hp
  have gp : 0<g := Nat.div_pos (Nat.le_of_dvd cp hc) hp
  have vp : 0<v := Nat.div_pos (Nat.le_of_dvd (xp.trans_le xz) cz) cp
  have ag : A.Coprime g := Nat.coprime_div_gcd_div_gcd hp
  have uv : u.Coprime v := Nat.coprime_div_gcd_div_gcd cp
  have ord : u≤v := Nat.div_le_div_right xz
  have af : (a:ℚ)=(h:ℚ)*(A:ℚ) := cast_factor ha
  have xf : (x:ℚ)=(h:ℚ)*((g:ℚ)*(u:ℚ)) := by
    calc
      _=(c:ℚ)*(u:ℚ) := cast_factor cx
      _=_ := by rw [cast_factor hc,mul_assoc]
  have zf : (z:ℚ)=(h:ℚ)*((g:ℚ)*(v:ℚ)) := by
    calc
      _=(c:ℚ)*(v:ℚ) := cast_factor cz
      _=_ := by rw [cast_factor hc,mul_assoc]
  have nz : ((h:ℚ)^3)≠0 := pow_ne_zero 3 (by exact_mod_cast hp.ne')
  have zp : 0<((g:ℚ)*v)^3 := by positivity
  have aq : (0:ℚ)<(A:ℚ)^3 := by positivity
  change (ratio ((a:ℚ)^3) ((x:ℚ)^3) ((z:ℚ)^3)).den=_
  rw [af,xf,zf,mul_pow (h:ℚ) (A:ℚ),mul_pow (h:ℚ) ((g:ℚ)*u),
    mul_pow (h:ℚ) ((g:ℚ)*v),ratio_scale nz zp aq]
  exact exact_reduced_denominator Ap gp vp ag uv ord

theorem raw_shared_sixth {a x z : ℕ} (ap : 0<a) (_xp : 0<x) (zp : 0<z) :
    let c := Nat.gcd a z
    let h := Nat.gcd c x
    (c/h)^6∣(ratio ((a:ℚ)^3) ((x:ℚ)^3) ((z:ℚ)^3)).den := by
  dsimp only
  let c := Nat.gcd a z
  let h := Nat.gcd c x
  have cp : 0<c := Nat.gcd_pos_of_pos_left _ ap
  have hp : 0<h := Nat.gcd_pos_of_pos_left _ cp
  have hc : h∣c := Nat.gcd_dvd_left _ _
  have hx : h∣x := Nat.gcd_dvd_right _ _
  have ha := hc.trans (Nat.gcd_dvd_left a z)
  have hz := hc.trans (Nat.gcd_dvd_right a z)
  have za : 0<z/h := Nat.div_pos (Nat.le_of_dvd zp hz) hp
  have gp : 0<a/h := Nat.div_pos (Nat.le_of_dvd ap ha) hp
  have co : (c/h).Coprime (x/h) := Nat.coprime_div_gcd_div_gcd hp
  have k := shared_sixth za (divides_after_dividing hc (Nat.gcd_dvd_left a z))
    (divides_after_dividing hc (Nat.gcd_dvd_right a z)) co
  have af := cast_factor ha
  have xf := cast_factor hx
  have zf := cast_factor hz
  have hr : 0<(h:ℚ) := by exact_mod_cast hp
  have gz : 0<((z/h:ℕ):ℚ)^3 := pow_pos (by exact_mod_cast za) 3
  have ga : 0<((a/h:ℕ):ℚ)^3 := pow_pos (by exact_mod_cast gp) 3
  change (c/h)^6∣(ratio ((a:ℚ)^3) ((x:ℚ)^3) ((z:ℚ)^3)).den
  conv_rhs => rw [af,xf,zf]
  rw [mul_pow,mul_pow,mul_pow,ratio_scale (pow_ne_zero 3 hr.ne') gz ga]
  exact k

open ResearchClaims WholeSquarePrimitiveFiniteness
open WholeSquareCyclicGrowth (a x z)

theorem grid_lower {g : Grid ℤ} (hg : g∈candidates) :
    (z g:ℚ)^3≤2*((z g:ℚ)^3-(x g:ℚ)^3)*
      ((ratio ((a g:ℚ)^3) ((x g:ℚ)^3) ((z g:ℚ)^3)).den:ℚ) := by
  obtain ⟨ap,ax,_,xb,_,_,_,bz,_⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  have aq : (0:ℚ)<a g := by exact_mod_cast ap
  have xq : (0:ℚ)<x g := by exact_mod_cast ap.trans ax
  have ord : (x g:ℚ)^3<(z g:ℚ)^3 :=
    (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (by exact_mod_cast xb.trans bz)
  exact physical_orientation_lower (pow_pos aq 3) (pow_pos xq 3) ord

#print axioms ratio_scale
#print axioms ratio_inv
#print axioms denominator_comparison
#print axioms denominator_lower
#print axioms physical_orientation_lower
#print axioms reciprocal_denominator
#print axioms reciprocal_transfer
#print axioms gcd_cross
#print axioms raw_gcd
#print axioms common_sum_gcd
#print axioms exact_reduced_denominator
#print axioms shared_sixth
#print axioms raw_exact_denominator
#print axioms raw_shared_sixth
#print axioms grid_lower
end OMA.SemiMagicCubes.WholeSquareScoreSumDenominator
