import WholeSquareSpectralOneDirection
import ExclusiveDiagonalHeightArith

/-! Height of the ordered six-point configuration and its balanced profile. -/
namespace OMA.SemiMagicCubes.WholeSquareScoreFrameHeight

open ResearchClaims WholeSquarePrimitiveFiniteness WholeSquareSpectralOneDirection
open ExclusiveDiagonalHeight (H H_frac)
open Polynomial

def cross (a x z u : ℚ) := (u-a)*(z-x)/((z-u)*(x-a))
def spanRatio (a x z : ℚ) := (z-x)/(x-a)

theorem span_coordinate {a x z u : ℚ} (ax : a<x) (xz : x<z)
    (au : a<u) (uz : u<z) :
    (u-a)/(z-a)=cross a x z u/(spanRatio a x z+cross a x z u) := by
  have d₁ := sub_pos.mpr ax
  have d₂ := sub_pos.mpr xz
  have d₃ := sub_pos.mpr (ax.trans xz)
  have d₄ := sub_pos.mpr uz
  have dn : spanRatio a x z+cross a x z u≠0 := by
    unfold spanRatio cross
    positivity
  apply (eq_div_iff dn).mpr
  unfold spanRatio cross
  field_simp [d₁.ne',d₃.ne',d₄.ne']
  ring

theorem span_anchor {a x z : ℚ} (ax : a<x) (xz : x<z) :
    (x-a)/(z-a)=1/(spanRatio a x z+1) := by
  have eq := span_coordinate ax xz ax xz
  have one : cross a x z x=1 := by
    unfold cross
    rw [mul_comm (x-a),div_self (mul_ne_zero (sub_ne_zero.mpr xz.ne') (sub_ne_zero.mpr ax.ne'))]
  rwa [one] at eq

private theorem trace_polynomial {k b c y : ℚ} (kp : 0<k) (bp : 0<b) (cp : 0<c)
    (yp : 0<y) (eq : b/(k+b)+c/(k+c)=1+1/(k+1)+y/(k+y)) :
    k^4+2*(1+y)*k^3+(3*y+(b+c)*(1+y)-b*c)*k^2+2*y*(b+c)*k+b*c*y=0 := by
  field_simp [(add_pos kp bp).ne',(add_pos kp cp).ne',(add_pos kp yp).ne',
    (add_pos kp zero_lt_one).ne'] at eq
  linear_combination -eq

/-- The two extreme coefficients of the trace quartic, after clearing
the three cross-ratio denominators, give the sharp individual products. -/
theorem span_height {k b c y : ℚ} (kp : 0<k) (bp : 0<b) (cp : 0<c) (yp : 0<y)
    (eq : b/(k+b)+c/(k+c)=1+1/(k+1)+y/(k+y)) :
    H k≤H b*H c*H y := by
  let l : ℤ := b.den*c.den*y.den
  let u : ℤ := b.num*c.num*y.num
  let v : ℤ := b.num*c.den+c.num*b.den
  let P : ℤ[X] :=
    C u+C (2*y.num*v)*X+C (3*b.den*c.den*y.num+v*(y.den+y.num)-b.num*c.num*y.den)*X^2+
      C (2*b.den*c.den*(y.den+y.num))*X^3+C l*X^4
  have lp : 0<l := by dsimp [l]; positivity
  have up : 0<u := mul_pos (mul_pos (Rat.num_pos.mpr bp) (Rat.num_pos.mpr cp)) (Rat.num_pos.mpr yp)
  have lead : P.coeff 4=l := by
    dsimp [P]
    simp only [coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_C_mul_X]
    norm_num
  have degree : P.natDegree=4 := by
    apply le_antisymm
    · dsimp [P]; compute_degree
    · exact le_natDegree_of_ne_zero (by rw [lead]; exact lp.ne')
  have leading : P.leadingCoeff=l := by rw [←coeff_natDegree,degree,lead]
  have constant : P.coeff 0=u := by
    dsimp [P]
    simp only [coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_C_mul_X]
    norm_num
  have root : aeval k P=0 := by
    have poly := trace_polynomial kp bp cp yp eq
    have hb : (b.num:ℚ)=b*b.den := (div_eq_iff (by positivity : (b.den:ℚ)≠0)).mp
      (Rat.num_div_den b)
    have hc : (c.num:ℚ)=c*c.den := (div_eq_iff (by positivity : (c.den:ℚ)≠0)).mp
      (Rat.num_div_den c)
    have hy : (y.num:ℚ)=y*y.den := (div_eq_iff (by positivity : (y.den:ℚ)≠0)).mp
      (Rat.num_div_den y)
    simp only [P,l,u,v,map_add,map_mul,map_pow,aeval_C,aeval_X,algebraMap_int_eq,Int.coe_castRingHom]
    push_cast
    rw [hb,hc,hy]
    linear_combination (b.den:ℚ)*(c.den:ℚ)*(y.den:ℚ)*poly
  have nd := Int.natAbs_le_of_dvd_ne_zero (num_dvd_of_is_root root) (by rw [constant]; exact up.ne')
  have dd := Int.natAbs_le_of_dvd_ne_zero (den_dvd_of_is_root root) (by rw [leading]; exact lp.ne')
  rw [Int.associated_iff_natAbs.mp (Rat.isFractionRingNum k),constant] at nd
  rw [Rat.isFractionRingDen,leading] at dd
  apply max_le
  · apply nd.trans
    simpa [H,u,Int.natAbs_mul] using Nat.mul_le_mul (Nat.mul_le_mul
      (le_max_left b.num.natAbs b.den) (le_max_left c.num.natAbs c.den))
      (le_max_left y.num.natAbs y.den)
  · apply dd.trans
    simpa [H,l,Int.natAbs_mul] using Nat.mul_le_mul (Nat.mul_le_mul
      (le_max_right b.num.natAbs b.den) (le_max_right c.num.natAbs c.den))
      (le_max_right y.num.natAbs y.den)

def configurationHeight (P : Fin 6 → ℚ) : ℕ :=
  max (H (cross (P 0) (P 3) (P 5) (P 1)))
    (max (H (cross (P 0) (P 3) (P 5) (P 2))) (H (cross (P 0) (P 3) (P 5) (P 4))))

/-- A positive scaling of a bounded integral representative. -/
def ProfileBound (P : Fin 6 → ℚ) (B : ℕ) : Prop :=
  ∃ h : ℚ, 0<h ∧ ∃ v : Fin 6 → ℤ, (∀ i, P i=h*v i) ∧ ∀ i, (v i).natAbs≤B

noncomputable def profileHeight (P : Fin 6 → ℚ) : ℕ := sInf {B | ProfileBound P B}

def Physical (P : Fin 6 → ℚ) : Prop :=
  0<P 0 ∧ (∀ i : Fin 6, i≠0 → P 0<P i) ∧ (∀ i : Fin 6, i≠5 → P i<P 5) ∧
  P 0+P 1+P 2=P 3+P 4+P 5 ∧ P 0*P 1*P 2=P 3*P 4*P 5 ∧
  0<P 0*P 1+P 0*P 2+P 1*P 2-(P 3*P 4+P 3*P 5+P 4*P 5)

theorem configuration_le {P : Fin 6 → ℚ} {B : ℕ} (p : Physical P)
    (bd : ProfileBound P B) : configurationHeight P≤B^2 := by
  obtain ⟨h,hp,v,eq,vb⟩ := bd
  have v0 : 0<v 0 := by
    have hh := p.1
    rw [eq 0] at hh
    exact_mod_cast pos_of_mul_pos_right hh hp.le
  have low (i : Fin 6) (ni : i≠0) : v 0<v i := by
    have hh := p.2.1 i ni
    rw [eq 0,eq i] at hh
    exact_mod_cast lt_of_mul_lt_mul_left hh hp.le
  have high (i : Fin 6) (ni : i≠5) : v i<v 5 := by
    have hh := p.2.2.1 i ni
    rw [eq 5,eq i] at hh
    exact_mod_cast lt_of_mul_lt_mul_left hh hp.le
  have vbp : v 5≤B := by
    have hh := v0.trans (low 5 (by decide))
    have e : ((v 5).natAbs:ℤ)≤B := by exact_mod_cast vb 5
    rwa [Int.natAbs_of_nonneg hh.le] at e
  have absGap {i j : Fin 6} (lo : 0≤v i) (hi : v j≤B) (ord : v i<v j) :
      (v j-v i).natAbs≤B := by
    have gg := sub_pos.mpr ord
    exact_mod_cast (show ((v j-v i).natAbs:ℤ)≤B by rw [Int.natAbs_of_nonneg gg.le]; omega)
  have bound (i : Fin 6) (ni : i≠0) (mi : i≠5) :
      H (cross (P 0) (P 3) (P 5) (P i))≤B^2 := by
    have n₁ := (sub_ne_zero.mpr (high i mi).ne' : v 5-v i≠0)
    have n₂ := (sub_ne_zero.mpr (low 3 (by decide)).ne' : v 3-v 0≠0)
    have crossInt : cross (P 0) (P 3) (P 5) (P i)=
        (((v i-v 0)*(v 5-v 3):ℤ):ℚ)/(((v 5-v i)*(v 3-v 0):ℤ):ℚ) := by
      unfold cross
      rw [eq 0,eq 3,eq 5,eq i]
      push_cast
      have h₁ : (v 5:ℚ)-(v i:ℚ)≠0 := by exact_mod_cast n₁
      have h₂ : (v 3:ℚ)-(v 0:ℚ)≠0 := by exact_mod_cast n₂
      field_simp [hp.ne',h₁,h₂]
    rw [crossInt]
    apply (H_frac _ _ (mul_ne_zero n₁ n₂)).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,pow_two]
    exact max_le
      (Nat.mul_le_mul (absGap v0.le ((high i mi).le.trans vbp) (low i ni))
        (absGap (v0.trans (low 3 (by decide))).le vbp (high 3 (by decide))))
      (Nat.mul_le_mul (absGap (v0.trans (low i ni)).le vbp (high i mi))
        (absGap v0.le ((high 3 (by decide)).le.trans vbp) (low 3 (by decide))))
  exact max_le (bound 1 (by decide) (by decide))
    (max_le (bound 2 (by decide) (by decide)) (bound 4 (by decide) (by decide)))

private def frameNum (k r : ℚ) : ℤ := r.num*k.den
private def frameDen (k r : ℚ) : ℤ := k.num*r.den+r.num*k.den

private theorem frame_fraction {k r : ℚ} (kp : 0<k) (rp : 0<r) :
    0<frameDen k r ∧ frameDen k r≤2*(H k:ℤ)*H r ∧
      r/(k+r)=(frameNum k r:ℚ)/frameDen k r := by
  have kd : 0<(k.den:ℤ) := by exact_mod_cast k.den_pos
  have rd : 0<(r.den:ℤ) := by exact_mod_cast r.den_pos
  have kn := Rat.num_pos.mpr kp
  have rn := Rat.num_pos.mpr rp
  have pos : 0<frameDen k r := add_pos (mul_pos kn rd) (mul_pos rn kd)
  have kN : k.num≤(H k:ℤ) := by
    rw [←Int.natAbs_of_nonneg kn.le]
    exact_mod_cast (le_max_left k.num.natAbs k.den)
  have rN : r.num≤(H r:ℤ) := by
    rw [←Int.natAbs_of_nonneg rn.le]
    exact_mod_cast (le_max_left r.num.natAbs r.den)
  have kD : (k.den:ℤ)≤H k := by exact_mod_cast (le_max_right k.num.natAbs k.den)
  have rD : (r.den:ℤ)≤H r := by exact_mod_cast (le_max_right r.num.natAbs r.den)
  refine ⟨pos,?_,?_⟩
  · have l := mul_le_mul kN rD rd.le (kN.trans' kn.le)
    have u := mul_le_mul kD rN rn.le (kD.trans' kd.le)
    unfold frameDen
    nlinarith only [l,u]
  · have nz : (frameDen k r:ℚ)≠0 := by exact_mod_cast pos.ne'
    have dk : (k.den:ℚ)≠0 := by positivity
    have dr : (r.den:ℚ)≠0 := by positivity
    apply (eq_div_iff nz).mpr
    have eq : r*(frameDen k r:ℚ)=((frameNum k r:ℤ):ℚ)*(k+r) := by
      unfold frameNum frameDen
      push_cast
      have h₁ := (div_eq_iff dk).mp (Rat.num_div_den k)
      have h₂ := (div_eq_iff dr).mp (Rat.num_div_den r)
      linear_combination r*(r.den:ℚ)*h₁-k*(k.den:ℚ)*h₂
    rw [div_mul_eq_mul_div,div_eq_iff (add_pos kp rp).ne']
    exact eq

private theorem recover_integral {P : Fin 6 → ℚ} (p : Physical P)
    {nB nC nX nY dB dC dX dY : ℤ} {M : ℕ}
    (pdB : 0<dB) (pdC : 0<dC) (pdX : 0<dX) (pdY : 0<dY)
    (cap : dB*dC*dX*dY≤M)
    (b : (P 1-P 0)/(P 5-P 0)=(nB:ℚ)/dB)
    (c : (P 2-P 0)/(P 5-P 0)=(nC:ℚ)/dC)
    (x : (P 3-P 0)/(P 5-P 0)=(nX:ℚ)/dX)
    (y : (P 4-P 0)/(P 5-P 0)=(nY:ℚ)/dY) :
    ProfileBound P (2*M^2) := by
  obtain ⟨p0,lower,upper,trace,product,discr⟩ := p
  let s := P 5-P 0
  let f (i : Fin 6) := (P i-P 0)/s
  let T := dB*dC*dX*dY
  let V : Fin 6 → ℤ :=
    ![0,nB*dC*dX*dY,nC*dB*dX*dY,nX*dB*dC*dY,nY*dB*dC*dX,T]
  let J := f 1*f 2-f 3*f 4-f 3-f 4
  let E := nB*nC*dX*dY-nX*nY*dB*dC-nX*dB*dC*dY-nY*dB*dC*dX
  let W := nX*nY*dB*dC
  have sp : 0<s := sub_pos.mpr (lower 5 (by decide))
  have tp : 0<T := by dsimp [T]; positivity
  have tn : (T:ℚ)≠0 := by exact_mod_cast tp.ne'
  have db : (dB:ℚ)≠0 := by exact_mod_cast pdB.ne'
  have dc : (dC:ℚ)≠0 := by exact_mod_cast pdC.ne'
  have dx : (dX:ℚ)≠0 := by exact_mod_cast pdX.ne'
  have dy : (dY:ℚ)≠0 := by exact_mod_cast pdY.ne'
  change f 1=_ at b
  change f 2=_ at c
  change f 3=_ at x
  change f 4=_ at y
  have f0 : f 0=0 := by simp [f]
  have f5 : f 5=1 := div_self sp.ne'
  have repr (i : Fin 6) : (V i:ℚ)=(T:ℚ)*f i := by
    fin_cases i
    · change (0:ℚ)=T*f 0
      rw [f0,mul_zero]
    · change ((nB*dC*dX*dY:ℤ):ℚ)=T*f 1
      rw [b]
      dsimp [T]
      push_cast
      field_simp [db]
      <;> ring
    · change ((nC*dB*dX*dY:ℤ):ℚ)=T*f 2
      rw [c]
      dsimp [T]
      push_cast
      field_simp [dc]
      <;> ring
    · change ((nX*dB*dC*dY:ℤ):ℚ)=T*f 3
      rw [x]
      dsimp [T]
      push_cast
      field_simp [dx]
      <;> ring
    · change ((nY*dB*dC*dX:ℤ):ℚ)=T*f 4
      rw [y]
      dsimp [T]
      push_cast
      field_simp [dy]
      <;> ring
    · change (T:ℚ)=T*f 5
      rw [f5,mul_one]
  have eEq : (E:ℚ)=T*J := by
    dsimp [E,T,J]
    rw [b,c,x,y]
    push_cast
    field_simp [db,dc,dx,dy]
    <;> ring
  have wEq : (W:ℚ)=T*(f 3*f 4) := by
    dsimp [W,T]
    rw [x,y]
    push_cast
    field_simp [dx,dy]
    <;> ring
  let j₀ := P 0*P 1+P 0*P 2+P 1*P 2-(P 3*P 4+P 3*P 5+P 4*P 5)
  have jEq : s^2*J=j₀ := by
    dsimp [J,f]
    field_simp [sp.ne']
    dsimp [s,j₀]
    linear_combination -2*P 0*trace
  have jp : 0<J := pos_of_mul_pos_right (by rw [jEq]; exact discr) (sq_nonneg s)
  have prodShift : (P 0/s)*J=f 3*f 4 := by
    have j' : J=j₀/s^2 := by
      apply (eq_div_iff (pow_ne_zero _ sp.ne')).mpr
      rw [mul_comm,jEq]
    rw [j']
    dsimp [f]
    field_simp [sp.ne']
    dsimp [j₀,s]
    linear_combination product+P 0^2*trace
  have ii (i : Fin 6) : 0≤f i ∧ f i≤1 := by
    constructor
    · apply div_nonneg _ sp.le
      by_cases ni : i=0
      · simp [ni]
      · exact sub_nonneg.mpr (lower i ni).le
    · apply (div_le_iff₀ sp).mpr
      rw [one_mul]
      by_cases ni : i=5
      · simp [ni,s]
      · dsimp [s]
        linarith only [upper i ni]
  have tr : 0<(T:ℚ) := by exact_mod_cast tp
  have er : 0<(E:ℚ) := by rw [eEq]; exact mul_pos tr jp
  have wBounds : 0≤W ∧ W≤T := by
    have wNon := mul_nonneg (ii 3).1 (ii 4).1
    have wUp := mul_le_mul (ii 3).2 (ii 4).2 (ii 4).1 zero_le_one
    have wr0 := mul_nonneg tr.le wNon
    have wr1 := mul_le_mul_of_nonneg_left wUp tr.le
    rw [←wEq, mul_one, mul_one] at wr1
    rw [←wEq] at wr0
    exact ⟨by exact_mod_cast wr0,by exact_mod_cast wr1⟩
  have eBounds : 0<E ∧ E≤T := by
    have jUp : J≤1 := by
      have h₁ := mul_le_mul (ii 1).2 (ii 2).2 (ii 2).1 zero_le_one
      have h₂ := mul_nonneg (ii 3).1 (ii 4).1
      dsimp [J]
      linarith only [h₁,h₂,(ii 3).1,(ii 4).1]
    have eUp := mul_le_mul_of_nonneg_left jUp tr.le
    rw [←eEq,mul_one] at eUp
    exact ⟨by exact_mod_cast er,by exact_mod_cast eUp⟩
  have vBounds (i : Fin 6) : 0≤V i ∧ V i≤T := by
    have lo := mul_nonneg tr.le (ii i).1
    have hi := mul_le_mul_of_nonneg_left (ii i).2 tr.le
    rw [←repr i] at lo
    rw [←repr i,mul_one] at hi
    exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
  refine ⟨s/((E:ℚ)*T),div_pos sp (mul_pos er tr),fun i => W*T+E*V i,?_,?_⟩
  · intro i
    push_cast
    rw [repr i,wEq,eEq,←prodShift]
    dsimp [f]
    field_simp [sp.ne',tr.ne',jp.ne']
    <;> ring
  · intro i
    have lo := add_nonneg (mul_nonneg wBounds.1 tp.le) (mul_nonneg eBounds.1.le (vBounds i).1)
    have hi₁ := mul_le_mul_of_nonneg_right wBounds.2 tp.le
    have hi₂ := mul_le_mul eBounds.2 (vBounds i).2 (vBounds i).1 tp.le
    have hi : W*T+E*V i≤2*(M:ℤ)^2 := by
      have hh := mul_le_mul (show T≤(M:ℤ) from cap) cap tp.le (by positivity)
      nlinarith only [hi₁,hi₂,hh]
    have fin : ((W*T+E*V i).natAbs:ℤ)≤((2*M^2:ℕ):ℤ) := by
      rw [Int.natAbs_of_nonneg lo]
      exact_mod_cast hi
    exact_mod_cast fin

/-- Every physical balanced profile has a positive integral representative
of height at most 512 times the configuration height to the thirtieth. -/
theorem profile_bound {P : Fin 6 → ℚ} (p : Physical P) :
    ProfileBound P (512*configurationHeight P^30) := by
  let k := spanRatio (P 0) (P 3) (P 5)
  let b := cross (P 0) (P 3) (P 5) (P 1)
  let c := cross (P 0) (P 3) (P 5) (P 2)
  let y := cross (P 0) (P 3) (P 5) (P 4)
  let R := configurationHeight P
  have ax := p.2.1 3 (by decide)
  have xz := p.2.2.1 3 (by decide)
  have middlePos (i : Fin 6) (i0 : i≠0) (i5 : i≠5) :
      0<cross (P 0) (P 3) (P 5) (P i) := by
    apply div_pos (mul_pos (sub_pos.mpr (p.2.1 i i0)) (sub_pos.mpr xz))
    exact mul_pos (sub_pos.mpr (p.2.2.1 i i5)) (sub_pos.mpr ax)
  have kp : 0<k := div_pos (sub_pos.mpr xz) (sub_pos.mpr ax)
  have bp : 0<b := middlePos 1 (by decide) (by decide)
  have cp : 0<c := middlePos 2 (by decide) (by decide)
  have yp : 0<y := middlePos 4 (by decide) (by decide)
  have eb := span_coordinate ax xz (p.2.1 1 (by decide)) (p.2.2.1 1 (by decide))
  have ec := span_coordinate ax xz (p.2.1 2 (by decide)) (p.2.2.1 2 (by decide))
  have ey := span_coordinate ax xz (p.2.1 4 (by decide)) (p.2.2.1 4 (by decide))
  have ex := span_anchor ax xz
  change _=b/(k+b) at eb
  change _=c/(k+c) at ec
  change _=y/(k+y) at ey
  change _=1/(k+1) at ex
  have tt : b/(k+b)+c/(k+c)=1+1/(k+1)+y/(k+y) := by
    rw [←eb,←ec,←ey,←ex]
    field_simp [sub_ne_zero.mpr (ax.trans xz).ne']
    linear_combination p.2.2.2.1
  have br : H b≤R := le_max_left _ _
  have cr : H c≤R := le_trans (le_max_left _ _) (le_max_right _ _)
  have yr : H y≤R := le_trans (le_max_right _ _) (le_max_right _ _)
  have kr : H k≤R^3 := (span_height kp bp cp yp tt).trans (by
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul br cr) yr)
  obtain ⟨pdb,hdb,fb⟩ := frame_fraction kp bp
  obtain ⟨pdc,hdc,fc⟩ := frame_fraction kp cp
  obtain ⟨pdx,hdx,fx⟩ := frame_fraction kp (zero_lt_one : (0:ℚ)<1)
  obtain ⟨pdy,hdy,fy⟩ := frame_fraction kp yp
  have scalar (r : ℚ) (hr : H r≤R) :
      2*(H k:ℤ)*H r≤2*(R:ℤ)^4 := by
    have e := Nat.mul_le_mul kr hr
    have d : H k*H r≤R^4 := by simpa [pow_succ] using e
    have d' : (H k:ℤ)*(H r:ℤ)≤(R:ℤ)^4 := by exact_mod_cast d
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left d' (by norm_num : (0:ℤ)≤2)
  have hdX : frameDen k 1≤2*(R:ℤ)^3 := by
    have kk : (H k:ℤ)≤(R:ℤ)^3 := by exact_mod_cast kr
    calc
      _ ≤ 2*(H k:ℤ)*H (1:ℚ) := hdx
      _ = 2*(H k:ℤ) := by norm_num [H]
      _ ≤ _ := mul_le_mul_of_nonneg_left kk (by norm_num)
  have m : frameDen k b*frameDen k c*frameDen k 1*frameDen k y≤((16*R^15:ℕ):ℤ) := by
    calc
      _ ≤ (2*(R:ℤ)^4)*(2*(R:ℤ)^4)*(2*(R:ℤ)^3)*(2*(R:ℤ)^4) :=
        mul_le_mul (mul_le_mul (mul_le_mul (hdb.trans (scalar b br)) (hdc.trans (scalar c cr))
          pdc.le (by positivity)) hdX pdx.le (by positivity))
          (hdy.trans (scalar y yr)) pdy.le (by positivity)
      _ = _ := by push_cast; ring
  have out := recover_integral p pdb pdc pdx pdy m (eb.trans fb) (ec.trans fc)
    (ex.trans fx) (ey.trans fy)
  change ProfileBound P (512*R^30)
  have eq : 2*(16*R^15)^2=512*R^30 := by ring
  exact eq ▸ out

theorem height_both_ways {P : Fin 6 → ℚ} (p : Physical P) :
    configurationHeight P≤profileHeight P^2 ∧ profileHeight P≤512*configurationHeight P^30 := by
  have bd := profile_bound p
  have hs : {B | ProfileBound P B}.Nonempty := ⟨_,bd⟩
  exact ⟨configuration_le p (Nat.sInf_mem hs),Nat.sInf_le bd⟩

def gridProfile (g : Grid ℤ) : Fin 6 → ℚ :=
  ![cubes (even g) 0,cubes (even g) 1,cubes (even g) 2,
    cubes (odd g) 0,cubes (odd g) 1,cubes (odd g) 2]

theorem grid_physical {g : Grid ℤ} (hg : g∈candidates) : Physical (gridProfile g) := by
  obtain ⟨ap,ax,ay,xb,yb,xc,_,bz,cz⟩ := WholeSquareCyclicGrowth.comparisons hg.1
  have lift {u v : ℤ} (h : u<v) : (u:ℚ)^3<(v:ℚ)^3 :=
    (Odd.strictMono_pow (R:=ℚ) (by decide : Odd 3)) (by exact_mod_cast h)
  obtain ⟨st,pr,dj⟩ := physical_equations hg true
  change pair (cubes (even g))-pair (cubes (odd g))=(SixGaps.gapProduct g:ℚ) at dj
  refine ⟨?_,?_,?_,st,pr,?_⟩
  · simpa [gridProfile,cubes,even] using lift ap
  · intro i hi
    fin_cases i
    · exact (hi (by decide)).elim
    · exact lift (ax.trans xb)
    · exact lift (ax.trans xc)
    · exact lift ax
    · exact lift ay
    · exact lift ((ax.trans xb).trans bz)
  · intro i hi
    fin_cases i
    · exact lift ((ax.trans xb).trans bz)
    · exact lift bz
    · exact lift cz
    · exact lift (xb.trans bz)
    · exact lift (yb.trans bz)
    · exact (hi (by decide)).elim
  · change 0<pair (cubes (even g))-pair (cubes (odd g))
    rw [dj]
    exact_mod_cast ResidualGapProduct.gapProduct_pos hg.1

theorem grid_height_both_ways {g : Grid ℤ} (hg : g∈candidates) :
    configurationHeight (gridProfile g)≤profileHeight (gridProfile g)^2 ∧
      profileHeight (gridProfile g)≤512*configurationHeight (gridProfile g)^30 :=
  height_both_ways (grid_physical hg)

def evenDirection (P : Fin 6 → ℚ) : ℚ := (P 2-P 0)/(P 1-P 0)
def oddDirection (P : Fin 6 → ℚ) : ℚ := (P 4-P 5)/(P 3-P 5)

private theorem direction_le {P : Fin 6 → ℚ} {M : ℕ} (p : Physical P) (h : ProfileBound P M)
    (i j k : Fin 6) (ne : P k≠P i) : H ((P j-P i)/(P k-P i))≤M := by
  obtain ⟨h,hp,v,eq,vb⟩ := h
  have vp (i : Fin 6) : 0≤v i := by
    have q : 0<P i := by
      by_cases hi : i=0
      · simpa [hi] using p.1
      · exact p.1.trans (p.2.1 i hi)
    rw [eq] at q
    exact_mod_cast (pos_of_mul_pos_right q hp.le).le
  have cap (i : Fin 6) : v i≤M := by
    have e : ((v i).natAbs:ℤ)≤M := by exact_mod_cast vb i
    rwa [Int.natAbs_of_nonneg (vp i)] at e
  have diff (u v' : Fin 6) : (v u-v v').natAbs≤M := by
    by_cases h : v v'≤v u
    · have h' : (v u-v v' : ℤ)≤M := by linarith only [cap u,vp v']
      exact_mod_cast (show ((v u-v v').natAbs:ℤ)≤M by
        rw [Int.natAbs_of_nonneg (sub_nonneg.mpr h)]
        exact h')
    · have eq' : (v u-v v').natAbs=(v v'-v u).natAbs := by
        rw [←Int.natAbs_neg]
        congr 1
        ring
      have h' : (v v'-v u : ℤ)≤M := by linarith only [cap v',vp u]
      rw [eq']
      exact_mod_cast (show ((v v'-v u).natAbs:ℤ)≤M by
        rw [Int.natAbs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
        exact h')
  have nz : v k-v i≠0 := by
    intro z
    apply ne
    rw [eq k,eq i,sub_eq_zero.mp z]
  have rwFrac : (P j-P i)/(P k-P i)=((v j-v i:ℤ):ℚ)/((v k-v i:ℤ):ℚ) := by
    have nc : (v k:ℚ)-(v i:ℚ)≠0 := by exact_mod_cast nz
    rw [eq j,eq k,eq i]
    push_cast
    field_simp [hp.ne',nc]
  rw [rwFrac]
  exact (H_frac _ _ nz).trans (max_le (diff j i) (diff k i))

theorem direction_heights {P : Fin 6 → ℚ} (p : Physical P) :
    max (H (evenDirection P)) (H (oddDirection P))≤profileHeight P := by
  have hs : {B | ProfileBound P B}.Nonempty := ⟨_,profile_bound p⟩
  have bd : ProfileBound P (profileHeight P) := Nat.sInf_mem hs
  exact max_le (direction_le p bd 0 2 1 (p.2.1 1 (by decide)).ne')
    (direction_le p bd 5 4 3 (p.2.2.1 3 (by decide)).ne)

theorem grid_direction_heights {g : Grid ℤ} (hg : g∈candidates) :
    max (H (evenDirection (gridProfile g))) (H (oddDirection (gridProfile g)))≤
      512*configurationHeight (gridProfile g)^30 :=
  (direction_heights (grid_physical hg)).trans (grid_height_both_ways hg).2

#print axioms span_coordinate
#print axioms span_anchor
#print axioms span_height
#print axioms configuration_le
#print axioms profile_bound
#print axioms height_both_ways
#print axioms grid_physical
#print axioms grid_height_both_ways
#print axioms direction_heights
#print axioms grid_direction_heights
end OMA.SemiMagicCubes.WholeSquareScoreFrameHeight
