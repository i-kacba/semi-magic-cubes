import WholeSquareHesseDenominator
import WholeSquareCyclicGrowth
import WholeSquareCyclicContent
import WholeSquareBlackboard

/-! The exact fourth-power residue at an inert collision of the two axes. -/
namespace OMA.SemiMagicCubes.WholeSquareHesseInert

open ResearchClaims WholeSquareHesseDenominator
open WholeSquareCyclicGrowth (a b c comparisons)
open WholeSquareCanonicalCyclic (cycle trGrid)

private theorem depth {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : a≠0) {h : ℕ}
    (d : (p:ℤ)^h∣a) : h≤padicValInt p a :=
  ((padicValInt_dvd_iff _ _).mp d).resolve_left ha

private theorem min_factors {p : ℕ} [Fact p.Prime] {x y : ℤ} (xn : x≠0) (yn : y≠0) :
    ∃ r s : ℤ, x=(p:ℤ)^(min (padicValInt p x) (padicValInt p y))*r ∧
      y=(p:ℤ)^(min (padicValInt p x) (padicValInt p y))*s ∧
      ¬ ((p:ℤ)∣r ∧ (p:ℤ)∣s) := by
  let d := min (padicValInt p x) (padicValInt p y)
  obtain ⟨r,er⟩ := (pow_dvd_pow (p:ℤ) (min_le_left (padicValInt p x) (padicValInt p y))).trans
    (padicValInt_dvd (p:=p) x)
  obtain ⟨s,es⟩ := (pow_dvd_pow (p:ℤ) (min_le_right (padicValInt p x) (padicValInt p y))).trans
    (padicValInt_dvd (p:=p) y)
  refine ⟨r,s,er,es,?_⟩
  rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩
  have xr : (p:ℤ)^(d+1)∣x := ⟨m,by rw [er,hm,pow_succ,mul_assoc]⟩
  have yr : (p:ℤ)^(d+1)∣y := ⟨n,by rw [es,hn,pow_succ,mul_assoc]⟩
  have le : d+1≤d := le_min (depth xn xr) (depth yn yr)
  omega

private theorem inert_norm_unit {p : ℕ} [Fact p.Prime] (hi : p%3=2) {r s : ℤ}
    (unit : ¬ ((p:ℤ)∣r ∧ (p:ℤ)∣s)) : ¬ (p:ℤ)∣WholeSquareHesseDenominator.norm r s := by
  intro d
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (WholeSquareHesseDenominator.norm r s) p).mpr d
  have eq : (r:ZMod p)^2 + (r:ZMod p)*(-(s:ZMod p))+(-(s:ZMod p))^2=0 := by
    unfold WholeSquareHesseDenominator.norm at z
    push_cast at z
    linear_combination z
  obtain ⟨r0,s0⟩ := WholeSquareBlackboard.inert_norm_zero hi eq
  exact unit ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp r0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp (neg_eq_zero.mp s0)⟩

private theorem norm_depth {p : ℕ} [Fact p.Prime] (hi : p%3=2) {x y : ℤ}
    (xn : x≠0) (yn : y≠0) :
    padicValInt p (WholeSquareHesseDenominator.norm x y)=2*min (padicValInt p x) (padicValInt p y) := by
  obtain ⟨r,s,er,es,hu⟩ := min_factors (p:=p) xn yn
  let d := min (padicValInt p x) (padicValInt p y)
  change x=(p:ℤ)^d*r at er
  change y=(p:ℤ)^d*s at es
  have no := inert_norm_unit hi hu
  have nz : WholeSquareHesseDenominator.norm r s≠0 := fun z => no (z ▸ dvd_zero _)
  have pn : (p:ℤ)≠0 := by exact_mod_cast (‹Fact p.Prime›.out).ne_zero
  have power : (p:ℤ)^(2*d)=((p:ℤ)^d)^2 := by rw [Nat.mul_comm,pow_mul]
  have eq : WholeSquareHesseDenominator.norm x y=(p:ℤ)^(2*d)*WholeSquareHesseDenominator.norm r s := by
    rw [er,es,power]
    unfold WholeSquareHesseDenominator.norm
    ring
  change padicValInt p (WholeSquareHesseDenominator.norm x y)=2*d
  rw [eq,padicValInt.mul (pow_ne_zero _ pn) nz,padicValInt.eq_zero_of_not_dvd no,add_zero,
    WholeSquareBlackboard.padicValInt_pow pn,padicValInt_self,mul_one]

private theorem leading_unit {p : ℕ} [Fact p.Prime] (hi : p%3=2) {s A B r t u v : ℤ}
    (su : ¬ (p:ℤ)∣s) (ha : (p:ℤ)∣A) (hb : (p:ℤ)∣B)
    (row : ¬ ((p:ℤ)∣r ∧ (p:ℤ)∣t)) (col : ¬ ((p:ℤ)∣u ∧ (p:ℤ)∣v)) :
    ¬ ((p:ℤ)∣s*(t*(u-v)-r*u)-A*v*r*t-B*v*r*u ∧
      (p:ℤ)∣s*(r*(v-u)-t*v)-A*u*r*t-B*u*v*t) := by
  rintro ⟨d,e⟩
  have d1 := dvd_add (dvd_add d (ha.mul_right (v*r*t))) (hb.mul_right (v*r*u))
  have e1 := dvd_add (dvd_add e (ha.mul_right (u*r*t))) (hb.mul_right (u*v*t))
  have d2 : (p:ℤ)∣s*(t*(u-v)-r*u) := by
    have e : s*(t*(u-v)-r*u)=s*(t*(u-v)-r*u)-A*v*r*t-B*v*r*u+A*(v*r*t)+B*(v*r*u) := by ring
    rw [e]
    exact d1
  have e2 : (p:ℤ)∣s*(r*(v-u)-t*v) := by
    have e : s*(r*(v-u)-t*v)=s*(r*(v-u)-t*v)-A*u*r*t-B*u*v*t+A*(u*r*t)+B*(u*v*t) := by ring
    rw [e]
    exact e1
  have pr := Nat.prime_iff_prime_int.mp (‹Fact p.Prime›.out)
  have l := (pr.dvd_or_dvd d2).resolve_left su
  have h := (pr.dvd_or_dvd e2).resolve_left su
  have un := inert_norm_unit hi col
  have rd : (p:ℤ)∣r*WholeSquareHesseDenominator.norm u v := by
    have eq : r*WholeSquareHesseDenominator.norm u v= -(v*(t*(u-v)-r*u)+(u-v)*(r*(v-u)-t*v)) := by unfold WholeSquareHesseDenominator.norm; ring
    rw [eq,dvd_neg]
    exact dvd_add (l.mul_left _) (h.mul_left _)
  have td : (p:ℤ)∣t*WholeSquareHesseDenominator.norm u v := by
    have eq : t*WholeSquareHesseDenominator.norm u v= -((v-u)*(t*(u-v)-r*u)+u*(r*(v-u)-t*v)) := by unfold WholeSquareHesseDenominator.norm; ring
    rw [eq,dvd_neg]
    exact dvd_add (l.mul_left _) (h.mul_left _)
  exact row ⟨(pr.dvd_or_dvd rd).resolve_right un,(pr.dvd_or_dvd td).resolve_right un⟩

/-- At an inert prime a collision of both axes has exactly the sum of
the two axial depths in the minimum difference of even cube products. -/
theorem mixed_depth {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (hp : p.Prime) (hi : p%3=2) (unit : ¬ (p:ℤ)∣g 0 0)
    (r₁ : (p:ℤ)∣g 1 0^3-g 0 0^3) (r₂ : (p:ℤ)∣g 2 0^3-g 0 0^3)
    (c₁ : (p:ℤ)∣g 0 1^3-g 0 0^3) (c₂ : (p:ℤ)∣g 0 2^3-g 0 0^3) :
    min (padicValInt p ((a g)^3-(b g)^3)) (padicValInt p ((a g)^3-(c g)^3)) =
      min (padicValInt p (g 1 0^3-g 0 0^3)) (padicValInt p (g 2 0^3-g 0 0^3)) +
      min (padicValInt p (g 0 1^3-g 0 0^3)) (padicValInt p (g 0 2^3-g 0 0^3)) := by
  let : Fact p.Prime := ⟨hp⟩
  let A := min (padicValInt p (g 1 0^3-g 0 0^3)) (padicValInt p (g 2 0^3-g 0 0^3))
  let B := min (padicValInt p (g 0 1^3-g 0 0^3)) (padicValInt p (g 0 2^3-g 0 0^3))
  let s := g 0 0^3
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have r1n := (sub_pos.mpr (mono (hg.2.2.2.1 0 (by decide : (0:Fin 3)<1)))).ne'
  have r2n := (sub_pos.mpr (mono (hg.2.2.2.1 0 (by decide : (0:Fin 3)<2)))).ne'
  have c1n := (sub_pos.mpr (mono (hg.2.2.1 0 (by decide : (0:Fin 3)<1)))).ne'
  have c2n := (sub_pos.mpr (mono (hg.2.2.1 0 (by decide : (0:Fin 3)<2)))).ne'
  obtain ⟨r,t,er,et,rr⟩ := min_factors (p:=p) r1n r2n
  obtain ⟨u,v,eu,ev,cc⟩ := min_factors (p:=p) c1n c2n
  change g 1 0^3-g 0 0^3=(p:ℤ)^A*r at er
  change g 2 0^3-g 0 0^3=(p:ℤ)^A*t at et
  change g 0 1^3-g 0 0^3=(p:ℤ)^B*u at eu
  change g 0 2^3-g 0 0^3=(p:ℤ)^B*v at ev
  let X := (p:ℤ)^A
  let Y := (p:ℤ)^B
  have entry (i j : Fin 3) : g i j^3=g i 0^3+g 0 j^3-g 0 0^3 := by
    linarith only [hg.2.2.2.2 i j]
  have v1 : g 1 0^3=s+X*r := by dsimp [s,X]; linarith only [er]
  have v2 : g 2 0^3=s+X*t := by dsimp [s,X]; linarith only [et]
  have h1 : g 0 1^3=s+Y*u := by dsimp [s,Y]; linarith only [eu]
  have h2 : g 0 2^3=s+Y*v := by dsimp [s,Y]; linarith only [ev]
  let F := s*(t*(u-v)-r*u)-X*v*r*t-Y*v*r*u
  let H := s*(r*(v-u)-t*v)-X*u*r*t-Y*u*v*t
  have fb : (a g)^3-(b g)^3=(p:ℤ)^(A+B)*F := by
    unfold a b cycle
    simp only [mul_pow]
    rw [entry 1 1,entry 2 2,entry 2 1,v1,v2,h1,h2,pow_add]
    change s*(s+X*r+(s+Y*u)-s)*(s+X*t+(s+Y*v)-s) -
      (s+Y*v)*(s+X*r)*(s+X*t+(s+Y*u)-s) = X*Y*F
    dsimp only [F]
    ring
  have fc : (a g)^3-(c g)^3=(p:ℤ)^(A+B)*H := by
    unfold a c cycle trGrid
    simp only [mul_pow]
    rw [entry 1 1,entry 2 2,entry 1 2,v1,v2,h1,h2,pow_add]
    change s*(s+X*r+(s+Y*u)-s)*(s+X*t+(s+Y*v)-s) -
      (s+X*t)*(s+Y*u)*(s+X*r+(s+Y*v)-s) = X*Y*H
    dsimp only [H]
    ring
  have ha : 1≤A := le_min (depth r1n (by simpa only [pow_one] using r₁))
    (depth r2n (by simpa only [pow_one] using r₂))
  have hb : 1≤B := le_min (depth c1n (by simpa only [pow_one] using c₁))
    (depth c2n (by simpa only [pow_one] using c₂))
  have no : ¬ ((p:ℤ)∣F ∧ (p:ℤ)∣H) :=
    leading_unit hi (fun d => unit ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow d))
      (dvd_pow_self _ (by omega : A≠0)) (dvd_pow_self _ (by omega : B≠0)) rr cc
  obtain ⟨_,ax,_,xb,_,xc,_,_,_⟩ := comparisons hg
  have bn := (sub_neg.mpr (mono (ax.trans xb))).ne
  have cn := (sub_neg.mpr (mono (ax.trans xc))).ne
  have F0 : F≠0 := fun z => bn (by rw [fb,z,mul_zero])
  have H0 : H≠0 := fun z => cn (by rw [fc,z,mul_zero])
  have pn : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have pv : padicValInt p ((p:ℤ)^(A+B))=A+B := by
    rw [WholeSquareBlackboard.padicValInt_pow pn,padicValInt_self,mul_one]
  rw [fb,fc,padicValInt.mul (pow_ne_zero _ pn) F0,padicValInt.mul (pow_ne_zero _ pn) H0,pv]
  classical
  by_cases f : (p:ℤ)∣F
  · rw [padicValInt.eq_zero_of_not_dvd (fun h => no ⟨f,h⟩),add_zero,min_eq_right (by omega)]
  · rw [padicValInt.eq_zero_of_not_dvd f,add_zero,min_eq_left (by omega)]

private theorem same_cube_depth {p : ℕ} [Fact p.Prime] (hi : p%3=2) {k u : ℤ}
    (ku : k≠u) (unit : ¬ (p:ℤ)∣k) (e : (p:ℤ)∣k^3-u^3) :
    (p:ℤ)∣k-u ∧ padicValInt p (k^3-u^3)=padicValInt p (k-u) := by
  have hp := (‹Fact p.Prime›.out)
  have pd : (p:ℤ)∣u^3-k^3 := by simpa only [neg_sub,dvd_neg] using (dvd_neg.mpr e)
  have close := RationalGapDenominator.root_congr hp hi unit pd
  have d : (p:ℤ)∣k-u := by simpa only [neg_sub,dvd_neg] using (dvd_neg.mpr close)
  have p3 : p≠3 := by intro h; rw [h] at hi; norm_num at hi
  have nq := RationalGapDenominator.Q_not_dvd hp p3 unit d
  have q0 : RationalGapDenominator.Q k u≠0 := fun h => nq (h ▸ dvd_zero _)
  have eq : k^3-u^3=(k-u)*RationalGapDenominator.Q k u := by unfold RationalGapDenominator.Q; ring
  refine ⟨d,?_⟩
  rw [eq,padicValInt.mul (sub_ne_zero.mpr ku) q0,padicValInt.eq_zero_of_not_dvd nq,add_zero]

/-- At an inert collision the binary cubic has depth twice the sum of the
minimal axial depths. The fourth-power remainder therefore records one parity. -/
theorem collision_bad_depth {g : Grid ℤ} (hg : SortedRootGrid g) {p : ℕ}
    (hp : p.Prime) (hi : p%3=2) (unit : ¬ (p:ℤ)∣g 0 0)
    (r₁ : (p:ℤ)∣g 1 0^3-g 0 0^3) (r₂ : (p:ℤ)∣g 2 0^3-g 0 0^3)
    (c₁ : (p:ℤ)∣g 0 1^3-g 0 0^3) (c₂ : (p:ℤ)∣g 0 2^3-g 0 0^3) :
    padicValInt p (badFactor (parameter (a g) (b g) (c g))) =
      2*(min (padicValInt p (g 1 0^3-g 0 0^3)) (padicValInt p (g 2 0^3-g 0 0^3)) +
      min (padicValInt p (g 0 1^3-g 0 0^3)) (padicValInt p (g 0 2^3-g 0 0^3))) := by
  let : Fact p.Prime := ⟨hp⟩
  let k := a g
  let u := b g
  let v := c g
  let t := parameter k u v
  let A := min (padicValInt p (g 1 0^3-g 0 0^3)) (padicValInt p (g 2 0^3-g 0 0^3))
  let B := min (padicValInt p (g 0 1^3-g 0 0^3)) (padicValInt p (g 0 2^3-g 0 0^3))
  have p3 : p≠3 := by intro h; rw [h] at hi; norm_num at hi
  have p3z : ¬ (p:ℤ)∣3 := fun d => p3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast d))
  have pr := Nat.prime_iff_prime_int.mp hp
  have cr (i : Fin 3) : (p:ℤ)∣g i 0^3-g 0 0^3 := by
    rcases WholeSquareCubicSlopeDet.three_cases i with rfl | rfl | rfl
    · simp
    · exact r₁
    · exact r₂
  have cc (j : Fin 3) : (p:ℤ)∣g 0 j^3-g 0 0^3 := by
    rcases WholeSquareCubicSlopeDet.three_cases j with rfl | rfl | rfl
    · simp
    · exact c₁
    · exact c₂
  have allUnit (i j : Fin 3) : ¬ (p:ℤ)∣g i j := by
    have eq : g i j^3-g 0 0^3=(g i 0^3-g 0 0^3)+(g 0 j^3-g 0 0^3) := by
      linear_combination hg.2.2.2.2 i j
    intro hd
    apply unit ∘ pr.dvd_of_dvd_pow (n:=3)
    have h := dvd_sub (dvd_pow hd (by decide : (3:ℕ)≠0)) (eq ▸ dvd_add (cr i) (cc j))
    simpa only [sub_sub_cancel] using h
  have kn : ¬ (p:ℤ)∣k := by
    unfold k a
    intro d
    rcases pr.dvd_or_dvd d with e|e
    · exact (pr.dvd_or_dvd e).elim (allUnit 0 0) (allUnit 1 1)
    · exact allUnit 2 2 e
  have un : ¬ (p:ℤ)∣u := by
    unfold u b cycle
    intro d
    rcases pr.dvd_or_dvd d with e|e
    · exact (pr.dvd_or_dvd e).elim (allUnit 0 2) (allUnit 1 0)
    · exact allUnit 2 1 e
  have vn : ¬ (p:ℤ)∣v := by
    unfold v c cycle trGrid
    intro d
    rcases pr.dvd_or_dvd d with e|e
    · exact (pr.dvd_or_dvd e).elim (allUnit 2 0) (allUnit 0 1)
    · exact allUnit 1 2 e
  obtain ⟨kp,ax,_,xu,_,xv,_,_,_⟩ := comparisons hg
  have ku : k<u := ax.trans xu
  have kv : k<v := ax.trans xv
  have up : 0<u := kp.trans ku
  have vp : 0<v := kp.trans kv
  have eqV : min (padicValInt p (k^3-u^3)) (padicValInt p (k^3-v^3))=A+B :=
    mixed_depth hg hp hi unit r₁ r₂ c₁ c₂
  have mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have Ap : 1≤A := le_min (depth (sub_pos.mpr (mono (hg.2.2.2.1 0 (by decide : (0:Fin 3)<1)))).ne'
    (by simpa only [pow_one] using r₁))
    (depth (sub_pos.mpr (mono (hg.2.2.2.1 0 (by decide : (0:Fin 3)<2)))).ne'
      (by simpa only [pow_one] using r₂))
  have left : 1≤padicValInt p (k^3-u^3) := by
    have h := min_le_left (padicValInt p (k^3-u^3)) (padicValInt p (k^3-v^3))
    rw [eqV] at h
    omega
  have right : 1≤padicValInt p (k^3-v^3) := by
    have h := min_le_right (padicValInt p (k^3-u^3)) (padicValInt p (k^3-v^3))
    rw [eqV] at h
    omega
  obtain ⟨du,vu⟩ := same_cube_depth hi ku.ne kn (by
    simpa only [pow_one] using ((padicValInt_dvd_iff (p:=p) 1 _).mpr (Or.inr left)))
  obtain ⟨dv,vv⟩ := same_cube_depth hi kv.ne kn (by
    simpa only [pow_one] using ((padicValInt_dvd_iff (p:=p) 1 _).mpr (Or.inr right)))
  have sumUnit : ¬ (p:ℤ)∣k+u+v := by
    intro h
    have e : 3*k=(k+u+v)+(k-u)+(k-v) := by ring
    have d : (p:ℤ)∣3*k := by rw [e]; exact dvd_add (dvd_add h du) dv
    exact (pr.dvd_or_dvd d).elim p3z kn
  have nrm : 0<WholeSquareHesseDenominator.norm (k-u) (k-v) := by
    unfold WholeSquareHesseDenominator.norm
    nlinarith only [sq_nonneg ((k-u)-(k-v)),sq_nonneg (k-v),sq_pos_of_ne_zero (sub_ne_zero.mpr ku.ne)]
  have poly : sumCubes k u v-3*k*u*v=(k+u+v)*WholeSquareHesseDenominator.norm (k-u) (k-v) := by
    unfold sumCubes WholeSquareHesseDenominator.norm
    ring
  have diffpos : 0<sumCubes k u v-3*k*u*v := by rw [poly]; exact mul_pos (add_pos (add_pos kp up) vp) nrm
  have vd : padicValInt p (sumCubes k u v-3*k*u*v)=2*(A+B) := by
    rw [poly,padicValInt.mul (add_pos (add_pos kp up) vp).ne' nrm.ne',
      padicValInt.eq_zero_of_not_dvd sumUnit,zero_add,norm_depth hi
        (sub_ne_zero.mpr ku.ne) (sub_ne_zero.mpr kv.ne),←vu,←vv,eqV]
  have pu : ¬ (p:ℤ)∣3*k*u*v := by
    intro d
    rcases pr.dvd_or_dvd d with e|e
    · rcases pr.dvd_or_dvd e with e|e
      · exact (pr.dvd_or_dvd e).elim p3z kn
      · exact un e
    · exact vn e
  have denUnit : ¬ (p:ℤ)∣(t.den:ℤ) := by
    intro n
    have d : (t.den:ℤ)∣3*k*u*v := by
      unfold t parameter
      rw [show (3:ℚ)*(k:ℚ)*u*v=((3*k*u*v:ℤ):ℚ) by push_cast; ring,←Rat.divInt_eq_div]
      exact Rat.den_dvd _ _
    exact pu (n.trans d)
  have diff : (t.den:ℤ)*(sumCubes k u v-3*k*u*v)=(t.num-(t.den:ℤ))*(3*k*u*v) := by
    linear_combination relation kp up vp
  have d0 : (t.den:ℤ)≠0 := by exact_mod_cast t.den_ne_zero
  have eq0 : t.num-(t.den:ℤ)≠0 := by
    intro z
    rw [z,zero_mul] at diff
    exact (mul_ne_zero d0 diffpos.ne') diff
  have val := congrArg (padicValInt p) diff
  rw [padicValInt.mul d0 diffpos.ne',padicValInt.mul eq0 (by positivity : 3*k*u*v≠0),
    padicValInt.eq_zero_of_not_dvd denUnit,padicValInt.eq_zero_of_not_dvd pu,
    zero_add,add_zero,vd] at val
  have par : (p:ℤ)∣t.num-(t.den:ℤ) :=
    by simpa only [pow_one] using ((padicValInt_dvd_iff (p:=p) 1 _).mpr (Or.inr (by omega)))
  have nu : ¬ (p:ℤ)∣t.num := by
    intro h
    exact denUnit (by simpa only [sub_sub_cancel] using dvd_sub h par)
  have qn := RationalGapDenominator.Q_not_dvd hp p3 nu par
  have q0 : RationalGapDenominator.Q t.num (t.den:ℤ)≠0 := fun e => qn (e ▸ dvd_zero _)
  change padicValInt p (badFactor t)=2*(A+B)
  have ef : badFactor t=(t.num-(t.den:ℤ))*RationalGapDenominator.Q t.num (t.den:ℤ) := by
    unfold badFactor RationalGapDenominator.Q
    ring
  rw [ef,padicValInt.mul eq0 q0,padicValInt.eq_zero_of_not_dvd qn,add_zero,←val]

/-- A collision prime that survives fourth-power removal spends a cube
in each diagonal-to-cycle difference of the original scores. -/
theorem surviving_collision_credit {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {p : ℕ} (hp : p.Prime) (hi : p%3=2)
    (r₁ : (p:ℤ)∣g 1 0^3-g 0 0^3) (r₂ : (p:ℤ)∣g 2 0^3-g 0 0^3)
    (c₁ : (p:ℤ)∣g 0 1^3-g 0 0^3) (c₂ : (p:ℤ)∣g 0 2^3-g 0 0^3)
    (odd : (min (padicValInt p (g 1 0^3-g 0 0^3)) (padicValInt p (g 2 0^3-g 0 0^3)) +
      min (padicValInt p (g 0 1^3-g 0 0^3)) (padicValInt p (g 0 2^3-g 0 0^3)))%2=1) :
    (¬ (p:ℤ)∣(WholeSquareCanonicalFibres.content g:ℤ)) ∧
      (p:ℤ)^3∣a g-b g ∧ (p:ℤ)^3∣a g-c g := by
  let : Fact p.Prime := ⟨hp⟩
  let pr := Nat.prime_iff_prime_int.mp hp
  let A := min (padicValInt p (g 1 0^3-g 0 0^3)) (padicValInt p (g 2 0^3-g 0 0^3))
  let B := min (padicValInt p (g 0 1^3-g 0 0^3)) (padicValInt p (g 0 2^3-g 0 0^3))
  have rr (i : Fin 3) : (p:ℤ)∣g i 0^3-g 0 0^3 := by
    rcases WholeSquareCubicSlopeDet.three_cases i with rfl | rfl | rfl
    · simp
    · exact r₁
    · exact r₂
  have cc (j : Fin 3) : (p:ℤ)∣g 0 j^3-g 0 0^3 := by
    rcases WholeSquareCubicSlopeDet.three_cases j with rfl | rfl | rfl
    · simp
    · exact c₁
    · exact c₂
  have uu := PrimitiveRoots.primitive_units_of_gap_content hg prim hp rr cc
  have ua : ¬ (p:ℤ)∣a g := by
    unfold a
    intro d
    rcases pr.dvd_or_dvd d with e|e
    · exact (pr.dvd_or_dvd e).elim (uu 0 0) (uu 1 1)
    · exact uu 2 2 e
  have E := mixed_depth hg hp hi (uu 0 0) r₁ r₂ c₁ c₂
  change min (padicValInt p ((a g)^3-(b g)^3)) (padicValInt p ((a g)^3-(c g)^3))=A+B at E
  let mono := Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)
  have ep {x y : ℤ} (h : x<y) (d : (p:ℤ)∣y^3-x^3) :
      1≤padicValInt p (y^3-x^3) :=
    depth (sub_pos.mpr (mono h)).ne' (by simpa only [pow_one] using d)
  have ap : 1≤A := le_min (ep (hg.2.2.2.1 0 (by decide)) r₁) (ep (hg.2.2.2.1 0 (by decide)) r₂)
  have bp : 1≤B := le_min (ep (hg.2.2.1 0 (by decide)) c₁) (ep (hg.2.2.1 0 (by decide)) c₂)
  change (A+B)%2=1 at odd
  have large : 3≤A+B := by omega
  have lower : 3≤padicValInt p ((a g)^3-(b g)^3) ∧ 3≤padicValInt p ((a g)^3-(c g)^3) := by
    have q : 3 ≤ min (padicValInt p ((a g)^3-(b g)^3)) (padicValInt p ((a g)^3-(c g)^3)) := by rwa [E]
    exact le_min_iff.mp q
  have cv {v : ℤ} (av : a g≠v) (lv : 3≤padicValInt p ((a g)^3-v^3)) :
      (p:ℤ)^3∣a g-v := by
    have d : (p:ℤ)∣(a g)^3-v^3 := by
      simpa only [pow_one] using ((padicValInt_dvd_iff (p:=p) 1 _).mpr (Or.inr (by omega)))
    have eq := (same_cube_depth hi av ua d).2
    exact (padicValInt_dvd_iff _ _).mpr (Or.inr (eq ▸ lv))
  obtain ⟨_,ax,_,xb,_,xc,_,_,_⟩ := comparisons hg
  refine ⟨?_,cv (ax.trans xb).ne lower.1,cv (ax.trans xc).ne lower.2⟩
  intro d
  have t := (WholeSquareCyclicContent.content_iff g _).mp d 0 0 1 1 (by decide) (by decide)
  exact (pr.dvd_or_dvd t).elim (uu 0 0) (uu 1 1)

#print axioms mixed_depth
#print axioms collision_bad_depth
#print axioms surviving_collision_credit

end OMA.SemiMagicCubes.WholeSquareHesseInert
