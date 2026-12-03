import WholeSquareIdentityPowers
import WholeSquareInertSpacing

/-! Exact prime depths shared by the Hesse bad factor and the cyclic sum. -/
namespace OMA.SemiMagicCubes.WholeSquareHesseDenominator

def sumCubes (k u v : ℤ) := k^3+u^3+v^3
def norm (u v : ℤ) := u^2-u*v+v^2
def parameter (k u v : ℤ) : ℚ := (sumCubes k u v : ℚ)/(3*(k:ℚ)*u*v)
def cyclicSum (k u v : ℤ) : ℚ := ((u+v:ℤ):ℚ)/k
def badFactor (t : ℚ) : ℤ := t.num^3-(t.den:ℤ)^3

private theorem eq_sum (k u v : ℤ) :
    sumCubes k u v=k^3+(u+v)*norm u v := by
  unfold sumCubes norm
  ring

theorem relation {k u v : ℤ} (kp : 0<k) (up : 0<u) (vp : 0<v) :
    ((parameter k u v).den:ℤ)*sumCubes k u v =
      (parameter k u v).num*(3*k*u*v) := by
  let t := parameter k u v
  have n : (3:ℚ)*(k:ℚ)*u*v ≠ 0 := by positivity
  have eq : t*(3*(k:ℚ)*u*v)=(sumCubes k u v : ℚ) := (div_mul_cancel₀ _ n)
  have he := congrArg (fun x : ℚ => (t.den:ℚ)*x) eq
  have cleared : (t.den:ℚ)*(sumCubes k u v : ℚ)=(t.num:ℚ)*(3*(k:ℚ)*u*v) := by
    calc _ = (t.den:ℚ)*(t*(3*(k:ℚ)*u*v)) := he.symm
         _ = (t*(t.den:ℚ))*(3*(k:ℚ)*u*v) := by ring
         _ = _ := by rw [Rat.mul_den_eq_num]
  exact_mod_cast cleared

private theorem sum_relation {k u v : ℤ} (kp : 0<k) :
    (cyclicSum k u v).num*k=((cyclicSum k u v).den:ℤ)*(u+v) := by
  let w := cyclicSum k u v
  have eq : w*(k:ℚ)=(u+v:ℤ) := div_mul_cancel₀ _ (by exact_mod_cast kp.ne')
  have e : (w.num:ℚ)*k=(w.den:ℚ)*(u+v:ℤ) := by
    rw [←Rat.mul_den_eq_num]
    linear_combination (w.den:ℚ)*eq
  exact_mod_cast e

private theorem prime_not_both {p : ℕ} (hp : p.Prime) (x : ℚ)
    (a : (p:ℤ) ∣ x.num) (b : (p:ℤ) ∣ (x.den:ℤ)) : False :=
  (Nat.prime_iff_prime_int.mp hp).not_isUnit ((Rat.isCoprime_num_den x).isUnit_of_dvd' a b)

theorem bad_units {p : ℕ} (hp : p.Prime) {t : ℚ} (d : (p:ℤ)∣badFactor t) :
    (¬ (p:ℤ)∣t.num) ∧ (¬ (p:ℤ)∣(t.den:ℤ)) := by
  let pr := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro hn
    have dd : (p:ℤ)∣(t.den:ℤ)^3 := by
      unfold badFactor at d
      have e := dvd_sub (dvd_pow hn (by decide : (3:ℕ)≠0)) d
      simpa only [sub_sub_cancel] using e
    exact prime_not_both hp t hn (pr.dvd_of_dvd_pow dd)
  · intro hd
    have dd : (p:ℤ)∣t.num^3 := by
      unfold badFactor at d
      simpa only [sub_add_cancel] using dvd_add d (dvd_pow hd (by decide : (3:ℕ)≠0))
    exact prime_not_both hp t (pr.dvd_of_dvd_pow dd) hd

theorem den_dvd {k u v : ℤ} :
    ((cyclicSum k u v).den:ℤ)∣k := by
  unfold cyclicSum
  rw [←Rat.divInt_eq_div]
  exact Rat.den_dvd _ _

private theorem common_power_cancels {p : ℕ} (hp : p.Prime) {k u v : ℤ} (kp : 0<k)
    (sd : (p:ℤ)^padicValInt p k ∣ u+v) : ¬ (p:ℤ)∣((cyclicSum k u v).den:ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  let e := padicValInt p k
  obtain ⟨k',ek⟩ := padicValInt_dvd (p:=p) k
  obtain ⟨s',es⟩ := sd
  change k=(p:ℤ)^e*k' at ek
  change u+v=(p:ℤ)^e*s' at es
  have un : ¬ (p:ℤ)∣k' := by
    rintro ⟨z,ez⟩
    have ex : (p:ℤ)^(e+1)∣k := ⟨z,by rw [ek,ez,pow_succ,mul_assoc]⟩
    have impossible := ((padicValInt_dvd_iff _ _).mp ex).resolve_left kp.ne'
    change e+1≤e at impossible
    omega
  have pn : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have kn : (k':ℚ)≠0 := by
    have h : k'≠0 := fun h => un (h ▸ dvd_zero _)
    exact_mod_cast h
  have red : cyclicSum k u v = (s':ℚ)/k' := by
    unfold cyclicSum
    rw [ek,es]
    push_cast
    field_simp [pn,kn]
  intro d
  rw [red,←Rat.divInt_eq_div] at d
  exact un (d.trans (Rat.den_dvd _ _))

/-- The diagonal and cyclic coordinates are taken primitive at p. -/
def PrimitiveAt (p : ℕ) (k u v : ℤ) : Prop :=
  ¬ ((p:ℤ)∣k ∧ (p:ℤ)∣u ∧ (p:ℤ)∣v)

private theorem cycle_units {p : ℕ} (hp : p.Prime) {k u v : ℤ}
    (prim : PrimitiveAt p k u v) (dk : (p:ℤ)∣k) (ds : (p:ℤ)∣sumCubes k u v) :
    (¬ (p:ℤ)∣u) ∧ (¬ (p:ℤ)∣v) := by
  have pr := Nat.prime_iff_prime_int.mp hp
  have acc : (p:ℤ)∣u^3+v^3 := by
    have e : u^3+v^3=sumCubes k u v-k^3 := by unfold sumCubes; ring
    rw [e]
    exact dvd_sub ds (dvd_pow dk (by decide))
  constructor
  · intro a
    have b : (p:ℤ)∣v^3 := by
      simpa only [add_sub_cancel_left] using dvd_sub acc (dvd_pow a (by decide : (3:ℕ)≠0))
    exact prim ⟨dk,a,pr.dvd_of_dvd_pow b⟩
  · intro b
    have a : (p:ℤ)∣u^3 := by
      simpa only [add_sub_cancel_right] using dvd_sub acc (dvd_pow b (by decide : (3:ℕ)≠0))
    exact prim ⟨dk,pr.dvd_of_dvd_pow a,b⟩

private theorem norm_unit_of_sum_dvd {p : ℕ} (hp : p.Prime) {u v : ℤ}
    (p3 : ¬ (p:ℤ)∣3) (hu : ¬ (p:ℤ)∣u) (hv : ¬ (p:ℤ)∣v)
    (d : (p:ℤ)∣u+v) : ¬ (p:ℤ)∣norm u v := by
  have pr := Nat.prime_iff_prime_int.mp hp
  intro h
  have eq : (3:ℤ)*u*v=(u+v)^2-norm u v := by unfold norm; ring
  have dd : (p:ℤ)∣3*u*v := by rw [eq]; exact dvd_sub (dvd_pow d (by decide)) h
  exact hv ((pr.dvd_or_dvd dd).resolve_left (fun h => (pr.dvd_or_dvd h).elim p3 hu))

private theorem sum_depth {p : ℕ} [Fact p.Prime] {k u v : ℤ}
    (kp : 0<k) (up : 0<u) (vp : 0<v) {r : ℕ}
    (nn : ¬ (p:ℤ)∣((parameter k u v).den:ℤ)) (dr : (p:ℤ)^r ∣ 3*k*u*v) :
    (p:ℤ)^r ∣ sumCubes k u v := by
  have pr := Nat.prime_iff_prime_int.mp (‹Fact p.Prime›.out)
  have d : (p:ℤ)^r ∣ ((parameter k u v).den:ℤ)*sumCubes k u v := by
    rw [relation kp up vp]
    exact dvd_mul_of_dvd_right dr _
  exact ((pr.coprime_iff_not_dvd.mpr nn).pow_left (m:=r)).dvd_of_dvd_mul_left d

/-- At three, an integral Hesse parameter forces the three-part of the
diagonal denominator to cancel in the cyclic sum. -/
theorem three_cancels {k u v : ℤ} (kp : 0<k) (up : 0<u) (vp : 0<v)
    (prim : PrimitiveAt 3 k u v)
    (nn : ¬ (3:ℤ)∣((parameter k u v).den:ℤ)) :
    ¬ (3:ℤ)∣((cyclicSum k u v).den:ℤ) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro pole
  have dk := pole.trans (den_dvd (k:=k) (u:=u) (v:=v))
  let e := padicValInt 3 k
  have ek : (3:ℤ)^e∣k := padicValInt_dvd _
  have ep : 1≤e := ((padicValInt_dvd_iff (p:=3) 1 k).mp (by norm_num; exact dk)).resolve_left kp.ne'
  have ds : (3:ℤ)^(e+1)∣sumCubes k u v := by
    apply sum_depth (p:=3) kp up vp nn
    rw [pow_succ]
    change (3:ℤ)^e*3 ∣ 3*k*u*v
    rw [mul_comm ((3:ℤ)^e) 3]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul_left 3 ek) _) _
  have k3 : (3:ℤ)^(e+1)∣k^3 := by
    exact (pow_dvd_pow _ (show e+1≤e*3 by omega)).trans
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd ek 3)
  have prod : (3:ℤ)^(e+1)∣(u+v)*norm u v := by
    simpa only [eq_sum,add_sub_cancel_left] using dvd_sub ds k3
  have ds1 : (3:ℤ)∣sumCubes k u v := (dvd_pow_self _ (by omega : e+1≠0)).trans ds
  obtain ⟨hu,hv⟩ := cycle_units Nat.prime_three prim dk ds1
  have d : (3:ℤ)∣u+v := by
    have dp := (dvd_pow_self (3:ℤ) (by omega : e+1≠0)).trans prod
    rcases Int.prime_three.dvd_or_dvd dp with d|d
    · exact d
    · have h : (3:ℤ)∣(u+v)^2 := by
        rw [show (u+v)^2=norm u v+3*u*v by unfold norm; ring]
        exact dvd_add d (dvd_mul_of_dvd_left (dvd_mul_right (3:ℤ) u) v)
      exact Int.prime_three.dvd_of_dvd_pow h
  have qeq : norm u v=(u+v)^2-3*u*v := by unfold norm; ring
  have q3 : (3:ℤ)∣norm u v := by
    rw [qeq]
    exact dvd_sub (dvd_pow d (by decide)) (dvd_mul_of_dvd_left (dvd_mul_right (3:ℤ) u) v)
  have q9 : ¬ (3:ℤ)^2∣norm u v := by
    intro h
    have t : (3:ℤ)^2∣3*(u*v) := by
      rw [show 3*(u*v)=(u+v)^2-norm u v by unfold norm; ring]
      exact dvd_sub (pow_dvd_pow_of_dvd d 2) h
    have uv : (3:ℤ)∣u*v := (mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)).mp (by simpa only [pow_two] using t)
    exact hv ((Int.prime_three.dvd_or_dvd uv).resolve_left hu)
  have qn : norm u v≠0 := fun z => q9 (z ▸ dvd_zero _)
  have qv : padicValInt 3 (norm u v)=1 := by
    have l := ((padicValInt_dvd_iff (p:=3) 1 _).mp (by norm_num; exact q3)).resolve_left qn
    have h : ¬ 2≤padicValInt 3 (norm u v) := fun j => q9 ((padicValInt_dvd_iff _ _).mpr (Or.inr j))
    omega
  have pv := ((padicValInt_dvd_iff (p:=3) _ _).mp prod).resolve_left
    (mul_ne_zero (add_pos up vp).ne' qn)
  rw [padicValInt.mul (add_pos up vp).ne' qn,qv] at pv
  exact (common_power_cancels Nat.prime_three kp ((padicValInt_dvd_iff _ _).mpr (Or.inr (by omega : e≤padicValInt 3 (u+v))))) pole

/-- A pole at an integral Hesse parameter forces split-prime norm
cancellation through the entire p-part of the primitive diagonal. -/
theorem pole_at_integral_parameter {p : ℕ} (hp : p.Prime) {k u v : ℤ}
    (kp : 0<k) (up : 0<u) (vp : 0<v) (prim : PrimitiveAt p k u v)
    (pole : (p:ℤ)∣((cyclicSum k u v).den:ℤ))
    (nn : ¬ (p:ℤ)∣((parameter k u v).den:ℤ)) :
    p%3=1 ∧ (¬ (p:ℤ)∣u) ∧ (¬ (p:ℤ)∣v) ∧ (¬ (p:ℤ)∣u+v) ∧
      (p:ℤ)^padicValInt p k ∣ norm u v := by
  let : Fact p.Prime := ⟨hp⟩
  have p3 : p≠3 := by rintro rfl; exact (three_cancels kp up vp prim nn) pole
  have p3z : ¬ (p:ℤ)∣3 := fun d => p3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast d))
  have pr := Nat.prime_iff_prime_int.mp hp
  have dk := pole.trans (den_dvd (k:=k) (u:=u) (v:=v))
  let e := padicValInt p k
  have ek : (p:ℤ)^e∣k := padicValInt_dvd _
  have ep : 0<e := by
    have d := ((padicValInt_dvd_iff (p:=p) 1 k).mp (by simpa only [pow_one] using dk)).resolve_left kp.ne'
    omega
  have ds : (p:ℤ)^e∣sumCubes k u v :=
    sum_depth kp up vp nn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ek _) _) _)
  have ds1 : (p:ℤ)∣sumCubes k u v := (dvd_pow_self _ ep.ne').trans ds
  obtain ⟨hu,hv⟩ := cycle_units hp prim dk ds1
  have product : (p:ℤ)^e∣(u+v)*norm u v := by
    have h := dvd_sub ds (ek.trans (dvd_pow_self k (by decide : (3:ℕ)≠0)))
    simpa only [eq_sum,add_sub_cancel_left] using h
  have sumUnit : ¬ (p:ℤ)∣u+v := by
    intro d
    exact (common_power_cancels hp kp
      (((pr.coprime_iff_not_dvd.mpr (norm_unit_of_sum_dvd hp p3z hu hv d)).pow_left (m:=e)).dvd_of_dvd_mul_right product)) pole
  have qd := ((pr.coprime_iff_not_dvd.mpr sumUnit).pow_left (m:=e)).dvd_of_dvd_mul_left product
  have q1 : (p:ℤ)∣norm u v := (dvd_pow_self _ ep.ne').trans qd
  have nonsplit : p%3≠2 := by
    intro inert
    have cube : (p:ℤ)∣u^3-(-v)^3 := by
      rw [show u^3-(-v)^3=(u+v)*norm u v by unfold norm; ring]
      exact dvd_mul_of_dvd_right q1 _
    have non : ¬ (p:ℤ)∣-v := by simpa only [dvd_neg] using hv
    have sum := RationalGapDenominator.root_congr hp inert non cube
    exact sumUnit (by simpa only [sub_neg_eq_add] using sum)
  have mod0 : p%3≠0 := fun h => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  exact ⟨by omega,hu,hv,sumUnit,qd⟩

/-- The full pole depth equals the norm depth at a common bad prime. -/
theorem joint_pole_levels {p : ℕ} (hp : p.Prime) {k u v : ℤ}
    (kp : 0<k) (up : 0<u) (vp : 0<v) (prim : PrimitiveAt p k u v)
    (pole : (p:ℤ)∣((cyclicSum k u v).den:ℤ))
    (bad : (p:ℤ)∣badFactor (parameter k u v)) :
    p%3=1 ∧ padicValInt p ((cyclicSum k u v).den:ℤ)=padicValInt p k ∧
      padicValInt p (norm u v)=padicValInt p k := by
  let : Fact p.Prime := ⟨hp⟩
  let t := parameter k u v
  let w := cyclicSum k u v
  let e := padicValInt p k
  obtain ⟨mn,nn⟩ := bad_units hp bad
  obtain ⟨hs,hu,hv,hsum,hq⟩ := pole_at_integral_parameter hp kp up vp prim pole nn
  have dk := pole.trans (den_dvd (k:=k) (u:=u) (v:=v))
  have ep : 1≤e := ((padicValInt_dvd_iff (p:=p) 1 k).mp
    (by simpa only [pow_one] using dk)).resolve_left kp.ne'
  have p3 : ¬ (p:ℤ)∣3 := by
    intro d
    have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast d)
    subst p
    norm_num at hs
  have sn : sumCubes k u v≠0 := by unfold sumCubes; positivity
  have n0 : (t.den:ℤ)≠0 := by exact_mod_cast t.den_ne_zero
  have m0 : t.num≠0 := fun h => mn (h ▸ dvd_zero _)
  have vn (x : ℤ) (hx : ¬ (p:ℤ)∣x) : padicValInt p x = 0 := padicValInt.eq_zero_of_not_dvd hx
  have vs := congrArg (padicValInt p) (relation kp up vp)
  change padicValInt p ((t.den:ℤ)*sumCubes k u v)=padicValInt p (t.num*(3*k*u*v)) at vs
  rw [padicValInt.mul n0 sn,padicValInt.mul m0 (by positivity : 3*k*u*v≠0),
    padicValInt.mul (by positivity : 3*k*u≠0) vp.ne',
    padicValInt.mul (by positivity : 3*k≠0) up.ne',
    padicValInt.mul (by decide : (3:ℤ)≠0) kp.ne',vn _ nn,vn _ mn,vn _ p3,vn _ hu,vn _ hv] at vs
  have vS : padicValInt p (sumCubes k u v)=e := by simpa only [zero_add,add_zero] using vs
  have vsum := congrArg (padicValInt p) (sum_relation (u:=u) (v:=v) kp)
  change padicValInt p (w.num*k)=padicValInt p ((w.den:ℤ)*(u+v)) at vsum
  have wn : ¬ (p:ℤ)∣w.num := fun d => prime_not_both hp w d pole
  have w0 : w.num≠0 := fun h => wn (h ▸ dvd_zero _)
  have d0 : (w.den:ℤ)≠0 := by exact_mod_cast w.den_ne_zero
  rw [padicValInt.mul w0 kp.ne',padicValInt.mul d0 (add_pos up vp).ne',
    vn _ wn,vn _ hsum,zero_add,add_zero] at vsum
  have qp : 0<norm u v := by
    unfold norm
    nlinarith only [sq_nonneg (u-v),mul_pos up vp]
  refine ⟨hs,vsum.symm,le_antisymm ?_ (((padicValInt_dvd_iff _ _).mp hq).resolve_left qp.ne')⟩
  by_contra! h
  have qd : (p:ℤ)^(e+1)∣norm u v := (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
  have kd : (p:ℤ)^(e+1)∣k^3 :=
    (pow_dvd_pow _ (show e+1≤e*3 by omega)).trans
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd (padicValInt_dvd (p:=p) k) 3)
  have dd : (p:ℤ)^(e+1)∣sumCubes k u v := by
    rw [eq_sum]
    exact dvd_add kd (dvd_mul_of_dvd_right qd _)
  have impossible := ((padicValInt_dvd_iff _ _).mp dd).resolve_left sn
  omega

#print axioms bad_units
#print axioms three_cancels
#print axioms pole_at_integral_parameter
#print axioms joint_pole_levels

end OMA.SemiMagicCubes.WholeSquareHesseDenominator
