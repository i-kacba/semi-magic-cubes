import OneGapDenominator
import ThreeRootPrimePower
import ThirdColumnCompletion

/-! A primitivity bound when the denominator has one split prime. -/

namespace OMA.SemiMagicCubes.ThirdRowOneSplit

open OneGapDenominator

private theorem units {a z w G q : ℕ} (cop : a.Coprime w) (eq : z^3=a^3+G*w^3)
    (hq : q.Prime) (qw : q ∣ w) : ¬ (q : ℤ) ∣ a ∧ ¬ (q : ℤ) ∣ z := by
  have ua : ¬ q ∣ a := by
    intro qa
    have d := Nat.dvd_gcd qa qw
    rw [cop.gcd_eq_one] at d
    exact hq.not_dvd_one d
  have gap : q ∣ G*w^3 := dvd_mul_of_dvd_right (qw.trans (dvd_pow_self _ (by decide : 3≠0))) _
  constructor
  · exact fun h => ua (by exact_mod_cast h)
  · intro h
    have dz : q ∣ z := by exact_mod_cast h
    have d := dz.trans (dvd_pow_self z (by decide : 3≠0))
    rw [eq] at d
    exact ua (hq.dvd_of_dvd_pow ((Nat.dvd_add_left gap).mp d))

/-- The non-split part fixes the step of the first numerator difference.
The certificate uses the existing one-gap square-root routine with denominator I. -/
theorem inert_gap {I P a b : ℕ} (hI : 0<I) (hP : 0<P) (ha : 0<a)
    (ns : ∀ q, q.Prime → q∣I → q%3≠1) (cop : a.Coprime (I*P))
    (hb : b^3=a^3+152551*(I*P)^3) :
    let K := I^3/cN I
    a^2 ≤ 152551*P^3 ∧ I^2 < 162*P ∧
    ∃ k : ℕ, 0<K*k ∧ K*k<54*(I*P) ∧ step (152551*P^3) I K k=some (a,I) := by
  let K := I^3/cN I
  change _ ∧ _ ∧ ∃ k : ℕ, 0<K*k ∧ K*k<_ ∧ _=_
  have hiw : I ∣ I*P := dvd_mul_right I P
  have ab : a<b := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (by
    rw [hb]
    exact Nat.lt_add_of_pos_right (by positivity))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ab.le
  have dp : 0<d := by omega
  have db := ThirdColumn.cube_lt_of_pair ha dp hb
  have small : d<54*(I*P) := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (by
    rw [mul_pow 54]; omega)
  obtain ⟨ck,c3,cls⟩ := cN_spec I
  change cN I*K=I^3 at ck
  have dv : K ∣ d := by
    have u (q : ℕ) (hq : q.Prime) (qd : q∣I) := units cop hb hq (qd.trans hiw)
    have diff : (I : ℤ)^3 ∣ ((a+d : ℕ) : ℤ)^3-(a:ℤ)^3 := by
      refine ⟨152551*(P:ℤ)^3,?_⟩
      have e : ((a+d : ℕ) : ℤ)^3=(a:ℤ)^3+152551*((I:ℤ)*P)^3 := by exact_mod_cast hb
      rw [e]; ring
    have factor : (cN I : ℤ)*(K : ℤ)=(I : ℤ)^3 := by exact_mod_cast ck
    have e := inert_dvd ns (fun q hp hq => (u q hp hq).symm) diff factor cls
    push_cast at e
    apply Int.natCast_dvd_natCast.mp
    simpa using e
  have id : I^3 ≤ 3*d := by
    rw [← ck]
    exact Nat.mul_le_mul c3 (Nat.le_of_dvd dp dv)
  have f : 152551*(I*P)^3=d*(3*a^2+3*a*d+d^2) := by nlinarith only [hb]
  have aa : a^2≤152551*P^3 := by
    apply Nat.le_of_mul_le_mul_left (c:=I^3) _ (by positivity)
    calc
      I^3*a^2 ≤ (3*d)*a^2 := Nat.mul_le_mul_right _ id
      _ = d*(3*a^2) := by ring
      _ ≤ d*(3*a^2+3*a*d+d^2) := Nat.mul_le_mul_left _ (by omega)
      _ = I^3*(152551*P^3) := by rw [← f]; ring
  have ii : I^2 < 162*P := by
    apply Nat.lt_of_mul_lt_mul_left (a:=I)
    calc
      I*I^2 = I^3 := by ring
      _ ≤ 3*d := id
      _ < 3*(54*(I*P)) := by omega
      _ = I*(162*P) := by ring
  refine ⟨aa,ii,?_⟩
  obtain ⟨k,hk⟩ := dv
  refine ⟨k,hk ▸ dp,hk ▸ small,?_⟩
  apply step_eq (hk ▸ dp) (N:=3*a^2+3*a*d+d^2) _ ha _ (cop.coprime_dvd_right hiw).gcd_eq_one
  · rw [← hk,← f]; ring
  · rw [← hk]

private theorem split_sum {p e I a b c : ℕ} (hp : p.Prime) (sp : p%3=1) (he : 0<e)
    (hI : 0<I) (ha : 0<a) (cop : a.Coprime (I*p^e))
    (hb : b^3=a^3+152551*(I*p^e)^3) (hc : c^3=a^3+8727992*(I*p^e)^3) :
    (p^e)^3 ≤ a+b+c := by
  have uw := units cop hb hp ((dvd_pow_self p he.ne').trans (dvd_mul_left ..))
  have wp : 0<(I*p^e)^3 := by have := hp.pos; positivity
  have ab := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (show a^3<b^3 by omega)
  have bc := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (show b^3<c^3 by omega)
  have diff {z G : ℕ} (h : z^3=a^3+G*(I*p^e)^3) :
      (p : ℤ)^(e*3) ∣ (a:ℤ)^3-(z:ℤ)^3 := by
    refine ⟨-((G : ℤ)*I^3),?_⟩
    have ez : (z:ℤ)^3=(a:ℤ)^3+(G:ℤ)*((I:ℤ)*p^e)^3 := by exact_mod_cast h
    rw [ez,pow_mul]; ring
  have h := ThreeRootPrimePower.power_le_sum hp (by omega) uw.1 uw.2
    (by exact_mod_cast ha) (by exact_mod_cast ab) (by exact_mod_cast bc) (diff hb) (diff hc)
  rw [pow_mul] at h
  exact_mod_cast h

/-- Uniform height bounds before any denominator or numerator search. -/
theorem size_bounds {p e I a b c : ℕ} (hp : p.Prime) (sp : p%3=1) (he : 0<e)
    (hI : 0<I) (ha : 0<a) (ns : ∀ q, q.Prime → q∣I → q%3≠1) (cop : a.Coprime (I*p^e))
    (hb : b^3=a^3+152551*(I*p^e)^3) (hc : c^3=a^3+8727992*(I*p^e)^3) :
    (p^e)^3 ≤ 24648318 ∧ p^e≤291 ∧ I≤217 ∧ I*p^e≤63147 := by
  let P := p^e
  have ppos : 0<P := pow_pos hp.pos _
  have ⟨aa,ii,_⟩ := inert_gap hI ppos ha ns cop hb
  have s := split_sum hp sp he hI ha cop hb hc
  change P^3≤a+b+c at s
  change a^2≤152551*P^3 at aa
  change I^2<162*P at ii
  have inc {z G t : ℕ} (h : z^3=a^3+G*(I*P)^3) (lim : G≤t^3) (tp : 0<t) :
      z<a+t*(I*P) := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp
    have hg := Nat.mul_le_mul_right ((I*P)^3) lim
    have addpos : 0 < 3 * a^2 * (t*(I*P)) + 3*a*(t*(I*P))^2 := by positivity
    nlinarith only [h,hg,addpos]
  have bs := inc hb (by decide : 152551≤54^3) (by decide)
  have cs := inc hc (by decide : 8727992≤206^3) (by decide)
  have ss := Nat.pow_le_pow_left (show P^3≤3*a+260*(I*P) by omega) 2
  have sq : (3*a+260*(I*P))^2 ≤ 18*a^2+135200*(I*P)^2 := by
    have eq := sq_nonneg (3*(a:ℤ)-260*(I*P))
    zify
    nlinarith only [eq]
  have bb := Nat.mul_le_mul_right (P^2) ii.le
  have bound : P^3≤24648318 := by
    apply Nat.le_of_mul_le_mul_left (c:=P^3) _ (by positivity)
    calc
      P^3*P^3 = (P^3)^2 := by ring
      _ ≤ (3*a+260*(I*P))^2 := ss
      _ ≤ 18*a^2+135200*(I*P)^2 := sq
      _ ≤ 18*(152551*P^3)+135200*(162*P)*P^2 := by
        rw [mul_pow]
        nlinarith only [aa,bb]
      _ = P^3*24648318 := by ring
  have pl : P≤291 := by
    by_contra! g
    have := Nat.pow_le_pow_left (show 292≤P by omega) 3
    omega
  have il : I≤217 := by
    by_contra! g
    have := Nat.pow_le_pow_left (show 218≤I by omega) 2
    omega
  exact ⟨bound,pl,il,Nat.mul_le_mul il pl⟩

#print axioms inert_gap
#print axioms size_bounds

end OMA.SemiMagicCubes.ThirdRowOneSplit
