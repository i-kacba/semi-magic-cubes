import ThreeRootPrimePower
import OneGapDenominator
import BoundedGapDenominators
import ThirdRowDenominator

/-! A single rational row with fixed cube gaps and at most two split denominator primes. -/

namespace OMA.SemiMagicCubes.RowTwoSplitBound

open OneGapDenominator BoundedGapDenominators

/-- A cube of a denominator factor divides the root sum or one of the three differences. -/
def Mark (P a b c : ℕ) : Prop :=
  P^3 ∣ a+b+c ∨ ∃ d ∈ [b-a,c-b,c-a], P^3 ∣ d

private theorem cast_gap {p x y : ℕ} (xy : x ≤ y) (d : (p:ℤ) ∣ (x:ℤ)-y) :
    p ∣ y-x := by
  apply Int.natCast_dvd_natCast.mp
  rw [Int.natCast_sub xy, ←neg_sub (x:ℤ) y, dvd_neg]
  exact d

private theorem marked {P w a b c : ℕ} (sp : SplitPower P) (pw : P ∣ w)
    (ab : a < b) (bc : b < c)
    (units : ∀ q : ℕ, q.Prime → q ∣ w → ¬ (q:ℤ) ∣ a ∧ ¬ (q:ℤ) ∣ b)
    (hab : (w:ℤ)^3 ∣ (a:ℤ)^3-(b:ℤ)^3) (hac : (w:ℤ)^3 ∣ (a:ℤ)^3-(c:ℤ)^3) :
    Mark P a b c := by
  rcases sp with rfl | ⟨p,e,hp,hsp,he,rfl⟩
  · exact Or.inl (by simp)
  have pd : p ∣ w := (dvd_pow_self p (by omega : e ≠ 0)).trans pw
  have div : ((p:ℤ)^e)^3 ∣ (w:ℤ)^3 := by
    exact_mod_cast (pow_dvd_pow_of_dvd pw 3)
  have fl := ThreeRootPrimePower.difference_or_sum (k := e*3) hp (by omega)
    (units p hp pd).1 (units p hp pd).2 (by rw [pow_mul]; exact div.trans hab)
    (by rw [pow_mul]; exact div.trans hac)
  rw [pow_mul] at fl
  rcases fl with h | h | h | h
  · exact Or.inr ⟨b-a,by simp,cast_gap ab.le (by exact_mod_cast h)⟩
  · exact Or.inr ⟨c-a,by simp,cast_gap (ab.trans bc).le (by exact_mod_cast h)⟩
  · exact Or.inr ⟨c-b,by simp,cast_gap bc.le (by exact_mod_cast h)⟩
  · exact Or.inl (by exact_mod_cast h)

private theorem all_differences {I a b c w : ℕ} (iw : I ∣ w) (ns : ∀ p : ℕ, p.Prime → p ∣ I → p%3 ≠ 1)
    (units : ∀ q : ℕ, q.Prime → q ∣ w → ¬ (q:ℤ) ∣ a ∧ ¬ (q:ℤ) ∣ b ∧ ¬ (q:ℤ) ∣ c)
    (ab : a < b) (bc : b < c)
    (hab : (w:ℤ)^3 ∣ (a:ℤ)^3-(b:ℤ)^3) (hac : (w:ℤ)^3 ∣ (a:ℤ)^3-(c:ℤ)^3) :
    ∀ d ∈ [b-a,c-b,c-a], I^3 ∣ cN I*d := by
  obtain ⟨ck,_,cls⟩ := cN_spec I
  have div : (I:ℤ)^3 ∣ (w:ℤ)^3 := by exact_mod_cast (pow_dvd_pow_of_dvd iw 3)
  have pair {x y : ℕ} (xy : x ≤ y) (h : (w:ℤ)^3 ∣ (x:ℤ)^3-(y:ℤ)^3)
      (unit : ∀ q : ℕ, q.Prime → q ∣ w → ¬ (q:ℤ) ∣ x ∧ ¬ (q:ℤ) ∣ y) :
      I^3 ∣ cN I*(y-x) := by
    have d := inert_dvd ns (fun q hp hq => unit q hp (hq.trans iw)) (div.trans h)
      (by exact_mod_cast ck : (cN I:ℤ)*((I^3/cN I:ℕ):ℤ)=(I:ℤ)^3) cls
    exact ck ▸ Nat.mul_dvd_mul_left (cN I) (cast_gap xy d)
  intro d hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact pair ab.le hab (fun q h d => ⟨(units q h d).1,(units q h d).2.1⟩)
  · apply pair bc.le
    · rw [show (b:ℤ)^3-c^3 = ((a:ℤ)^3-c^3)-((a:ℤ)^3-b^3) by ring]
      exact dvd_sub hac hab
    · exact fun q h d => (units q h d).2
  · exact pair (ab.trans bc).le hac (fun q h d => ⟨(units q h d).1,(units q h d).2.2⟩)

/-- The two split powers and the entire non-split part are captured by a product
of two linear forms. One of the forms is always a root difference. -/
private theorem two_marks {I A B a b c : ℕ} (ia : I.Coprime A) (ib : I.Coprime B) (abp : A.Coprime B)
    (ab : a<b) (bc : b<c) (ma : Mark A a b c) (mb : Mark B a b c)
    (diff : ∀ d ∈ [b-a,c-b,c-a], I^3 ∣ cN I*d) :
    ∃ d n : ℕ, 0<d ∧ d≤c-a ∧ 0<n ∧ n≤a+b+c ∧ (I*A*B)^3 ∣ cN I*d*n := by
  let D := [b-a,c-b,c-a]
  let S := a+b+c
  have props (d : ℕ) (hd : d ∈ D) : 0<d ∧ d≤c-a ∧ d≤S := by
    simp only [D,List.mem_cons,List.not_mem_nil,or_false] at hd
    dsimp [S]; rcases hd with rfl | rfl | rfl <;> omega
  have choose : ∃ d ∈ D, ∃ n : ℕ, 0<n ∧ n≤S ∧ A^3 ∣ d*n ∧ B^3 ∣ d*n := by
    rcases ma with sa | ⟨x,hx,ax⟩ <;> rcases mb with sb | ⟨y,hy,by'⟩
    · exact ⟨b-a,by simp [D],S,by dsimp [S]; omega,le_rfl,dvd_mul_of_dvd_right sa _,dvd_mul_of_dvd_right sb _⟩
    · exact ⟨y,hy,S,by dsimp [S]; omega,le_rfl,dvd_mul_of_dvd_right sa _,dvd_mul_of_dvd_left by' _⟩
    · exact ⟨x,hx,S,by dsimp [S]; omega,le_rfl,dvd_mul_of_dvd_left ax _,dvd_mul_of_dvd_right sb _⟩
    · exact ⟨x,hx,y,(props y hy).1,(props y hy).2.2,dvd_mul_of_dvd_left ax _,dvd_mul_of_dvd_right by' _⟩
  obtain ⟨d,hd,n,hn,ns,da,db⟩ := choose
  refine ⟨d,n,(props d hd).1,(props d hd).2.1,hn,ns,?_⟩
  have cop₁ : (I^3).Coprime (A^3) := (ia.pow_left _).pow_right _
  have cop₂ : (I^3*A^3).Coprime (B^3) := Nat.coprime_mul_iff_left.mpr
    ⟨(ib.pow_left _).pow_right _,(abp.pow_left _).pow_right _⟩
  rw [mul_pow,mul_pow]
  apply cop₂.mul_dvd_of_dvd_of_dvd
  · apply cop₁.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left (diff d hd) _)
    rw [mul_assoc]; exact dvd_mul_of_dvd_right da _
  · rw [mul_assoc]; exact dvd_mul_of_dvd_right db _

/-- The area of the two linear forms is bounded independently of the size of the first root. -/
theorem difference_times_sum {a b c w K V : ℕ} (ab : a≤b) (bc : b≤c)
    (hc : c^3=a^3+K*w^3) (hV : K≤V^3) :
    (c-a)*(a+b+c) ≤ 2*V^2*w^2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (ab.trans bc)
  simp only [Nat.add_sub_cancel_left]
  have e : (j*(2*a+j))^3 ≤ (K*w^3)^2 := by
    have hj : K*w^3 = j*(3*a^2+3*a*j+j^2) := by nlinarith only [hc]
    rw [hj]
    have ident : (j*(3*a^2+3*a*j+j^2))^2 = (j*(2*a+j))^3 + j^2*a^2*(9*a^2+10*a*j+3*j^2) := by ring
    omega
  have small : j*(2*a+j) ≤ (V*w)^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      _ ≤ _ := e
      _ ≤ (V^3*w^3)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hV) 2
      _ = _ := by ring
  calc
    _ ≤ j*(2*(2*a+j)) := Nat.mul_le_mul_left j (by omega)
    _ = 2*(j*(2*a+j)) := by ring
    _ ≤ 2*(V*w)^2 := Nat.mul_le_mul_left _ small
    _ = _ := by ring

/-- Local divisibility of the four linear forms for a primitive row. -/
theorem row_marks {w I a b c H K : ℕ} (iw : I∣w) (ns : ∀ p : ℕ, p.Prime → p∣I → p%3≠1)
    (cop : a.Coprime w) (ab : a<b) (bc : b<c) (hb : b^3=a^3+H*w^3) (hc : c^3=a^3+K*w^3) :
    (∀ P : ℕ, SplitPower P → P∣w → Mark P a b c) ∧ (∀ d ∈ [b-a,c-b,c-a], I^3 ∣ cN I*d) := by
  have units (p : ℕ) (hp : p.Prime) (pw : p∣w) :
      ¬ (p:ℤ) ∣ a ∧ ¬ (p:ℤ) ∣ b ∧ ¬ (p:ℤ) ∣ c := by
    have ua : ¬ p∣a := by
      intro pa
      have := Nat.dvd_gcd pa pw
      rw [cop.gcd_eq_one] at this
      exact hp.not_dvd_one this
    have uz {z G : ℕ} (hz : z^3=a^3+G*w^3) : ¬ (p:ℤ) ∣ z := by
      intro h
      have pn : p ∣ z := by exact_mod_cast h
      have dz := pn.trans (dvd_pow_self z (by decide : 3≠0))
      rw [hz] at dz
      have gap := dvd_mul_of_dvd_right (pw.trans (dvd_pow_self w (by decide : 3≠0))) G
      exact ua (hp.dvd_of_dvd_pow ((Nat.dvd_add_left gap).mp dz))
    exact ⟨fun h => ua (by exact_mod_cast h),uz hb,uz hc⟩
  have diff {z G : ℕ} (hz : z^3=a^3+G*w^3) : (w:ℤ)^3 ∣ (a:ℤ)^3-(z:ℤ)^3 := by
    refine ⟨-(G:ℤ),?_⟩
    have ez : (z:ℤ)^3=(a:ℤ)^3+(G:ℤ)*w^3 := by exact_mod_cast hz
    rw [ez]; ring
  exact ⟨fun _ sp pd => marked sp pd ab bc
    (fun p hp pw => ⟨(units p hp pw).1,(units p hp pw).2.1⟩) (diff hb) (diff hc),
    all_differences iw ns units ab bc (diff hb) (diff hc)⟩

/-- Uniform two-split bound for one primitive row at arbitrary fixed integer cube gaps. -/
theorem two_split_bound {w I A B a b c H K V : ℕ} (hw : 0<w) (den : w=I*A*B)
    (ia : I.Coprime A) (ib : I.Coprime B) (abp : A.Coprime B)
    (ns : ∀ p : ℕ, p.Prime → p ∣ I → p%3≠1) (spA : SplitPower A) (spB : SplitPower B)
    (cop : a.Coprime w) (ab : a<b) (bc : b<c)
    (hb : b^3=a^3+H*w^3) (hc : c^3=a^3+K*w^3) (hV : K≤V^3) : w ≤ 2*cN I*V^2 := by
  obtain ⟨mark,di⟩ := row_marks (show I∣w by rw [den]; exact (dvd_mul_right I A).trans (dvd_mul_right _ _))
    ns cop ab bc hb hc
  obtain ⟨d,n,dp,dl,np,nl,dvd⟩ := two_marks ia ib abp ab bc
    (mark A spA (by rw [den]; exact (dvd_mul_left ..).trans (dvd_mul_right _ B)))
    (mark B spB (by rw [den]; exact dvd_mul_left ..)) di
  have pos : 0 < cN I := by unfold cN; split <;> decide
  rw [←den] at dvd
  have bound := Nat.le_of_dvd (by positivity : 0<cN I*d*n) dvd
  have dn := (Nat.mul_le_mul dl nl).trans (difference_times_sum ab.le bc.le hc hV)
  apply Nat.le_of_mul_le_mul_right (c := w^2) _ (by positivity)
  calc
    w*w^2 = w^3 := by ring
    _ ≤ cN I*d*n := bound
    _ = cN I*(d*n) := by ring
    _ ≤ cN I*(2*V^2*w^2) := Nat.mul_le_mul_left _ dn
    _ = _ := by ring

/-- If all split prime divisors of w lie in {p,q}, the exponent of each
and the entire non-split part are unrestricted. -/
theorem supported_bound {w a b c H K V p q : ℕ} (hw : 0<w)
    (hp : p.Prime) (hq : q.Prime) (sp : p%3=1) (sq : q%3=1) (pq : p≠q)
    (support : ∀ r : ℕ, r.Prime → r∣w → r%3=1 → r=p ∨ r=q)
    (cop : a.Coprime w) (ab : a<b) (bc : b<c)
    (hb : b^3=a^3+H*w^3) (hc : c^3=a^3+K*w^3) (hV : K≤V^3) :
    w ≤ 6*V^2 ∧ (¬ 3∣w → w ≤ 2*V^2) := by
  let J := ordCompl[p] w
  let I := ordCompl[q] J
  let A := p^(w.factorization p)
  let B := q^(J.factorization q)
  have jw : J∣w := Nat.ordCompl_dvd w p
  have ij : I∣J := Nat.ordCompl_dvd J q
  have jp : 0<J := Nat.ordCompl_pos p hw.ne'
  have den : w=I*A*B := by
    have e₁ : A*J=w := Nat.ordProj_mul_ordCompl_eq_self w p
    have e₂ : B*I=J := Nat.ordProj_mul_ordCompl_eq_self J q
    rw [←e₁,←e₂]; ring
  have ia : I.Coprime A :=
    (((Nat.coprime_ordCompl (n := w) hp hw.ne').coprime_dvd_right ij).symm).pow_right _
  have ib : I.Coprime B := (Nat.coprime_ordCompl (n := J) hq jp.ne').symm.pow_right _
  have abp : A.Coprime B := (((Nat.coprime_primes hp hq).mpr pq).pow_left _).pow_right _
  have ns (r : ℕ) (hr : r.Prime) (ri : r∣I) : r%3≠1 := by
    intro split
    rcases support r hr ((ri.trans ij).trans jw) split with rfl | rfl
    · exact Nat.not_dvd_ordCompl hp hw.ne' (ri.trans ij)
    · exact Nat.not_dvd_ordCompl hq jp.ne' ri
  have power {r : ℕ} (pr : r.Prime) (hs : r%3=1) (e : ℕ) : SplitPower (r^e) := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact Or.inl (pow_zero _)
    · exact Or.inr ⟨r,e,pr,hs,he,rfl⟩
  have bound := two_split_bound hw den ia ib abp ns (power hp sp _) (power hq sq _) cop ab bc hb hc hV
  constructor
  · have le := (cN_spec I).2.1
    calc
      _ ≤ _ := bound
      _ ≤ 6*V^2 := Nat.mul_le_mul_right _ (by omega)
  · intro hn
    have nI : ¬3∣I := fun d => hn ((d.trans ij).trans jw)
    have one : cN I=1 := if_neg (fun eq => nI (Nat.dvd_of_mod_eq_zero eq))
    simpa [one] using bound

/-- On the fixed pair of rows, every denominator supported on two split primes
is within an explicit finite interval. -/
theorem compatible_bound {T : ℚ} (h : ThirdRowDenominator.Compatible T) {w p q : ℕ}
    (hd : T.den=133*w^3) (hp : p.Prime) (hq : q.Prime) (sp : p%3=1) (sq : q%3=1) (pq : p≠q)
    (support : ∀ r : ℕ, r.Prime → r∣w → r%3=1 → r=p ∨ r=q) :
    w ≤ 254616 ∧ (¬3∣w → w ≤ 84872) := by
  obtain ⟨_,a,b,c,u,hu,ha,du,hb,hc⟩ := ThirdRowDenominator.compatible_iff.mp h
  have uw : u=w := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (by omega)
  subst u
  have wd : w∣T.den := by rw [hd]; exact dvd_mul_of_dvd_right (dvd_pow_self w (by decide : 3≠0)) _
  have cop : a.Coprime w := (Nat.coprime_pow_left_iff (by decide : 0<3) a w).mp
    (ha ▸ T.reduced.coprime_dvd_right wd)
  have wp : 0<w^3 := by positivity
  have ab : a<b := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (by omega)
  have bc : b<c := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp (by omega)
  exact supported_bound hu hp hq sp sq pq support cop ab bc hb hc (by decide : 8727992 ≤ 206^3)

#print axioms row_marks
#print axioms supported_bound
#print axioms compatible_bound
#print axioms difference_times_sum
#print axioms two_split_bound

end OMA.SemiMagicCubes.RowTwoSplitBound
