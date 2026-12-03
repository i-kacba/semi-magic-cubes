import RowDifferenceLabelHeightNorm
import RowSlopeSquare
import OneGapSiegel

/-! The three reduced parts of a rational root-step slope at fixed integral cube gaps. -/

namespace OMA.SemiMagicCubes.SlopeIntegralParts

open RowLabelDenominators RowSlopeSquare

/-- Clear the common reduced denominator of the three roots, retaining the slope. -/
theorem clear_roots {H K : ℕ} {q x d : ℚ} (hq : 0 < q) (hq1 : q < 1)
    (hx : 0 < x) (hd : 0 < d) (hb : (x+q*d)^3=x^3+H) (hc : (x+d)^3=x^3+K) :
    ∃ r : Row, r.H=H ∧ r.K=K ∧ (r.a:ℚ)=x*r.w ∧
      (r.b:ℚ)=(x+q*d)*r.w ∧ (r.c:ℚ)=(x+d)*r.w := by
  let w := x.den
  have wp : 0 < (w:ℚ) := by exact_mod_cast x.den_pos
  have num (v : ℚ) (pv : 0 < v) (hv : v.den=w) : (v.num.natAbs:ℚ)=v*w := by
    have e := congrArg (fun z : ℤ => (z:ℚ)) (Int.natAbs_of_nonneg (Rat.num_pos.mpr pv).le)
    simpa only [Int.cast_natCast, ←hv, Rat.mul_den_eq_num] using e
  have xy : x < x+q*d := lt_add_of_pos_right _ (mul_pos hq hd)
  have yz : x+q*d < x+d := by linarith only [mul_lt_mul_of_pos_right hq1 hd]
  have coords {v : ℚ} {g : ℕ} (pv : 0 < v) (eq : v^3=x^3+g) : (v.num.natAbs:ℚ)=v*w := by
    apply num v pv
    exact (OneGapSiegel.common_den (H:=(g:ℤ)) (by push_cast; linarith only [eq])).1
  have a := num x hx rfl
  have b := coords (hx.trans xy) hb
  have c := coords (hx.trans (xy.trans yz)) hc
  have gap {v : ℚ} {g : ℕ} (eq : v^3=x^3+g) (coef : (v.num.natAbs:ℚ)=v*w) :
      v.num.natAbs^3=x.num.natAbs^3+g*w^3 := by
    exact_mod_cast (show (v.num.natAbs:ℚ)^3=x.num.natAbs^3+(g:ℚ)*(w:ℚ)^3 by
      rw [a,coef,mul_pow,mul_pow,eq]; ring)
  let r : Row := ⟨x.num.natAbs,(x+q*d).num.natAbs,(x+d).num.natAbs,w,H,K,
    Int.natAbs_pos.mpr (Rat.num_pos.mpr hx).ne',
    by exact_mod_cast (show (x.num.natAbs:ℚ)<(x+q*d).num.natAbs by rw [a,b]; gcongr),
    by exact_mod_cast (show ((x+q*d).num.natAbs:ℚ)<(x+d).num.natAbs by rw [b,c]; gcongr),
    x.den_pos,x.reduced,gap hb b,gap hc c⟩
  exact ⟨r,rfl,rfl,a,b,c⟩

theorem reduced_of_ratio (r : Row) {q : ℚ}
    (ratio : q*((r.c:ℚ)-r.a)=(r.b:ℚ)-r.a) :
    q.num.natAbs=r.differences.q ∧ q.den=r.differences.v := by
  let s := r.differences
  have b' : (r.b:ℚ)=r.a+(s.q:ℚ)*s.h := by exact_mod_cast s.b_eq
  have c' : (r.c:ℚ)=r.a+(s.v:ℚ)*s.h := by exact_mod_cast s.c_eq_a
  have nz : (s.h:ℚ)≠0 := by exact_mod_cast s.hp.ne'
  have eq : q=(s.q:ℚ)/s.v := by
    apply (eq_div_iff (by exact_mod_cast s.vp.ne')).mpr
    apply mul_right_cancel₀ nz
    linear_combination b'-q*c'+ratio
  have cp : s.q.Coprime s.v := by simpa [Row.Differences.v] using s.cop
  have cop : Nat.Coprime (s.q:ℤ).natAbs (s.v:ℤ).natAbs := by simpa using cp
  have pos : (0:ℤ)<s.v := by exact_mod_cast s.vp
  have num := Rat.num_div_eq_of_coprime pos cop
  have den := Rat.den_div_eq_of_coprime pos cop
  simp only [Int.cast_natCast,←eq] at num den
  exact ⟨by rw [num]; rfl,by exact_mod_cast den⟩

/-- Recover both terms of the *reduced* rational slope. -/
theorem reduced_steps {H K : ℕ} {q : ℚ} (hq : 0 < q) (hq1 : q < 1)
    (realized : HasRow H K q 1) :
    ∃ r : Row, r.H=H ∧ r.K=K ∧ q.num.natAbs=r.differences.q ∧ q.den=r.differences.v := by
  obtain ⟨x,d,hx,hd,hb,hc⟩ := realized
  rw [one_mul] at hc
  obtain ⟨r,Hr,Kr,a,b,c⟩ := clear_roots hq hq1 hx hd hb hc
  exact ⟨r,Hr,Kr,reduced_of_ratio r (by rw [a,b,c]; ring)⟩

/-- The numerators of q and 1−q and their common denominator, in that order. -/
def parts (q : ℚ) : Fin 3 → ℕ := ![q.num.natAbs, q.den-q.num.natAbs, q.den]

theorem steps_eq {H K : ℕ} {q : ℚ} (hq : 0<q) (hq1 : q<1) (row : HasRow H K q 1) :
    ∃ r : Row, r.H=H ∧ r.K=K ∧ ∀ i, parts q i=r.differences.step i := by
  obtain ⟨r,a,b,m,n⟩ := reduced_steps hq hq1 row
  refine ⟨r,a,b,?_⟩
  intro i
  fin_cases i
  · exact m
  · change q.den-q.num.natAbs=r.differences.t
    rw [m,n,Row.Differences.v,Nat.add_sub_cancel_left]
  · exact n

/-- Dividing each of the three parts by its gcd with three times the respective gap
gives a cube whose prime divisors all split modulo three. -/
theorem parts_cubes {H K : ℕ} {q : ℚ} (hq : 0<q) (hq1 : q<1) (row : HasRow H K q 1)
    (i : Fin 3) : ∃ P : ℕ, 0<P ∧ (∀ p : ℕ, p.Prime → p∣P → p%3=1) ∧
      parts q i = (parts q i).gcd (3*(![H,K-H,K] : Fin 3 → ℕ) i)*P^3 := by
  obtain ⟨r,hH,hK,e⟩ := steps_eq hq hq1 row
  refine ⟨r.rootDen i.castSucc,r.rootDen_pos _,fun p hp pd =>
    ((r.prime_dvd_rootDen_iff hp _).mp pd).2.1,?_⟩
  rw [e,←hH,←hK]
  simpa only [r.differences.twist_eq_gcd, Row.Differences.gap] using r.differences.step_eq_twist i

#print axioms clear_roots
#print axioms reduced_of_ratio
#print axioms reduced_steps
#print axioms steps_eq
#print axioms parts_cubes

end OMA.SemiMagicCubes.SlopeIntegralParts
