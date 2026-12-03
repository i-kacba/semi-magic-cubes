import WholeSquareHesseCusp

/-! A polynomial cutoff uniform in the identity score and the split gap. -/
namespace OMA.SemiMagicCubes.WholeSquareHesseCusp

def cutoff : ℤ := 100*24^8+1

theorem uniform_cutoff {k u v p q r : ℤ} (s : Scores k u v p q r) :
    u ≤ cutoff * (max k (k*u-p*q))^96 := by
  let x := p*q
  let D := k*u-x
  let L := first k D x (r-v)
  let t := max k D
  have kp := s.kp
  have pp := kp.trans s.kp'
  have qp := pp.trans_le s.pq
  have up := qp.trans s.qu
  have xp : 0<x := mul_pos pp qp
  have dp : 0<D := (split_gap s).1
  have kt : k≤t := le_max_left _ _
  have dt : D≤t := le_max_right _ _
  have tp := kp.trans_le kt
  have mono {i j : ℕ} (h : i≤j) : t^i≤t^j := pow_le_pow_right₀ (by omega) h
  have kpow (i : ℕ) := pow_le_pow_left₀ kp.le kt i
  have dpow (i : ℕ) := pow_le_pow_left₀ dp.le dt i
  have one (i : ℕ) : 1≤t^i := by simpa using mono (Nat.zero_le i)
  obtain ⟨hl,hm⟩ := approximations s
  change L*norm x D=D^2*(3*k^3*(p^3+q^3-k^3)-2*D^2*x-D^3) at hl
  have ratio := smaller_pair kp dp s.kp' s.pq hm
  have ex : k*u=x+D := by dsimp [D]; ring
  have u_le : u≤x+D := by rw [←ex]; simpa using mul_le_mul_of_nonneg_right (show 1≤k by omega) up.le
  have cb : coeff k D≤6*t^5 := by
    dsimp [coeff]; linarith only [kpow 3,dpow 4,dpow 5,mono (show 3≤5 by decide),mono (show 4≤5 by decide)]
  suffices xb : x ≤ 100*(24*t^12)^8 by
    change u ≤ cutoff*t^96
    have d96 : D≤t^96 := dt.trans (by simpa using mono (show 1≤96 by decide))
    unfold cutoff; linear_combination u_le + xb + d96
  by_cases lp : 0<L
  · have x2 : p^3 ≤ x^2 := by
      have l : p≤q^2 := s.pq.trans (by simpa using pow_le_pow_right₀ (show 1≤q by omega) (show 1≤2 by decide))
      dsimp [x]; linear_combination mul_le_mul_of_nonneg_left l (sq_nonneg p)
    have q3 : q^3≤coeff k D*x^2 := by
      dsimp [x]; linear_combination mul_le_mul_of_nonneg_right ratio (sq_nonneg q)
    have lbd : L≤k^3*D^2*(1+coeff k D) := by
      apply (mul_le_mul_iff_left₀ (show 0<3*x^2 by positivity)).mp
      have nh : 3*x^2≤norm x D := by dsimp [norm]; linarith only [show 0≤3*D*x by positivity,sq_nonneg D]
      have h := mul_le_mul_of_nonneg_left nh lp.le
      have t1 := mul_le_mul_of_nonneg_left x2 (show 0≤3*k^3*D^2 by positivity)
      have t2 := mul_le_mul_of_nonneg_left q3 (show 0≤3*k^3*D^2 by positivity)
      nlinarith only [hl,h,t1,t2,show 0≤3*D^2*k^6 by positivity,
        show 0≤2*D^4*x by positivity,show 0≤D^5 by positivity]
    have lb : L≤7*t^10 := by
      calc _ ≤ k^3*D^2*(1+coeff k D) := lbd
           _ ≤ t^3*t^2*(7*t^5) := by
             have h : 1+coeff k D≤7*t^5 := by linarith only [cb,one 5]
             have cp : 0<coeff k D := by dsimp [coeff]; positivity
             gcongr
           _ = _ := by ring
    let B := 24*t^12
    have ab : 3*L≤B := by
      dsimp [B]; linarith only [lb,mono (show 10≤12 by decide),one 12]
    have dl : D*L≤7*t^11 := by
      calc _ ≤ t*(7*t^10) := by gcongr
           _ = _ := by ring
    have bb : 3*D*L+2*D^4≤B := by
      dsimp [B]
      linarith only [dl,dpow 4,mono (show 4≤12 by decide),mono (show 11≤12 by decide),one 12]
    have cc : D^2*(L+3*k^6+D^3)≤B := by
      calc _ ≤ t^2*(11*t^10) := by
             have bb' : L+3*k^6+D^3≤11*t^10 := by
               linarith only [lb,kpow 6,dpow 3,mono (show 6≤10 by decide),mono (show 3≤10 by decide)]
             gcongr
           _ ≤ B := by dsimp [B]; nlinarith only [one 12]
    have db : 3*k^3*D^2≤B := by
      calc _ ≤ 3*t^3*t^2 := by gcongr
           _ ≤ B := by dsimp [B]; nlinarith only [mono (show 5≤12 by decide),one 12]
    have le := (Odd.strictMono_pow (R:=ℤ) (by decide : Odd 3)).monotone s.pq
    exact WholeSquareHesseCuspQuartic.quartic_bound (by positivity) (by positivity)
      (by positivity) (by positivity) xp (by positivity : 0≤(3*k^3*D^2)*(q^3-p^3))
      (quartic_equation hl) ab bb cc db
  · have nh : 0<norm x D := by dsimp [norm]; positivity
    have non := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt lp) nh.le
    have lower : (3*k^3*D^2)*q^3 ≤ 2*D^4*x+D^5+3*k^6*D^2 := by
      nlinarith only [hl,non,show 0≤3*D^2*k^3*p^3 by positivity]
    have fac : 1≤3*k^3*D^2 := by
      have : 0<3*k^3*D^2 := by positivity
      omega
    have small : q*x≤q^3 := by
      dsimp [x]; linear_combination mul_le_mul_of_nonneg_right s.pq (sq_nonneg q)
    have den : D^5+3*k^6*D^2≤(D^5+3*k^6*D^2)*x := by
      simpa using mul_le_mul_of_nonneg_left (show 1≤x by omega) (show 0≤D^5+3*k^6*D^2 by positivity)
    have qbd : q≤2*D^4+D^5+3*k^6*D^2 := by
      apply (mul_le_mul_iff_left₀ xp).mp
      have Q : q^3≤(3*k^3*D^2)*q^3 := by simpa using mul_le_mul_of_nonneg_right fac (pow_pos qp 3).le
      linarith only [Q,small,lower,den]
    have mult : k^6*D^2≤t^8 := by calc
      _ ≤ t^6*t^2 := by gcongr
      _ = _ := by ring
    have q8 : q≤6*t^8 := by
      linarith only [qbd,dpow 4,dpow 5,mult,mono (show 4≤8 by decide),mono (show 5≤8 by decide)]
    calc x ≤ (6*t^8)*(6*t^8) := mul_le_mul (s.pq.trans q8) q8 qp.le (by positivity)
         _ ≤ _ := by nlinarith only [mono (show 16≤96 by decide),one 96]

/-- Every grid past the crossover has a strictly smaller cusp exponent. -/
theorem improved_exponent {k u v p q r : ℤ} (s : Scores k u v p q r)
    (big : cutoff*k^96<u) : 3^96*v^288 < cutoff*k^96*u^383 := by
  let D := k*u-p*q
  have ub : u≤cutoff*(max k D)^96 := uniform_cutoff s
  have dp : 0<D := (split_gap s).1
  have up := (((s.kp.trans s.kp').trans_le s.pq).trans s.qu)
  have vp := up.trans_le s.uv
  have kk : k≤D := by
    by_contra! h
    rw [max_eq_left h.le] at ub
    omega
  rw [max_eq_right kk] at ub
  have g : 3*D*v^3<k*u^4 := (split_gap s).2
  have pow := pow_lt_pow_left₀ g (by positivity) (show 96≠0 by decide)
  have co : 0<cutoff := by decide
  apply (mul_lt_mul_iff_left₀ up).mp
  calc (3^96*v^288)*u ≤ (3^96*v^288)*(cutoff*D^96) := by gcongr
       _ = cutoff*(3*D*v^3)^96 := by ring
       _ < cutoff*(k*u^4)^96 := mul_lt_mul_of_pos_left pow co
       _ = _ := by ring

#print axioms uniform_cutoff
#print axioms improved_exponent
end OMA.SemiMagicCubes.WholeSquareHesseCusp
