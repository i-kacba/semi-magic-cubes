import RowTwoSplitBound

/-! A primitive rational row supported on at most three split denominator primes
lies on one of finitely many lines determined solely by its two cube gaps. -/

namespace OMA.SemiMagicCubes.RowThreeSplitLines

open OneGapDenominator BoundedGapDenominators RowTwoSplitBound

def form (a b c : ℕ) : Fin 4 → ℕ := ![b-a,c-b,c-a,a+b+c]

private def triple (a b c : ℕ) : Fin 4 → ℕ :=
  let f := form a b c
  ![f 1*f 2*f 3, f 0*f 2*f 3, f 0*f 1*f 3, f 0*f 1*f 2]

private theorem factor {j k : Fin 4} (ne : j ≠ k) (a b c : ℕ) :
    form a b c j ∣ triple a b c k := by
  fin_cases j <;> fin_cases k <;> simp_all [form,triple]
  all_goals first | exact dvd_mul_of_dvd_left (dvd_mul_right ..) _ | exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

/-- Some triple of the linear forms captures the whole denominator, with a
factor of three allowed for the ramified prime. -/
theorem triple_divisibility {w a b c H K : ℕ} (hw : 0<w) (ab : a<b) (bc : b<c)
    (cop : a.Coprime w) (hb : b^3=a^3+H*w^3) (hc : c^3=a^3+K*w^3)
    (few : (w.primeFactors.filter (fun p => p%3=1)).card ≤ 3) :
    ∃ k : Fin 4, w^3 ∣ 3*triple a b c k := by
  classical
  let S := w.primeFactors.filter (fun p => p%3=1)
  have pick (p : S) : ∃ j : Fin 4, (p.val^(w.factorization p.val))^3 ∣ form a b c j := by
    obtain ⟨mem,sp⟩ := Finset.mem_filter.mp p.property
    have pr := Nat.prime_of_mem_primeFactors mem
    have pw := Nat.dvd_of_mem_primeFactors mem
    have pow' : SplitPower (p.val^(w.factorization p.val)) := Or.inr
      ⟨p.val,_,pr,sp,pr.factorization_pos_of_dvd hw.ne' pw,rfl⟩
    have mk := (row_marks (one_dvd w) (by intro r pr rd; exact (pr.not_dvd_one rd).elim)
      cop ab bc hb hc).1 _ pow' (Nat.ordProj_dvd w p.val)
    rcases mk with s | ⟨d,hd,dvd⟩
    · exact ⟨3,s⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact ⟨0,dvd⟩
      · exact ⟨1,dvd⟩
      · exact ⟨2,dvd⟩
  choose j hj using pick
  have missing : ∃ k : Fin 4, k ∉ S.attach.image j := by
    by_contra! h
    have e := Finset.eq_univ_of_forall h
    have sz := Finset.card_image_le (s := S.attach) (f := j)
    rw [e,Finset.card_attach] at sz
    change 4 ≤ S.card at sz
    exact (by omega : ¬4 ≤ (w.primeFactors.filter (fun p => p%3=1)).card) sz
  obtain ⟨k,hk⟩ := missing
  refine ⟨k,(Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_⟩
  intro p l pr pl
  let e := w.factorization p
  have le : l ≤ e*3 := by
    have h := (pr.pow_dvd_iff_le_factorization (pow_ne_zero 3 hw.ne')).mp pl
    simpa [e,Nat.factorization_pow,mul_comm] using h
  have sub : p^l ∣ (p^e)^3 := by rw [←pow_mul]; exact Nat.pow_dvd_pow _ le
  apply sub.trans
  by_cases ep : e=0
  · simp [ep]
  have pw : p∣w := (dvd_pow_self p ep).trans (Nat.ordProj_dvd w p)
  by_cases sp : p%3=1
  · let r : S := ⟨p,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,pw,hw.ne'⟩,sp⟩⟩
    have ne : j r ≠ k := fun he => hk (Finset.mem_image.mpr ⟨r,Finset.mem_attach _ _,he⟩)
    exact dvd_mul_of_dvd_right ((hj r).trans (factor ne a b c)) _
  · have ns (r : ℕ) (hr : r.Prime) (rd : r∣p^e) : r%3≠1 := by
      rwa [(Nat.prime_dvd_prime_iff_eq hr pr).mp (hr.dvd_of_dvd_pow rd)]
    have d := (row_marks (Nat.ordProj_dvd w p) ns cop ab bc hb hc).2
    have f (i : Fin 4) (m : form a b c i ∈ [b-a,c-b,c-a]) (ne : i≠k) :
        (p^e)^3 ∣ 3*triple a b c k := by
      have c3 : cN (p^e) ∣ 3 := by unfold cN; split <;> decide
      exact (d _ m).trans (Nat.mul_dvd_mul c3 (factor ne a b c))
    by_cases z : k=0
    · exact f 1 (by simp [form]) (by subst k; decide)
    · exact f 0 (by simp [form]) (Ne.symm z)

/-- The four linear forms multiply to the row determinant. -/
theorem row_determinant {a b c w H K : ℕ} (ab : a≤b) (bc : b≤c)
    (hb : b^3=a^3+H*w^3) (hc : c^3=a^3+K*w^3) (k : Fin 4) :
    form a b c k * triple a b c k + w^3*(c-a)*H = w^3*(b-a)*K := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ab
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le bc
  have e : u*v*(u+v)*(3*a+2*u+v)+w^3*(u+v)*H = w^3*u*K := by
    linear_combination u*hc-(u+v)*hb
  have f : a+u+v-a = u+v := by omega
  fin_cases k <;> simp [form,triple,f] <;> nlinarith only [e]

private theorem triple_bound {a b c w K : ℕ} (ab : a≤b) (bc : b≤c)
    (hc : c^3=a^3+K*w^3) (k : Fin 4) : triple a b c k ≤ 2*(K*w^3) := by
  let d := c-a
  have ba : b-a≤d := by dsimp [d]; omega
  have cb : c-b≤d := by dsimp [d]; omega
  have di : d≤a+b+c := by dsimp [d]; omega
  have h : triple a b c k ≤ d*d*(a+b+c) := by
    fin_cases k
    · exact Nat.mul_le_mul (Nat.mul_le_mul cb le_rfl) le_rfl
    · exact Nat.mul_le_mul (Nat.mul_le_mul ba le_rfl) le_rfl
    · exact Nat.mul_le_mul (Nat.mul_le_mul ba cb) le_rfl
    · exact Nat.mul_le_mul (Nat.mul_le_mul ba cb) di
  apply h.trans
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (ab.trans bc)
  have eq : K*w^3 = x*(3*a^2+3*a*x+x^2) := by nlinarith only [hc]
  dsimp [d]
  rw [Nat.add_sub_cancel_left,eq]
  calc
    _ ≤ x*x*(3*a+2*x) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by nlinarith only [Nat.zero_le (a^2*x),Nat.zero_le (a*x^2)]

/-- At most three split prime divisors place the row on one of at most 24K
explicit rational projective lines, independently of w and of all the primes. -/
theorem finite_lines {w a b c H K : ℕ} (hw : 0<w) (ab : a<b) (bc : b<c)
    (cop : a.Coprime w) (hb : b^3=a^3+H*w^3) (hc : c^3=a^3+K*w^3)
    (few : (w.primeFactors.filter (fun p => p%3=1)).card ≤ 3) :
    ∃ (k : Fin 4) (n : ℕ), 0<n ∧ n≤6*K ∧ n*form a b c k+3*H*(c-a)=3*K*(b-a) := by
  obtain ⟨k,n,hn⟩ := triple_divisibility hw ab bc cop hb hc few
  have fp : 0<triple a b c k := by
    have h₁ : 0<b-a := by omega
    have h₂ : 0<c-b := by omega
    have h₃ : 0<c-a := by omega
    have hs : 0<a+b+c := by omega
    fin_cases k
    · exact mul_pos (mul_pos h₂ h₃) hs
    · exact mul_pos (mul_pos h₁ h₃) hs
    · exact mul_pos (mul_pos h₁ h₂) hs
    · exact mul_pos (mul_pos h₁ h₂) h₃
  have wp : 0<w^3 := by positivity
  have np : 0<n := by
    by_contra! z
    have nz : n=0 := by omega
    rw [nz,mul_zero] at hn
    omega
  have bnd := triple_bound ab.le bc.le hc k
  have nb : n≤6*K := by
    apply Nat.le_of_mul_le_mul_left (c := w^3) _ wp
    rw [←hn]; nlinarith only [bnd]
  refine ⟨k,n,np,nb,?_⟩
  apply Nat.eq_of_mul_eq_mul_left wp
  have e := row_determinant ab.le bc.le hb hc k
  linear_combination 3*e - form a b c k*hn

#print axioms triple_divisibility
#print axioms row_determinant
#print axioms finite_lines

end OMA.SemiMagicCubes.RowThreeSplitLines
