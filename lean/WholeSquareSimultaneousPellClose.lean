import WholeSquareSimultaneousPell

/-! The transfer of Bennett's simultaneous approximation estimate
to the close-step range. -/
namespace OMA.SemiMagicCubes.WholeSquareSimultaneousPell

open ResearchClaims

/-- The fourth-power form of the lower estimate in Bennett's close
range. The specialization and its numerical gate are written inputs. -/
def NearSquareInput : Prop :=
  ∀ (a b c p r q : ℤ), 0<a → a<b → b<c → 0<q → 1089*(c-a)^15≤a →
    let m := max |Real.sqrt ((b:ℝ)/a)-(p:ℝ)/q| |Real.sqrt ((c:ℝ)/a)-(r:ℝ)/q|
    1 < (130*(a:ℝ)*((c:ℝ)-a)^3)^4*(q:ℝ)^7*m^4

theorem error_from_squares {θ p q B : ℝ} (th : 1 ≤ θ) (pp : 0 ≤ p) (qp : 0 < q)
    (low : 0 ≤ θ^2*q^2-p^2) (high : θ^2*q^2-p^2≤B) :
    |θ - p / q| * q ^ 2 ≤ B := by
  have pq : p ≤ θ*q := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h (by positivity : 0 ≤ θ*q) (by decide : 2≠0)
    rw [mul_pow] at hp
    linarith only [hp,low]
  have pos : 0 ≤ θ-p/q := sub_nonneg.mpr ((div_le_iff₀ qp).mpr pq)
  rw [abs_of_nonneg pos]
  have fac : (θ-p/q)*q^2*(θ+p/q)=θ^2*q^2-p^2 := by
    field_simp [qp.ne']
    ring
  calc
    _ ≤ (θ-p/q)*q^2*(θ+p/q) :=
      le_mul_of_one_le_right (mul_nonneg pos (sq_nonneg q))
        (by linarith only [th,div_nonneg pp qp.le])
    _ = _ := fac
    _ ≤ _ := high

private theorem close_cutoff {q T A B : ℝ} (qp : 0<q) (tp : 0<T)
    (an : 0 ≤ A) (bn : 0 ≤ B)
    (ac : A≤130*T^4) (bc : B*q^2≤T^4)
    (large : 1 < A^4*q^7*B^4) : q^2 < 130^8*T^64 := by
  have p := mul_lt_mul_of_pos_left large qp
  have bound : q < 130^4*T^32 := calc
    _ < q*(A^4*q^7*B^4) := by simpa only [mul_one] using p
    _ = A^4*(B*q^2)^4 := by ring
    _ ≤ (130*T^4)^4*(T^4)^4 := mul_le_mul
      (pow_le_pow_left₀ an ac 4) (pow_le_pow_left₀ (by positivity) bc 4)
      (by positivity) (by positivity)
    _ = _ := by ring
  calc
    _ < (130^4*T^32)^2 := pow_lt_pow_left₀ bound qp.le (by decide)
    _ = _ := by ring

/-- The closest three steps yield a fixed polynomial directly from
simultaneous approximation, independently of the third-column span. -/
theorem grid_height_of_close_steps {g : Grid ℤ} (hg : SortedRootGrid g) {T : ℤ}
    (steps : ∀ i, step g i ≤ T)
    (gate : 1089 * (step g 0 - step g 2) ^ 15 ≤ step g 2)
    (external : NearSquareInput) : g 2 2 < 130^8*T^64 := by
  let a := step g 2
  let b := step g 1
  let c := step g 0
  let q := a*middle g 2
  have pos (i : Fin 3) : 0 < step g i :=
    sub_pos.mpr (hg.2.2.1 i (by decide : (0:Fin 3)<1))
  have mp (i : Fin 3) : 0 < middle g i :=
    add_pos (hg.2.1 i 1) (hg.2.1 i 0)
  have ap : 0 < a := pos 2
  have ab : a < b := WholeSquareParallelNoSpan.parallel_strict hg
    (by decide : (1:Fin 3)<2) (by decide : (0:Fin 3)<1)
  have bc : b < c := WholeSquareParallelNoSpan.parallel_strict hg
    (by decide : (0:Fin 3)<1) (by decide : (0:Fin 3)<1)
  have cp : c ≤ T := steps 0
  have Tpos : 0 < T := ((ap.trans ab).trans bc).trans_le cp
  have qp : 0 < q := mul_pos ap (mp 2)
  have aq : (0:ℝ)<a := by exact_mod_cast ap
  have tp : (0:ℝ)<T := by exact_mod_cast Tpos
  have qr : (0:ℝ)<q := by exact_mod_cast qp
  have err (i : Fin 3) (lt : a < step g i) :
      |Real.sqrt ((step g i : ℝ) / a) - ((step g i * middle g i : ℤ) : ℝ) / (q : ℝ)| *
        (q : ℝ) ^ 2 ≤ (T : ℝ) ^ 4 := by
    let d := step g i
    let u := middle g i
    let n := (d^3-a^3)/3
    have dp : 0 < d := ap.trans lt
    have dr : (0:ℝ) < d := by exact_mod_cast dp
    have ur : (0:ℝ) < u := by exact_mod_cast mp i
    have dt : d ≤ T := steps i
    have dtr : (d:ℝ) ≤ T := by exact_mod_cast dt
    have one : (1:ℝ) ≤ (d:ℝ)/a := (le_div_iff₀ aq).mpr (by
      simpa only [one_mul] using (show (a:ℝ)≤d by exact_mod_cast lt.le))
    have lowθ : (1:ℝ) ≤ Real.sqrt ((d:ℝ)/a) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt one
    have sq : q^2-a*d*u^2=a*n := (grid_pell hg i).2
    have realSq : (q:ℝ)^2-(a:ℝ)*d*(u:ℝ)^2=(a:ℝ)*n := by exact_mod_cast sq
    have eq : (Real.sqrt ((d:ℝ)/a))^2*(q:ℝ)^2-((d*u:ℤ):ℝ)^2=(d:ℝ)*n := by
      rw [Real.sq_sqrt (div_nonneg dr.le aq.le)]
      push_cast
      field_simp [aq.ne']
      linear_combination realSq
    have nonneg : 0 ≤ n := by
      have h : a ^ 3 < d ^ 3 := pow_lt_pow_left₀ (show a < d from lt) ap.le (by decide)
      dsimp only [n]
      omega
    have nb : n ≤ d^3 := by
      dsimp [n]
      have h := pow_pos ap 3
      have h' := pow_pos dp 3
      omega
    have nr : (0:ℝ)≤n := by exact_mod_cast nonneg
    have nbd : (n:ℝ) ≤ (d:ℝ)^3 := by exact_mod_cast nb
    apply error_from_squares lowθ (by push_cast; positivity) qr
    · rw [eq]
      exact mul_nonneg dr.le nr
    · rw [eq]
      calc
        _ ≤ (T:ℝ)*((T:ℝ)^3) := mul_le_mul dtr
          (nbd.trans (pow_le_pow_left₀ dr.le dtr 3)) nr tp.le
        _ = _ := by ring
  let M := max |Real.sqrt ((b:ℝ)/a)-((b*middle g 1:ℤ):ℝ)/q|
    |Real.sqrt ((c:ℝ)/a)-((c*middle g 0:ℤ):ℝ)/q|
  let A := 130*(a:ℝ)*((c:ℝ)-a)^3
  have lim : M*(q:ℝ)^2≤(T:ℝ)^4 := by
    dsimp only [M]
    rw [max_mul_of_nonneg _ _ (sq_nonneg (q:ℝ))]
    exact max_le (err 1 ab) (err 0 (ab.trans bc))
  have ar : (a:ℝ)≤T := by exact_mod_cast steps 2
  have cr : (c:ℝ)≤T := by exact_mod_cast cp
  have gap : 0 ≤ (c:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast (ab.trans bc).le)
  have amp : A≤130*(T:ℝ)^4 := calc
    _ ≤ 130*(T:ℝ)*(T:ℝ)^3 := by
      dsimp [A]
      have h : (c:ℝ)-a ≤ T := by linarith only [cr,aq]
      exact mul_le_mul (by linarith only [ar]) (pow_le_pow_left₀ gap h 3)
        (pow_nonneg gap _) (by positivity)
    _ = _ := by ring
  have ext : 1 < A^4*(q:ℝ)^7*M^4 := external a b c (b*middle g 1) (c*middle g 0) q ap ab bc qp gate
  have an : 0 ≤ A := by dsimp [A]; positivity
  have mn : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have cap := close_cutoff qr tp an mn amp lim ext
  have capInt : q^2 < (130:ℤ)^8*T^64 := by exact_mod_cast cap
  exact (height_lt_trace_square hg).trans capInt

#print axioms error_from_squares
#print axioms grid_height_of_close_steps

end OMA.SemiMagicCubes.WholeSquareSimultaneousPell
