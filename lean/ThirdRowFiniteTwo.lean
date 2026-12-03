import ThirdRowFiniteTwoChecked
import ThirdRowDenominator

/-!
# Third rows with exactly two split primes in the root denominator

A third base for the two known rows at scale 133 gives positive `a,w` with `gcd(a,w)=1`,
`b³ = a³ + 152551w³` and `c³ = a³ + 8727992w³`. This file excludes every such pair with
`w ≤ 254616` whose prime divisors congruent to 1 modulo 3 are exactly two primes `p ≠ q`.

Write `w = I·P·Q` with `P = pᵉ`, `Q = q^f` and `I` free of split primes, and `h = b − a`.

- `h < 54w`, and `K = I³/cN(I)` divides `h` by the inert congruences of `OneGapDenominator`.
- A prime `r ∤ 3a` divides at most one of `h` and `3a²+3ah+h²`, whose product is `152551w³`.
  So `P³ ∣ h` or `p ∤ h`, and the same for `Q`.
- Hence `h = K·X·s` with `X ∈ {1, P³, Q³, P³Q³}` and `s ∣ cN(I)·152551`.
- `I³ ≤ 3h < 162w` gives `I < 346`; also `p² < w` and `q ≤ w/7`.

The kernel tables in `ThirdRowFiniteTwoCert.lean` run every such candidate. Each candidate
recovers `a` from `4·(152551w³/h) − h² = 3(2a+h)²` and then tests the last cube.
-/

namespace OMA.SemiMagicCubes.ThirdRowFiniteTwo

open OneGapDenominator

-- Lists

theorem allUpTo_spec {b : ℕ} {f : ℕ → Bool} : ∀ {l : List ℕ}, l.Pairwise (· < ·) →
    allUpTo b f l = true → ∀ x ∈ l, x ≤ b → f x = true
  | [], _, _, x, hx, _ => by simp at hx
  | y :: ys, hs, h, x, hx, hxb => by
    rw [List.pairwise_cons] at hs
    unfold allUpTo at h
    split_ifs at h with hb
    · rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · have := hs.1 x hx'
        omega
    · rw [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact allUpTo_spec hs.2 h.2 x hx' hxb

theorem incr_pairwise : ∀ {l : List ℕ}, incr l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, h => by
    simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := incr_pairwise h.2
    refine List.Pairwise.cons ?_ ih
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hz)

theorem primeB_iff {n : ℕ} : primeB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hle hdvd => ?_⟩
    rcases h m (Nat.lt_succ_of_le hle) with h' | h'
    · omega
    · exact h' (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm => ?_⟩
    by_cases m2 : m < 2
    · exact Or.inl m2
    · exact Or.inr fun hmod => h m (by omega) (Nat.lt_succ_iff.mp hm) (Nat.dvd_of_mod_eq_zero hmod)

theorem splitTest_of_prime {n : ℕ} (hn : n.Prime) (sn : n % 3 = 1) : splitTest n = true := by
  simp only [splitTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    ne_eq]
  refine ⟨⟨sn, hn.two_le⟩, fun d hd => ?_⟩
  by_cases hm : n % d = 0
  · right
    rcases (Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero hm) with h1 | h1
    · have := trialDivs_ge d hd
      omega
    · exact h1.symm
  · exact Or.inl hm

theorem mem_inertList {I : ℕ} (hI : 0 < I) (ns : ∀ r, r.Prime → r ∣ I → r % 3 ≠ 1)
    (lt : I < 346) : I ∈ inertList := by
  rw [inertList_eq, List.mem_filter, List.mem_range]
  refine ⟨lt, ?_⟩
  unfold goodI
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hI, fun r _ => ?_⟩
  by_cases h1 : r % 3 = 1
  · by_cases h2 : I % r = 0
    · have hf : primeB r = false := by
        by_contra hc
        rw [Bool.not_eq_false] at hc
        exact ns r (primeB_iff.mp hc) (Nat.dvd_of_mod_eq_zero h2) h1
      simp [hf]
    · simp [h2]
  · simp [h1]

theorem mem_smallList {p : ℕ} (hp : p.Prime) (sp : p % 3 = 1) (le : p ≤ 504) :
    p ∈ smallList := by
  rw [smallList_eq, List.mem_filter, List.mem_range]
  exact ⟨by omega, splitTest_of_prime hp sp⟩

private theorem dvd_mul_prime {s m r : ℕ} (hr : r.Prime) (h : s ∣ m * r) :
    ∃ t, t ∣ m ∧ (s = t ∨ s = t * r) := by
  obtain ⟨k₁, k₂, h₁, h₂, rfl⟩ := Nat.dvd_mul.mp h
  rcases (Nat.dvd_prime hr).mp h₂ with rfl | rfl
  · exact ⟨k₁, h₁, Or.inl (mul_one _)⟩
  · exact ⟨k₁, h₁, Or.inr rfl⟩

theorem mem_div3 {s : ℕ} (h : s ∣ 3 * 152551) : s ∈ div3 := by
  have e : 3 * 152551 = 1 * 3 * 7 * 19 * 31 * 37 := by norm_num
  rw [e] at h
  obtain ⟨t₄, h₄, e₄⟩ := dvd_mul_prime (by norm_num) h
  obtain ⟨t₃, h₃, e₃⟩ := dvd_mul_prime (by norm_num) h₄
  obtain ⟨t₂, h₂, e₂⟩ := dvd_mul_prime (by norm_num) h₃
  obtain ⟨t₁, h₁, e₁⟩ := dvd_mul_prime (by norm_num) h₂
  obtain ⟨t₀, h₀, e₀⟩ := dvd_mul_prime Nat.prime_three h₁
  obtain rfl := Nat.dvd_one.mp h₀
  rcases e₀ with rfl | rfl <;> rcases e₁ with rfl | rfl <;> rcases e₂ with rfl | rfl <;>
    rcases e₃ with rfl | rfl <;> rcases e₄ with rfl | rfl <;> decide

theorem mem_div1 {s : ℕ} (h : s ∣ 152551) : s ∈ div1 := by
  have m3 := mem_div3 (h.trans (Dvd.intro_left 3 rfl))
  have n3 : ¬ 3 ∣ s := fun d => by have := d.trans h; norm_num at this
  revert n3
  simp only [div3, List.mem_cons, List.not_mem_nil, or_false] at m3
  rcases m3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> decide

theorem mem_divs {I s : ℕ} (h : s ∣ cN I * 152551) : s ∈ divs (cN I) := by
  unfold divs
  by_cases h3 : I % 3 = 0
  · have c : cN I = 3 := by simp [cN, h3]
    rw [c] at h ⊢
    exact mem_div3 h
  · have c : cN I = 1 := by simp [cN, h3]
    rw [c] at h ⊢
    exact mem_div1 (by simpa using h)

theorem divs_pairwise (c : ℕ) : (divs c).Pairwise (· < ·) := by
  unfold divs
  split_ifs
  · exact incr_pairwise lists_incr.2.2
  · exact incr_pairwise lists_incr.2.1

-- One candidate gap

private theorem sqOK_sq {m mask : ℕ} (hm : 0 < m)
    (tab : ∀ r : Fin m, sqOK m mask (r.val * r.val) = true) (t : ℕ) :
    sqOK m mask (t * t) = true := by
  have h := tab ⟨t % m, Nat.mod_lt t hm⟩
  unfold sqOK at h ⊢
  rw [Nat.mul_mod]
  exact h

theorem maybeSq_sq (t : ℕ) : maybeSq (t^2) = true := by
  obtain ⟨t64, t63, t65, t11⟩ := sq_tables
  rw [sq]
  unfold maybeSq
  simp only [sqOK_sq (by norm_num) t64, sqOK_sq (by norm_num) t63, sqOK_sq (by norm_num) t65,
    sqOK_sq (by norm_num) t11, Bool.and_self]

/-- A passing candidate rules out every primitive row with this first gap. -/
theorem visit_spec {w h a c : ℕ} (hh : 0 < h) (ha : 0 < a)
    (eq : (a+h)^3 = a^3 + 152551*w^3) (g : Nat.gcd a w = 1)
    (hc : c^3 = a^3 + 8727992*w^3) (v : visit w h = true) : False := by
  obtain ⟨hd, hsq⟩ := (AxialSearch.divisor_square_iff hh).mp eq
  have hX : 4*(152551*w^3/h) - h^2 = 3*(2*a+h)^2 := by omega
  have hY : (4*(152551*w^3/h) - h^2)/3 = (2*a+h)^2 := by omega
  have h3 : (4*(152551*w^3/h) - h^2) % 3 = 0 := by omega
  unfold visit at v
  rw [if_pos (Nat.mod_eq_zero_of_dvd hd), hY, if_pos (And.intro h3 (maybeSq_sq (2*a+h))),
    Nat.sqrt_eq', if_pos (show (2*a+h)*(2*a+h) = (2*a+h)^2 by ring)] at v
  unfold lastCell at v
  rw [if_pos (And.intro (show h < 2*a+h by omega) (show (2*a+h-h) % 2 = 0 by omega)),
    show (2*a+h-h)/2 = a by omega, g] at v
  simp only [bne_self_eq_false, Bool.false_or] at v
  exact ThirdColumn.notCube_spec v c hc

-- Arithmetic of the first gap

/-- A prime `r ∤ 3a` divides at most one of `h` and `3a²+3ah+h²`. -/
theorem split_dich {r e a h D : ℕ} (hr : r.Prime) (r3 : r ≠ 3) (ra : ¬ r ∣ a)
    (eq : (a+h)^3 = a^3 + D) (hv : (r^e)^3 ∣ D) : (r^e)^3 ∣ h ∨ ¬ r ∣ h := by
  by_cases rh : r ∣ h
  · left
    have hD : D = h * (3*a^2+3*a*h+h^2) := by nlinarith only [eq]
    have rN : ¬ r ∣ 3*a^2+3*a*h+h^2 := by
      intro rN
      rw [show 3*a^2+3*a*h+h^2 = h*(3*a+h) + 3*a^2 by ring] at rN
      have r3a : r ∣ 3*a^2 := (Nat.dvd_add_right (dvd_mul_of_dvd_left rh _)).mp rN
      rcases (Nat.Prime.dvd_mul hr).mp r3a with h3 | h3
      · exact r3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3)
      · exact ra (hr.dvd_of_dvd_pow h3)
    have cop : Nat.Coprime ((r^e)^3) (3*a^2+3*a*h+h^2) :=
      Nat.Coprime.pow_left 3 (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hr).mpr rN))
    exact cop.dvd_of_dvd_mul_right (hD ▸ hv)
  · exact Or.inr rh

private theorem peel {k M X : ℕ} (hX : 0 < X) (hk : k ∣ M * X) (d : X ∣ k ∨ Nat.Coprime k X) :
    ∃ t, t ∣ M ∧ (k = t ∨ k = X * t) := by
  rcases d with ⟨t, rfl⟩ | cop
  · refine ⟨t, ?_, Or.inr rfl⟩
    rw [mul_comm X t] at hk
    exact Nat.dvd_of_mul_dvd_mul_right hX hk
  · exact ⟨k, cop.dvd_of_dvd_mul_right hk, Or.inl rfl⟩

private theorem not_dvd_of_cop {a w r : ℕ} (cop : a.Coprime w) (hr : r.Prime) (rw : r ∣ w) :
    ¬ r ∣ a := fun ra => hr.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd ra rw)

private theorem seven_le {p : ℕ} (hp : p.Prime) (sp : p % 3 = 1) : 7 ≤ p := by
  by_contra! h
  have h2 := hp.two_le
  obtain rfl : p = 4 := by omega
  norm_num at hp

-- The exclusion

/-- No primitive row for `w = I·pᵉ·q^f ≤ 254616` with split primes `p < q` and `I` free of split
primes. -/
theorem core {p q e f I P Q a b c : ℕ} (hp : p.Prime) (sp : p % 3 = 1) (hq : q.Prime)
    (sq : q % 3 = 1) (pq : p < q) (he : 0 < e) (hf : 0 < f) (hP : P = p^e) (hQ : Q = q^f)
    (hI : 0 < I) (ns : ∀ r, r.Prime → r ∣ I → r % 3 ≠ 1) (hW : I*P*Q ≤ 254616)
    (ha : 0 < a) (cop : a.Coprime (I*P*Q))
    (hb : b^3 = a^3 + 152551*(I*P*Q)^3) (hc : c^3 = a^3 + 8727992*(I*P*Q)^3) : False := by
  have p7 : 7 ≤ p := seven_le hp sp
  have Ppos : 0 < P := by rw [hP]; exact pow_pos hp.pos e
  have Qpos : 0 < Q := by rw [hQ]; exact pow_pos hq.pos f
  have pP : p ≤ P := by rw [hP]; exact Nat.le_self_pow he.ne' p
  have qQ : q ≤ Q := by rw [hQ]; exact Nat.le_self_pow hf.ne' q
  have PQW : P*Q ≤ 254616 := le_trans (Nat.le_mul_of_pos_left _ hI) (by rw [← mul_assoc]; exact hW)
  have pqW : p*q ≤ 254616 := le_trans (Nat.mul_le_mul pP qQ) PQW
  -- the first gap h = b − a
  have ab : a < b := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [hb]
    exact Nat.lt_add_of_pos_right (by positivity)
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le ab.le
  have hpos : 0 < h := by omega
  have hcube := ThirdColumn.cube_lt_of_pair ha hpos hb
  have hlt : h < 54*(I*P*Q) := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [mul_pow]
    omega
  have hD := ((AxialSearch.divisor_square_iff hpos).mp hb).1
  -- the inert part K = I³/cN(I) divides h
  obtain ⟨ck, c3, cls⟩ := cN_spec I
  set K := I^3 / cN I with hK
  have Kdvd : K ∣ h := by
    have u (r : ℕ) (hr : r.Prime) (rI : r ∣ I) :
        ¬ (r : ℤ) ∣ ((a+h : ℕ) : ℤ) ∧ ¬ (r : ℤ) ∣ (a : ℤ) := by
      have rw : r ∣ I*P*Q := rI.trans (Dvd.intro (P*Q) (by ring))
      have ra := not_dvd_of_cop cop hr rw
      refine ⟨fun d => ?_, fun d => ra (by exact_mod_cast d)⟩
      have d' : r ∣ (a+h)^3 := (by exact_mod_cast d : r ∣ a+h).trans (dvd_pow_self _ (by decide))
      rw [hb] at d'
      have g : r ∣ 152551*(I*P*Q)^3 := (rw.trans (dvd_pow_self _ (by decide))).mul_left _
      exact ra (hr.dvd_of_dvd_pow ((Nat.dvd_add_left g).mp d'))
    have diff : (I : ℤ)^3 ∣ ((a+h : ℕ) : ℤ)^3 - (a : ℤ)^3 := by
      refine ⟨152551*((P : ℤ)*Q)^3, ?_⟩
      have e : ((a+h : ℕ) : ℤ)^3 = (a : ℤ)^3 + 152551*((I : ℤ)*P*Q)^3 := by exact_mod_cast hb
      rw [e]
      ring
    have factor : (cN I : ℤ) * (K : ℤ) = (I : ℤ)^3 := by exact_mod_cast ck
    have e := inert_dvd ns u diff factor cls
    push_cast at e
    apply Int.natCast_dvd_natCast.mp
    simpa using e
  obtain ⟨k, rfl⟩ := Kdvd
  have Kpos : 0 < K := Nat.pos_of_ne_zero fun z => by rw [z, zero_mul] at hpos; omega
  have kpos : 0 < k := Nat.pos_of_ne_zero fun z => by rw [z, mul_zero] at hpos; omega
  -- bounds on I
  have I3 : I^3 ≤ 3*(K*k) := by
    rw [← ck]
    exact Nat.mul_le_mul c3 (Nat.le_mul_of_pos_right K kpos)
  have I346 : I < 346 := by
    by_contra! hge
    have : 41421736 ≤ I^3 := calc
      (41421736 : ℕ) = 346^3 := by norm_num
      _ ≤ I^3 := Nat.pow_le_pow_left hge 3
    omega
  -- split dichotomies for P and Q, transferred from h = K·k to k
  have dich {r t : ℕ} (hr : r.Prime) (sr : r % 3 = 1) (ht : 0 < t) (rw : r^t ∣ I*P*Q) :
      (r^t)^3 ∣ k ∨ Nat.Coprime k ((r^t)^3) := by
    have rd : r ∣ I*P*Q := (dvd_pow_self r ht.ne').trans rw
    have d := split_dich hr (by omega) (not_dvd_of_cop cop hr rd) hb
      ((pow_dvd_pow_of_dvd rw 3).mul_left _)
    have rI : ¬ r ∣ I := fun d => ns r hr d sr
    have copK : Nat.Coprime ((r^t)^3) K := by
      have c1 : Nat.Coprime r I := (Nat.Prime.coprime_iff_not_dvd hr).mpr rI
      exact ((c1.pow_left t).pow 3 3).coprime_dvd_right ⟨cN I, by rw [← ck]; ring⟩
    rcases d with d | d
    · exact Or.inl (copK.dvd_of_dvd_mul_left d)
    · right
      have nk : ¬ r ∣ k := fun rk => d (dvd_mul_of_dvd_right rk K)
      exact (((Nat.Prime.coprime_iff_not_dvd hr).mpr nk).symm.pow_right t).pow_right 3
  have Pw : P ∣ I*P*Q := (Dvd.intro_left I rfl).trans (Dvd.intro Q rfl)
  have Qw : Q ∣ I*P*Q := Dvd.intro_left (I*P) rfl
  have dP := dich hp sp he (by rw [← hP]; exact Pw)
  have dQ := dich hq sq hf (by rw [← hQ]; exact Qw)
  rw [← hP] at dP
  rw [← hQ] at dQ
  -- k ∣ cN(I)·152551·Q³·P³, then peel P³ and Q³
  have kdvd : k ∣ (cN I * 152551 * Q^3) * P^3 := by
    have e1 : 152551*(I*P*Q)^3 = K * ((cN I * 152551 * Q^3) * P^3) := by
      rw [show (I*P*Q)^3 = I^3*P^3*Q^3 by ring, ← ck]
      ring
    rw [e1] at hD
    exact Nat.dvd_of_mul_dvd_mul_left Kpos hD
  obtain ⟨k₁, hk₁, ek⟩ := peel (pow_pos Ppos 3) kdvd dP
  have dQ₁ : Q^3 ∣ k₁ ∨ Nat.Coprime k₁ (Q^3) := by
    rcases dQ with d | d
    · left
      rcases ek with rfl | rfl
      · exact d
      · have copQP : Nat.Coprime (Q^3) (P^3) := by
          rw [hP, hQ]
          exact (((Nat.coprime_primes hq hp).mpr (by omega)).pow f e).pow 3 3
        exact copQP.dvd_of_dvd_mul_left d
    · right
      refine Nat.Coprime.coprime_dvd_left ?_ d
      rcases ek with rfl | rfl
      · exact dvd_rfl
      · exact Dvd.intro_left _ rfl
  obtain ⟨s, hs, ek₁⟩ := peel (pow_pos Qpos 3) hk₁ dQ₁
  have hX : ∃ X ∈ [1, P^3, Q^3, P^3*Q^3], k = X * s := by
    rcases ek with rfl | rfl <;> rcases ek₁ with rfl | rfl
    · exact ⟨1, by simp, by ring⟩
    · exact ⟨Q^3, by simp, rfl⟩
    · exact ⟨P^3, by simp, rfl⟩
    · exact ⟨P^3*Q^3, by simp, by ring⟩
  obtain ⟨X, hXmem, rfl⟩ := hX
  have Xpos : 0 < X := Nat.pos_of_ne_zero fun z => by rw [z, zero_mul] at kpos; omega
  -- follow the certificate down to this candidate
  have p504 : p ≤ 504 := by
    by_contra! h5
    have := Nat.mul_le_mul (show 505 ≤ p by omega) (show 505 ≤ q by omega)
    omega
  obtain ⟨seg, segmem, qseg⟩ := mem_segs (splitTest_of_prime hq sq) (by
    have := Nat.mul_le_mul_right q p7
    omega)
  have cS := List.all_eq_true.mp (checked p (mem_smallList hp sp p504)) seg segmem
  unfold checkSeg at cS
  have e6 : e - 1 < 6 := by
    by_contra! h6
    have l1 : 823543 ≤ P := by
      rw [hP]
      calc (823543 : ℕ) = 7^7 := by norm_num
        _ ≤ 7^e := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ p^e := Nat.pow_le_pow_left p7 e
    have l2 : P ≤ 254616 := le_trans (Nat.le_mul_of_pos_right P Qpos) PQW
    omega
  have cPe := List.all_eq_true.mp cS (e-1) (List.mem_range.mpr e6)
  beta_reduce at cPe
  rw [show e - 1 + 1 = e by omega, ← hP] at cPe
  have qle : q ≤ 254616 / P := (Nat.le_div_iff_mul_le Ppos).mpr
    (le_trans (Nat.mul_le_mul_right P qQ) (by rw [mul_comm]; exact PQW))
  have cQ := allUpTo_spec (incr_pairwise (List.all_eq_true.mp segs_incr seg segmem)) cPe q qseg qle
  beta_reduce at cQ
  simp only [Bool.or_eq_true, decide_eq_true_eq] at cQ
  have cQ' := cQ.resolve_left (by omega)
  unfold checkQ at cQ'
  have f5 : f - 1 < 5 := by
    by_contra! h5
    have l1 : 262144 ≤ Q := by
      rw [hQ]
      calc (262144 : ℕ) = 8^6 := by norm_num
        _ ≤ 8^f := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ q^f := Nat.pow_le_pow_left (by omega) f
    have l2 : Q ≤ 254616 := le_trans (Nat.le_mul_of_pos_left Q Ppos) PQW
    omega
  have cQf := List.all_eq_true.mp cQ' (f-1) (List.mem_range.mpr f5)
  beta_reduce at cQf
  rw [show f - 1 + 1 = f by omega, ← hQ, if_pos PQW] at cQf
  unfold checkPQ at cQf
  have Ile : I ≤ 254616/(P*Q) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos Ppos Qpos)).mpr (by rw [← mul_assoc]; exact hW)
  have cT := allUpTo_spec (incr_pairwise lists_incr.1) cQf I (mem_inertList hI ns I346) Ile
  beta_reduce at cT
  unfold checkTriple at cT
  have cX := List.all_eq_true.mp cT X hXmem
  beta_reduce at cX
  have sle : s ≤ (54*(I*P*Q)-1)/(K*X) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos Kpos Xpos)).mpr (by
      have : K*(X*s) = s*(K*X) := by ring
      omega)
  have v := allUpTo_spec (divs_pairwise _) cX s (mem_divs hs) sle
  exact visit_spec hpos ha hb cop hc v

/-- No primitive row for `w ≤ 254616` whose split prime divisors are exactly `p ≠ q`. -/
theorem no_two_split {w a b c p q : ℕ} (hw : 0 < w) (wle : w ≤ 254616)
    (hp : p.Prime) (sp : p % 3 = 1) (pw : p ∣ w) (hq : q.Prime) (sq : q % 3 = 1) (qw : q ∣ w)
    (pq : p ≠ q) (two : ∀ r, r.Prime → r ∣ w → r % 3 = 1 → r = p ∨ r = q)
    (ha : 0 < a) (cop : a.Coprime w)
    (hb : b^3 = a^3 + 152551*w^3) (hc : c^3 = a^3 + 8727992*w^3) : False := by
  wlog lt : p < q generalizing p q
  · exact this hq sq qw hp sp pw pq.symm (fun r hr rw sr => (two r hr rw sr).symm)
      (by omega)
  obtain ⟨e, w₁, ie, pw₁, w₁pos, he⟩ : ∃ e w₁, p^e * w₁ = w ∧ ¬ p ∣ w₁ ∧ 0 < w₁ ∧ 0 < e :=
    ⟨_, _, Nat.ordProj_mul_ordCompl_eq_self w p, Nat.not_dvd_ordCompl hp hw.ne',
      Nat.ordCompl_pos p hw.ne', hp.factorization_pos_of_dvd hw.ne' pw⟩
  have qw₁ : q ∣ w₁ := by
    have c : Nat.Coprime q (p^e) := Nat.Coprime.pow_right _ ((Nat.coprime_primes hq hp).mpr pq.symm)
    exact c.dvd_of_dvd_mul_left (by rw [ie]; exact qw)
  obtain ⟨f, I, ie₁, qI, Ipos, hf⟩ : ∃ f I, q^f * I = w₁ ∧ ¬ q ∣ I ∧ 0 < I ∧ 0 < f :=
    ⟨_, _, Nat.ordProj_mul_ordCompl_eq_self w₁ q, Nat.not_dvd_ordCompl hq w₁pos.ne',
      Nat.ordCompl_pos q w₁pos.ne', hq.factorization_pos_of_dvd w₁pos.ne' qw₁⟩
  subst ie₁ ie
  have ns (r : ℕ) (hr : r.Prime) (rI : r ∣ I) : r % 3 ≠ 1 := by
    intro sr
    have rw₁ : r ∣ q^f * I := Dvd.dvd.mul_left rI _
    rcases two r hr (Dvd.dvd.mul_left rw₁ _) sr with rfl | rfl
    · exact pw₁ rw₁
    · exact qI rI
  have weq : p^e * (q^f * I) = I * p^e * q^f := by ring
  rw [weq] at wle cop hb hc
  exact core hp sp hq sq lt he hf rfl rfl Ipos ns wle ha cop hb hc

/-- A base compatible with the two known rows has no reduced root denominator `w ≤ 254616`
with exactly two distinct split prime divisors. -/
theorem not_compatible_two_split {T : ℚ} {w p q : ℕ} (hden : T.den = 133*w^3)
    (wle : w ≤ 254616) (hp : p.Prime) (sp : p % 3 = 1) (pw : p ∣ w) (hq : q.Prime)
    (sq : q % 3 = 1) (qw : q ∣ w) (pq : p ≠ q)
    (two : ∀ r, r.Prime → r ∣ w → r % 3 = 1 → r = p ∨ r = q) :
    ¬ ThirdRowDenominator.Compatible T := by
  intro h
  obtain ⟨ht,a,b,c,u,hu,ha,hd,hb,hc⟩ := ThirdRowDenominator.compatible_iff.mp h
  have eq : u = w := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (by omega)
  subst u
  have wd : w ∣ T.den := by
    rw [hden]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  have cop : a.Coprime w := (Nat.coprime_pow_left_iff (by decide : 0 < 3) a w).mp
    (ha ▸ T.reduced.coprime_dvd_right wd)
  have apos : 0 < a := by
    by_contra! z
    have az : a = 0 := by omega
    have nz : 0 < T.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr ht).ne'
    rw [ha, az] at nz
    omega
  exact no_two_split hu wle hp sp pw hq sq qw pq two apos cop hb hc

#print axioms visit_spec
#print axioms core
#print axioms no_two_split
#print axioms not_compatible_two_split

end OMA.SemiMagicCubes.ThirdRowFiniteTwo
