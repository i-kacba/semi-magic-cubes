import RootDeterminantUpper

/-! Explicit mixed divided-difference Taylor remainders for the positive cube root. -/
namespace OMA.SemiMagicCubes.WholeSquarePolarTaylor

open Set RootDeterminantUpper

private theorem abs_six_bound {j : ℕ} (hj : j ≤ 4) {s : ℝ} (s0 : 1/2 ≤ s) :
    |Φ (j+2) s| ≤ 2048 := by
  have p : |P (j+2)| ≤ 32 := by
    interval_cases j <;> norm_num [P,abs_of_nonneg,abs_of_nonpos]
  let e : ℝ := 1/3-((j+2:ℕ):ℝ)
  have e0 : e ≤ 0 := by dsimp [e]; push_cast; linarith only [Nat.cast_nonneg j (α:=ℝ)]
  have emin : -6 ≤ e := by
    dsimp [e]
    push_cast
    have := (show (j:ℝ) ≤ 4 by exact_mod_cast hj)
    linarith
  have hs : 0 < s := (by norm_num : (0:ℝ) < 1/2).trans_le s0
  have h64 : s ^ e ≤ 64 := calc
    _ ≤ (1/2:ℝ)^e := Real.rpow_le_rpow_of_nonpos (by norm_num) s0 e0
    _ ≤ (1/2:ℝ)^(-6:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) emin
    _ = _ := by
      rw [Real.rpow_neg (by norm_num), show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast]
      norm_num
  change |P (j+2)*s^e| ≤ 2048
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hs.le _)]
  exact (mul_le_mul p h64 (Real.rpow_nonneg hs.le _) (by norm_num)).trans (by norm_num)

/-- A slope about 1 is attained at a point at most as far from 1. -/
private theorem mvt_one {f f' : ℝ → ℝ} {s : ℝ} (s0 : 1/2 ≤ s) (s1 : s ≤ 3/2)
    (der : ∀ t ∈ Icc (1/2:ℝ) (3/2), HasDerivAt f (f' t) t) :
    ∃ t, 1/2 ≤ t ∧ t ≤ 3/2 ∧ |t-1| ≤ |s-1| ∧ f s-f 1=f' t*(s-1) := by
  rcases lt_trichotomy s 1 with lt|eq|gt
  · have seg : Icc s (1:ℝ) ⊆ Icc (1/2) (3/2) :=
      fun x hx => ⟨s0.trans hx.1,hx.2.trans (by norm_num)⟩
    obtain ⟨t,ht,law⟩ := exists_hasDerivAt_eq_slope f f' lt
      (fun x hx => (der x (seg hx)).continuousAt.continuousWithinAt)
      (fun x hx => der x (seg ⟨hx.1.le,hx.2.le⟩))
    obtain ⟨t0,t1⟩ := seg ⟨ht.1.le,ht.2.le⟩
    have e := (eq_div_iff (sub_ne_zero.mpr lt.ne')).mp law
    refine ⟨t,t0,t1,?_,?_⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le), abs_of_nonpos (sub_nonpos.mpr lt.le)]
      linarith [ht.1]
    · linarith only [e]
  · subst s
    exact ⟨1,by norm_num,by norm_num,by simp,by simp⟩
  · have seg : Icc (1:ℝ) s ⊆ Icc (1/2) (3/2) :=
      fun x hx => ⟨(by norm_num : (1/2:ℝ) ≤ 1).trans hx.1,hx.2.trans s1⟩
    obtain ⟨t,ht,law⟩ := exists_hasDerivAt_eq_slope f f' gt
      (fun x hx => (der x (seg hx)).continuousAt.continuousWithinAt)
      (fun x hx => der x (seg ⟨hx.1.le,hx.2.le⟩))
    obtain ⟨t0,t1⟩ := seg ⟨ht.1.le,ht.2.le⟩
    refine ⟨t,t0,t1,?_,((eq_div_iff (sub_ne_zero.mpr gt.ne')).mp law).symm⟩
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le),abs_of_nonneg (sub_nonneg.mpr gt.le)]
    linarith [ht.2]

private theorem at_one (j : ℕ) : Φ j 1=P j := by simp [Φ]

/-- A common numerical remainder for the linear Taylor approximation of derivatives
of orders zero through four. -/
theorem derivative_taylor {j : ℕ} (hj : j ≤ 4) {s : ℝ} (s0 : 1/2 ≤ s) (s1 : s ≤ 3/2) :
    |Φ j s-P j-P (j+1)*(s-1)| ≤ 2048 * |s-1|^2 := by
  have deriv (i : ℕ) (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) (3/2)) :
      HasDerivAt (Φ i) (Φ (i+1) t) t := hasDerivAt_Φ i ((by norm_num : (0:ℝ) < 1/2).trans_le ht.1)
  obtain ⟨u,u0,u1,us,eq⟩ := mvt_one s0 s1 (deriv j)
  obtain ⟨v,v0,_,vu,eq'⟩ := mvt_one u0 u1 (deriv (j+1))
  have raw : Φ j s-P j-P (j+1)*(s-1)=Φ (j+2) v*(u-1)*(s-1) := by
    have a : Φ j s-P j=Φ (j+1) u*(s-1) := by simpa only [at_one] using eq
    have b : Φ (j+1) u-P (j+1)=Φ (j+2) v*(u-1) := by simpa only [at_one,Nat.add_assoc] using eq'
    rw [a,← sub_mul,b]
  rw [raw,abs_mul,abs_mul]
  calc
    _ ≤ (2048 * |s-1|) * |s-1| := mul_le_mul_of_nonneg_right
      (mul_le_mul (abs_six_bound hj v0) us (abs_nonneg _) (by norm_num)) (abs_nonneg _)
    _ = _ := by ring

/-- The order-j Taylor polynomial left after j differentiations of the polynomial
through total degree n+1 at the point 1. -/
noncomputable def poly (n j : ℕ) (s : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (n+2-j), (P (j+t)/(t.factorial:ℝ))*(s-1)^t

private theorem deriv_poly {n j : ℕ} (hn : n ≤ 4) (hj : j ≤ n) (s : ℝ) :
    HasDerivAt (poly n j) (poly n (j+1) s) s := by
  have h (t : ℕ) : HasDerivAt (fun x : ℝ => (P (j+t)/(t.factorial:ℝ))*(x-1)^t)
      ((P (j+t)/(t.factorial:ℝ))*((t:ℝ)*(s-1)^(t-1))) s := by
    simpa using (((hasDerivAt_id s).sub_const 1).pow t).const_mul (P (j+t)/(t.factorial:ℝ))
  have hsum := HasDerivAt.fun_sum (u := Finset.range (n+2-j)) (fun t _ => h t)
  refine hsum.congr_deriv ?_
  interval_cases n <;> interval_cases j <;>
    norm_num [poly,Finset.sum_range_succ,P,Nat.factorial] <;> ring

noncomputable def residual (n j : ℕ) (s : ℝ) : ℝ := Φ j s-poly n j s

private theorem deriv_residual {n j : ℕ} (hn : n ≤ 4) (hj : j ≤ n) {s : ℝ} (s0 : 0 < s) :
    HasDerivAt (residual n j) (residual n (j+1) s) s :=
  (hasDerivAt_Φ j s0).sub (deriv_poly hn hj s)

private theorem final_residual {n : ℕ} (hn : n ≤ 4) {s : ℝ} (s0 : 1/2 ≤ s) (s1 : s ≤ 3/2) :
    |residual n n s| ≤ 2048*|s-1|^2 := by
  have e : poly n n s = P n + P (n+1)*(s-1) := by
    unfold poly
    rw [show n+2-n=2 by omega]
    norm_num [Finset.sum_range_succ,Nat.factorial]
  unfold residual
  rw [e]
  simpa only [sub_sub] using derivative_taylor hn s0 s1

/-- The mixed divided difference of a function of the sum of the two axes. -/
noncomputable def mixedDD (f : ℝ → ℝ) (A B : Fin 3 → ℝ) (k l : Fin 3) : ℝ :=
  dd k (fun u => dd l (fun v => f (u+v)) B) A

/-- A divided difference obeys the derivative bound scaled by its factorial. -/
private theorem dd_seq_bound (f : ℕ → ℝ → ℝ) (X : Fin 3 → ℝ) (k : Fin 3)
    (h01 : X 0 < X 1) (h12 : X 1 < X 2)
    (der : ∀ i < k.val, ∀ t ∈ Icc (X 0) (X 2), HasDerivAt (f i) (f (i+1) t) t)
    {C : ℝ} (hC : ∀ t ∈ Icc (X 0) (X 2), |f k.val t| ≤ C) :
    |dd k (f 0) X| ≤ C/fct k := by
  fin_cases k
  · simpa [dd,fct] using hC (X 0) ⟨le_rfl,(h01.trans h12).le⟩
  · have h := dd1_bounds (h:=f 0) (h':=f 1) h01
      (fun t ht => der 0 (by decide) t ⟨ht.1,ht.2.trans h12.le⟩)
      (fun t ht => abs_le.mp (hC t ⟨ht.1,ht.2.trans h12.le⟩))
    change |dd1 (f 0) (X 0) (X 1)| ≤ C/fct 1
    rw [show fct 1=1 by rfl,div_one]
    exact abs_le.mpr h
  · have h := dd2_bounds (h:=f 0) (h':=f 1) (h'':=f 2) h01 h12
      (fun t ht => der 0 (by decide) t ht) (fun t ht => der 1 (by decide) t ht)
      (fun t ht => abs_le.mp (hC t ht))
    change |dd2 (f 0) (X 0) (X 1) (X 2)| ≤ C/fct 2
    rw [show fct 2=2 by rfl]
    exact abs_le.mpr ⟨by linarith only [h.1],h.2⟩

private theorem dd_param_deriv (f f' : ℝ → ℝ → ℝ) (B : Fin 3 → ℝ) (l : Fin 3) (u : ℝ)
    (der : ∀ j, HasDerivAt (fun t => f t (B j)) (f' u (B j)) u) :
    HasDerivAt (fun t => dd l (f t) B) (dd l (f' u) B) u := by
  fin_cases l
  · exact der 0
  · exact ((der 1).sub (der 0)).div_const (B 1 - B 0)
  · exact ((((der 2).sub (der 1)).div_const (B 2 - B 1)).sub
      (((der 1).sub (der 0)).div_const (B 1 - B 0))).div_const (B 2 - B 0)

/-- The mixed Newton entry tracks the local Taylor polynomial even when two nodes
are arbitrarily close. The bound involves their enclosing interval only. -/
theorem mixed_residual_bound (A B : Fin 3 → ℝ) (oa : StrictMono A) (ob : StrictMono B)
    (k l : Fin 3) {ε : ℝ} (εh : ε ≤ 1/2)
    (small : ∀ u ∈ Icc (A 0) (A 2), ∀ v ∈ Icc (B 0) (B 2), |u+v-1| ≤ ε) :
    |mixedDD (residual (k.val+l.val) 0) A B k l| ≤ 2048*ε^2 := by
  let n := k.val+l.val
  have n4 : n ≤ 4 := by dsimp [n]; omega
  have aval (i : Fin 3) : A i ∈ Icc (A 0) (A 2) :=
    ⟨oa.monotone (Fin.zero_le _),oa.monotone (Fin.le_last _)⟩
  have bval (i : Fin 3) : B i ∈ Icc (B 0) (B 2) :=
    ⟨ob.monotone (Fin.zero_le _),ob.monotone (Fin.le_last _)⟩
  have eps0 : 0 ≤ ε := (abs_nonneg _).trans (small (A 0) (aval 0) (B 0) (bval 0))
  have boxes (u : ℝ) (hu : u ∈ Icc (A 0) (A 2)) (v : ℝ) (hv : v ∈ Icc (B 0) (B 2)) :
      1/2 ≤ u+v ∧ u+v ≤ 3/2 := by
    have z := abs_le.mp (small u hu v hv)
    constructor <;> linarith only [z.1,z.2,εh]
  let R (i : ℕ) (u : ℝ) := dd l (fun v => residual n i (u+v)) B
  have inside (u : ℝ) (hu : u ∈ Icc (A 0) (A 2)) :
      |R k.val u| ≤ (2048*ε^2)/fct l := by
    apply dd_seq_bound (fun j v => residual n (k.val+j) (u+v)) B l
      (ob (by decide)) (ob (by decide))
    · intro j hj v hv
      have jn : k.val+j ≤ n := by dsimp [n]; omega
      exact (deriv_residual n4 jn ((by norm_num : (0:ℝ) < 1/2).trans_le (boxes u hu v hv).1)).comp_const_add u v
    · intro v hv
      have b := boxes u hu v hv
      exact (final_residual n4 b.1 b.2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (small u hu v hv) 2) (by norm_num))
  have outer := dd_seq_bound R A k (oa (by decide)) (oa (by decide))
    (fun j hj u hu => dd_param_deriv (fun u v => residual n j (u+v))
        (fun u v => residual n (j+1) (u+v)) B l u
        (fun i => (deriv_residual n4 (by dsimp [n]; omega)
           ((by norm_num : (0:ℝ) < 1/2).trans_le (boxes u hu (B i) (bval i)).1)).comp_add_const u (B i)))
    inside
  have f1 (i : Fin 3) : 1 ≤ fct i := by fin_cases i <;> norm_num [fct]
  have C0 : 0 ≤ 2048*ε^2 := by positivity
  have tight : (2048*ε^2/fct l)/fct k ≤ 2048*ε^2 :=
    (div_le_self (div_nonneg C0 (fct_pos l).le) (f1 k)).trans (div_le_self C0 (f1 l))
  exact outer.trans tight

#print axioms derivative_taylor
#print axioms mixed_residual_bound

end OMA.SemiMagicCubes.WholeSquarePolarTaylor
