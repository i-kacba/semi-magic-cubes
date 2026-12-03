import WholeSquareRootPairSieveBridge

/-! An unbounded family of scalar gap data with both gap sums and bounded
full prime powers. Only the gap data are scalar integers in this model. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPairSieve.SmoothControl

open scoped BigOperators

def left (t : ℤ) : ℤ := (t-17)*(t-4)*(t+9)
def right (t : ℤ) : ℤ := (t-9)*(t+4)*(t+17)
def outer (t : ℤ) : ℤ := 2*t*(t-11)*(t+11)

theorem gap_sum (t : ℤ) : left t+right t=outer t := by
  unfold left right outer
  ring

private def axis (t : ℤ) : ℤ := left t * right t * outer t

def gapProduct (n : ℤ) : ℤ := axis n * axis (n+100)

private def offset : Fin 18 → ℤ :=
  ![-17,-4,9,-9,4,17,0,-11,11,83,96,109,91,104,117,100,89,111]

private theorem offset_bounds (i : Fin 18) : -17 ≤ offset i ∧ offset i ≤ 117 := by
  revert i
  decide +kernel

private theorem offset_injective : Function.Injective offset := by decide +kernel

private theorem factored (n : ℤ) : gapProduct n = 4*(∏ i : Fin 18, (n+offset i)) := by
  simp [gapProduct, axis, left, right, outer, offset, Fin.prod_univ_succ]
  ring

private theorem layer_pos {n : ℤ} (hn : 1000 ≤ n) (i : Fin 18) :
    0 < n+offset i := by have := (offset_bounds i).1; omega

private theorem large_prime_power {n : ℤ} (hn : 1000 ≤ n) {p e : ℕ} (hp : p.Prime)
    (large : 134 < p) (dv : (p : ℤ)^e ∣ gapProduct n) : (p : ℤ)^e ≤ 2*n := by
  by_cases ez : e=0
  · simp [ez]; omega
  have zp : (134 : ℤ)<p := by exact_mod_cast large
  have pp := Nat.prime_iff_prime_int.mp hp
  have f : (p : ℤ)^1 ∣ (p : ℤ)^e := pow_dvd_pow _ (by omega)
  have h : (p : ℤ) ∣ gapProduct n := by simpa only [pow_one] using f.trans dv
  have n4 : ¬ (p : ℤ) ∣ 4 := fun d => by have := Int.le_of_dvd (by decide : (0:ℤ)<4) d; omega
  rw [factored] at h dv
  have hs := (pp.dvd_or_dvd h).resolve_left n4
  obtain ⟨i,hi,di⟩ := (pp.dvd_finsetProd_iff _).mp hs
  let others := (Finset.univ : Finset (Fin 18)).erase i
  have only_hit (j : Fin 18) (ne : j ≠ i) : ¬ (p : ℤ) ∣ n+offset j := by
    intro dj
    have d := dvd_sub dj di
    rw [add_sub_add_left_eq_sub] at d
    have nonzero : offset j-offset i ≠ 0 := sub_ne_zero.mpr (fun x => ne (offset_injective x))
    have dabs : (p : ℤ) ∣ |offset j-offset i| := by simpa only [dvd_abs] using d
    have m := Int.le_of_dvd (abs_pos.mpr nonzero) dabs
    have lo := offset_bounds i
    have hi := offset_bounds j
    have up : |offset j-offset i| ≤ 134 := abs_le.mpr ⟨by omega,by omega⟩
    omega
  have nprod : ¬ (p : ℤ) ∣ ∏ j ∈ others, (n+offset j) := by
    intro d
    obtain ⟨j,hj,e⟩ := (pp.dvd_finsetProd_iff _).mp d
    exact only_hit j (Finset.mem_erase.mp hj).1 e
  have fac : (∏ j ∈ others, (n+offset j))*(n+offset i) = ∏ j : Fin 18, (n+offset j) :=
    Finset.prod_erase_mul _ _ hi
  rw [← fac,← mul_assoc] at dv
  have no : ¬ (p : ℤ) ∣ 4*(∏ j ∈ others, (n+offset j)) :=
    fun d => (pp.dvd_or_dvd d).elim n4 nprod
  have dt := ((pp.coprime_iff_not_dvd.mpr no).pow_left).dvd_of_dvd_mul_left dv
  have le := Int.le_of_dvd (layer_pos hn i) dt
  have hi := (offset_bounds i).2
  omega

private def modulus : ℤ := (Nat.factorial 134 : ℤ)^210

private theorem modulus_pos : 0 < modulus := by
  unfold modulus
  have hp : (0 : ℤ)<(Nat.factorial 134 : ℤ) := by exact_mod_cast Nat.factorial_pos 134
  positivity

private theorem product_mod {m a b : ℤ} (h : a ≡ b [ZMOD m]) :
    gapProduct a ≡ gapProduct b [ZMOD m] := by
  have u {x y : ℤ} (f : x ≡ y [ZMOD m]) : axis x ≡ axis y [ZMOD m] := by
    unfold axis left right outer
    exact (((f.sub (Int.ModEq.refl 17)).mul (f.sub (Int.ModEq.refl 4))).mul
      (f.add (Int.ModEq.refl 9))).mul
      (((f.sub (Int.ModEq.refl 9)).mul (f.add (Int.ModEq.refl 4))).mul
        (f.add (Int.ModEq.refl 17))) |>.mul
      ((((Int.ModEq.refl 2).mul f).mul (f.sub (Int.ModEq.refl 11))).mul
        (f.add (Int.ModEq.refl 11)))
  exact (u h).mul (u (h.add (Int.ModEq.refl 100)))

private theorem small_prime_power {n : ℤ} (hn : (134 : ℤ)^210 ≤ 2*n)
    (prog : (1000 : ℤ) ≡ n [ZMOD modulus]) {p e : ℕ} (hp : p.Prime) (small : p ≤ 134)
    (dv : (p : ℤ)^e ∣ gapProduct n) : (p : ℤ)^e ≤ 2*n := by
  have pp : (2 : ℤ)≤p := by exact_mod_cast hp.two_le
  have p21 : (p : ℤ)^210 ∣ modulus := by
    unfold modulus
    apply pow_dvd_pow_of_dvd
    exact_mod_cast Nat.dvd_factorial hp.pos small
  have depth : e<210 := by
    by_contra! h
    have dn := (pow_dvd_pow (p : ℤ) h).trans dv
    have dm := ((product_mod prog).of_dvd p21).dvd_iff.mpr dn
    have pos : 0 < gapProduct 1000 := by norm_num [gapProduct,axis,left,right,outer]
    have cap : gapProduct 1000 < 2^210 := by norm_num [gapProduct,axis,left,right,outer]
    have up := Int.le_of_dvd pos dm
    exact cap.not_ge ((pow_le_pow_left₀ (by decide : (0:ℤ)≤2) pp 210).trans up)
  have pi : (p : ℤ) ≤ 134 := by exact_mod_cast small
  have p0 : (0 : ℤ)≤p := by omega
  exact (pow_le_pow_left₀ p0 pi e).trans ((pow_le_pow_right₀ (by decide : (1:ℤ)≤134) depth.le).trans hn)

private theorem product_floor {n : ℤ} (hn : 1000≤n) : n^18 ≤ 2^18*gapProduct n := by
  have lp : 0 ≤ ∏ i : Fin 18, (n+offset i) :=
    Finset.prod_nonneg (fun i _ => (layer_pos hn i).le)
  calc
    n^18 = ∏ _i : Fin 18, n := by simp
    _ ≤ ∏ i : Fin 18, 2*(n+offset i) := by
      apply Finset.prod_le_prod (fun _ _ => by omega)
      intro i _
      have := (offset_bounds i).1
      omega
    _ = 2^18*(∏ i : Fin 18, (n+offset i)) := by rw [Finset.prod_mul_distrib]; simp
    _ ≤ 2^18*gapProduct n := by
      rw [factored]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [lp]) (by decide)

private theorem outer_span {n : ℤ} (hn : 1000 ≤ n) : outer n+outer (n+100) < (2*n)^3 := by
  have e := pow_le_pow_left₀ (show 0≤10*(n+100) by omega)
    (show 10*(n+100)≤11*n by omega) 3
  have np := pow_pos (show 0<n by omega) 3
  unfold outer
  nlinarith only [e,np,hn]

private theorem fortieth {n : ℤ} (hn : 1000 ≤ n) (large_n : 2^31≤n) :
    (2*n)^40 < (gapProduct n)^3 := by
  have np : 0<n := by omega
  have grow : (2:ℤ)^94 < n^14 := calc
    _ < (2^31)^14 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by decide) large_n 14
  have low := pow_le_pow_left₀ (pow_nonneg np.le 18) (product_floor hn) 3
  apply (mul_lt_mul_iff_right₀ (show (0:ℤ)<2^54 by decide)).mp
  calc
    2^54*(2*n)^40 = 2^94*n^40 := by ring
    _ < n^14*n^40 := mul_lt_mul_of_pos_right grow (pow_pos np 40)
    _ = (n^18)^3 := by ring
    _ ≤ (2^18*gapProduct n)^3 := low
    _ = 2^54*(gapProduct n)^3 := by ring

private theorem exceeds_cap {n C : ℤ} (hn : 1000 ≤ n) (le : 2^31*C < n) :
    C*(2*n)^13 < gapProduct n := by
  have np : 0<n := by omega
  have z5 : n ≤ n^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1≤n by omega) (show (1:ℕ)≤5 by decide)
  apply (mul_lt_mul_iff_right₀ (show (0:ℤ)<2^18 by decide)).mp
  calc
    2^18*(C*(2*n)^13) = (2^31*C)*n^13 := by ring
    _ < n^5*n^13 := mul_lt_mul_of_pos_right (le.trans_le z5) (pow_pos np 13)
    _ = n^18 := by ring
    _ ≤ 2^18*gapProduct n := product_floor hn

/-- Both axes have positive integer gaps summing to less than `(2*n)^3`.
The degree-eighteen product exceeds any degree-thirteen bound even though
every full prime power dividing it is at most the height parameter `2*n`. -/
theorem smooth_gap_control (C : ℕ) : ∃ n : ℤ, 1000 ≤ n ∧
    (∀ t ∈ ({n,n+100} : Finset ℤ), 0 < left t ∧ 0 < right t ∧ left t+right t=outer t) ∧
    outer n+outer (n+100) < (2*n)^3 ∧ (2*n)^40 < (gapProduct n)^3 ∧
    (C : ℤ)*(2*n)^13 < gapProduct n ∧
    (∀ p e : ℕ, p.Prime → (p : ℤ)^e ∣ gapProduct n → (p : ℤ)^e ≤ 2*n) := by
  let k : ℤ := 134^210+2^31*(C+1)
  let n : ℤ := 1000+modulus*k
  have c0 : (0 : ℤ) ≤ C := Int.natCast_nonneg C
  have kp : 0 ≤ k := by dsimp [k]; positivity
  have k_le : k ≤ modulus*k := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ modulus by have := modulus_pos; omega) kp
  have hkn : k<n := by dsimp [n]; omega
  have hn : 1000≤n := by dsimp only [n]; linarith only [mul_nonneg modulus_pos.le kp]
  have prog : (1000 : ℤ) ≡ n [ZMOD modulus] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨k,by dsimp [n]; ring⟩
  have large_n : 2^31≤n := by dsimp [k] at hkn; linarith only [hkn,c0]
  have msize : (134 : ℤ)^210 ≤ 2*n := by dsimp [k] at hkn; linarith only [hkn,c0]
  refine ⟨n,hn,?_,outer_span hn,?_,?_,?_⟩
  · intro t ht
    have ht' : 1000≤t := by simp at ht; rcases ht with e|e <;> omega
    exact ⟨mul_pos (mul_pos (by omega) (by omega)) (by omega),
      mul_pos (mul_pos (by omega) (by omega)) (by omega),gap_sum t⟩
  · exact fortieth hn large_n
  · apply exceeds_cap hn
    dsimp [k] at hkn
    linarith only [hkn]
  · intro p e hp dv
    rcases le_or_gt p 134 with hs|hl
    · exact small_prime_power msize prog hp hs dv
    · exact large_prime_power hn hp hl dv

#print axioms gap_sum
#print axioms smooth_gap_control

end OMA.SemiMagicCubes.WholeSquareRootPairSieve.SmoothControl
