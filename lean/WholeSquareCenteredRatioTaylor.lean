import WholeSquareCenteredRatioAverages
import WholeSquareDetRatioConfluent

namespace OMA.SemiMagicCubes.WholeSquareCenteredRatio

open RootDeterminantUpper WholeSquareDetRatio Set

private theorem secant {f f' : ℝ → ℝ} {a b x y : ℝ}
    (der : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ∃ t ∈ Icc a b, f y-f x=(y-x)*f' t := by
  have one {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (lt : u < v) :
      ∃ t ∈ Icc a b, f v-f u=(v-u)*f' t := by
    obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f f' lt
      (fun z hz => (der z ⟨hu.1.trans hz.1,hz.2.trans hv.2⟩).continuousAt.continuousWithinAt)
      (fun z hz => der z ⟨hu.1.trans hz.1.le,hz.2.le.trans hv.2⟩)
    refine ⟨t,⟨hu.1.trans ht.1.le,ht.2.le.trans hv.2⟩,?_⟩
    rw [eq,mul_comm,div_mul_cancel₀ _ (sub_pos.mpr lt).ne']
  rcases lt_trichotomy x y with h | h | h
  · exact one hx hy h
  · subst y
    exact ⟨x,hx,by ring⟩
  · obtain ⟨t,ht,e⟩ := one hy hx h
    exact ⟨t,ht,by linear_combination -e⟩

private theorem linear_remainder {f f' f'' : ℝ → ℝ} {a b x y M : ℝ}
    (der : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (der' : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (mag : ∀ t ∈ Icc a b, |f'' t| ≤ M)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f y-(f x+f' x*(y-x))| ≤ M*(b-a)^2 := by
  obtain ⟨t,ht,ht'⟩ := secant der hx hy
  obtain ⟨w,hw,hw'⟩ := secant der' hx ht
  have e : f y-(f x+f' x*(y-x))=(y-x)*((t-x)*f'' w) := by
    linear_combination ht'+(y-x)*hw'
  have xy : |y-x| ≤ b-a := abs_le.mpr ⟨by linarith [hx.2,hy.1],by linarith [hx.1,hy.2]⟩
  have xt : |t-x| ≤ b-a := abs_le.mpr ⟨by linarith [hx.2,ht.1],by linarith [hx.1,ht.2]⟩
  rw [e,abs_mul,abs_mul]
  calc
    _ ≤ (b-a)*((b-a)*M) :=
      mul_le_mul xy (mul_le_mul xt (mag w hw) (abs_nonneg _) (by linarith [hx.1,hx.2]))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith [hx.1,hx.2])
    _ = _ := by ring

private theorem jet_of_coeff (n : ℕ) {M s : ℝ} (hM : 2 ≤ M) (coeff : |P n| ≤ M)
    (hs : s ∈ Icc (1 : ℝ) 8) : |Φ n s| ≤ M := by
  have pos : 0 < s := (by norm_num : (0 : ℝ)<1).trans_le hs.1
  cases n with
  | zero =>
    rw [abs_of_pos (root_pos pos)]
    have hi : Φ 0 s ≤ 2 := by
      apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).le_iff_le.mp
      rw [root_cube pos]
      norm_num
      exact hs.2
    linarith
  | succ k =>
    obtain ⟨powpos,powbound⟩ := Φ_scale (m := 1) (by norm_num) hs.1 k
    unfold Φ
    rw [abs_mul,abs_of_pos powpos]
    have h := mul_le_mul_of_nonneg_left (powbound.trans_eq (Real.one_rpow _)) (abs_nonneg (P (k+1)))
    linarith only [h,coeff]

/-- All six derivatives needed for the two-axis error, on the normalized cube interval. -/
theorem jet_bound (n : ℕ) (hn : n ≤ 6) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 8) :
    |Φ n s| ≤ 20 :=
  jet_of_coeff n (by norm_num) (by interval_cases n <;> norm_num [P]) hs

theorem jet_bound_four (n : ℕ) (hn : n ≤ 4) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 8) :
    |Φ n s| ≤ 2 :=
  jet_of_coeff n le_rfl (by interval_cases n <;> norm_num [P]) hs

private theorem shifted_der {A : Fin 3 → ℝ} (u : ℝ)
    (domain : ∀ t ∈ Icc (A 0) (A 2), u+t ∈ Icc (1 : ℝ) 8) (n t)
    (ht : t ∈ Icc (A 0) (A 2)) :
    HasDerivAt (fun t => Φ n (u+t)) (Φ (n+1) (u+t)) t := by
  have pos : 0 < u+t := (by norm_num : (0 : ℝ)<1).trans_le (domain t ht).1
  exact (hasDerivAt_Φ n pos).comp_const_add u t

theorem phi_average_error (k : Fin 3) {A : Fin 3 → ℝ} (ha : StrictMono A) (n : ℕ) (u : ℝ)
    (hn : n+k.val ≤ 4) (domain : ∀ t ∈ Icc (A 0) (A 2), u+t ∈ Icc (1 : ℝ) 8) :
    |average k (fun t => Φ n (u+t)) A-Φ (n+k.val) (u+mean A)/fct k| ≤
      20*(A 2-A 0)^2/fct k := by
  have der (p t) (ht : t ∈ Icc (A 0) (A 2)) :
      HasDerivAt (fun t => Φ (n+p) (u+t)) (Φ (n+(p+1)) (u+t)) t := by
    simpa only [Nat.add_assoc] using shifted_der u domain (n+p) t ht
  refine average_error k ha (fun p t => Φ (n+p) (u+t)) der
    (Φ (n+k.val) (u+mean A)) (Φ (n+(k.val+1)) (u+mean A))
    (20*(A 2-A 0)^2) (fun t ht => ?_)
  exact linear_remainder (der k.val) (der (k.val+1))
    (fun s hs => jet_bound (n+(k.val+1+1)) (by omega) (domain s hs)) (mean_mem ha) ht

theorem phi_average_bound (k : Fin 3) {A : Fin 3 → ℝ} (ha : StrictMono A) (n : ℕ) (u : ℝ)
    (hn : n+k.val ≤ 4) (domain : ∀ t ∈ Icc (A 0) (A 2), u+t ∈ Icc (1 : ℝ) 8) :
    |average k (fun t => Φ n (u+t)) A| ≤ 2/fct k := by
  have der (p t) (ht : t ∈ Icc (A 0) (A 2)) :
      HasDerivAt (fun t => Φ (n+p) (u+t)) (Φ (n+(p+1)) (u+t)) t := by
    simpa only [Nat.add_assoc] using shifted_der u domain (n+p) t ht
  have b := average_bounds k ha (fun p t => Φ (n+p) (u+t)) der
    (fun t ht => abs_le.mp (jet_bound_four (n+k.val) hn (domain t ht)))
  apply abs_le.mpr
  simpa only [neg_div,Nat.add_zero] using b

theorem average_deriv (k : Fin 3) (n : ℕ) (A : Fin 3 → ℝ) {u : ℝ}
    (pos : ∀ i, 0 < u+A i) :
    HasDerivAt (fun u => average k (fun v => Φ n (u+v)) A)
      (average k (fun v => Φ (n+1) (u+v)) A) u := by
  have d (i : Fin 3) : HasDerivAt (fun u => Φ n (u+A i)) (Φ (n+1) (u+A i)) u :=
    (hasDerivAt_Φ n (pos i)).comp_add_const u (A i)
  have diff (i j : Fin 3) := ((d j).sub (d i)).div_const (A j-A i)
  fin_cases k
  · exact (((d 0).add (d 1)).add (d 2)).div_const 3
  · exact (((diff 0 1).add (diff 0 2)).add (diff 1 2)).div_const 3
  · exact ((diff 1 2).sub (diff 0 1)).div_const (A 2-A 0)

#print axioms phi_average_error
#print axioms phi_average_bound

end OMA.SemiMagicCubes.WholeSquareCenteredRatio
