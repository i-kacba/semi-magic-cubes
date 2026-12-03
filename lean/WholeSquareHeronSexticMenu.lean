import WholeSquareUnitaryScaleLocal

/-! Complementary norm identities and arithmetic of the common Heron sextic class. -/
namespace OMA.SemiMagicCubes.WholeSquareHeronSexticMenu

open WholeSquareUnitaryCubes (I first second third)
open WholeSquareUnitaryScaleLocal (Grid pair corner trace localJ)

section Ring

variable {R : Type*} [CommRing R]

def chart (S a b c d : R) : Grid R :=
  ![![a,b,S-a-b], ![c,d,S-c-d], ![S-a-c,S-b-d,a+b+c+d-S]]

theorem chart_from_sums (m : Grid R) (S : R) (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) : m = chart S (m 0 0) (m 0 1) (m 1 0) (m 1 1) := by
  simp only [Fin.sum_univ_three] at rows cols
  funext i j
  fin_cases i <;> fin_cases j <;> simp [chart] <;> first
  | linear_combination rows 0
  | linear_combination rows 1
  | linear_combination cols 0
  | linear_combination cols 1
  | linear_combination rows 2 - cols 0 - cols 1

def D (m : Grid R) : R := -localJ m

theorem common_D (m : Grid R) (S : R) (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) (r c : I) :
    trace m r c ^ 2 - D m = 4 * corner m r c := by
  rw [chart_from_sums m S rows cols]
  fin_cases r <;> fin_cases c <;>
    simp [chart,trace,pair,corner,D,localJ,first,second,third] <;> ring

def fullProduct (m : Grid R) : R := ∏ i, ∏ j, m i j

def cross (m : Grid R) (r c : I) : R :=
  m (third r) (third c) * m (third r) (first c) * m (third r) (second c) *
    m (first r) (third c) * m (second r) (third c)

theorem complement (m : Grid R) (r c : I) : corner m r c * cross m r c = fullProduct m := by
  fin_cases r <;> fin_cases c <;>
    simp [cross,corner,pair,fullProduct,Fin.prod_univ_three,first,second,third] <;> ring

theorem row_product_square (m : Grid R) (r : I) :
    (∏ c, corner m r c) = (∏ j, pair m r j)^2 := by
  simp [corner,Fin.prod_univ_three,first,second]
  ring

theorem column_product_square (m : Grid R) (c : I) :
    (∏ r, corner m r c) = (∏ i, m i (first c)*m i (second c))^2 := by
  simp [corner,pair,Fin.prod_univ_three,first,second]
  ring

def crossTrace (S : R) (m : Grid R) (r k : I) : R :=
  let a := m (third r) (third k)
  let b := m (third r) (first k)
  let c := m (first r) (third k)
  let d := m (first r) (first k)
  (S-a) * ((S-a)*d + a*c - (S-a-b)*(S-c)) - 2*a*b*c

/-- Completing the same Heron quadratic at the complementary cell. -/
theorem cross_norm (m : Grid R) (S : R) (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) (r c : I) :
    crossTrace S m r c ^ 2 - (S-m (third r) (third c))^2 * D m =
      4*S*cross m r c := by
  rw [chart_from_sums m S rows cols]
  fin_cases r <;> fin_cases c <;>
    simp [crossTrace,cross,chart,trace,pair,corner,D,localJ,first,second,third] <;> ring

theorem reciprocal_norm (m : Grid R) (S : R) (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) (r c : I) :
    (trace m r c ^ 2-D m) * (crossTrace S m r c ^ 2-(S-m (third r) (third c))^2*D m) =
       16*S*fullProduct m := by
  rw [common_D m S rows cols r c, cross_norm m S rows cols r c, ← complement m r c]
  ring

def cubeTable (a : Grid R) : Grid R := fun i j => a i j ^ 3

theorem cube_corner (a : Grid R) (r c : I) : corner (cubeTable a) r c = (corner a r c)^3 := by
  simp [corner,pair,cubeTable,mul_pow]

theorem reciprocal_cubes (a : Grid R) (S : R) (rows : ∀ i, ∑ j, cubeTable a i j = S)
    (cols : ∀ j, ∑ i, cubeTable a i j = S) (r c : I) :
    (trace (cubeTable a) r c ^ 2-D (cubeTable a)) *
      (crossTrace S (cubeTable a) r c ^ 2-(S-a (third r) (third c)^3)^2*D (cubeTable a)) =
       16*S*(fullProduct a)^3 := by
  calc
    _ = 16*S*fullProduct (cubeTable a) := reciprocal_norm (cubeTable a) S rows cols r c
    _ = _ := by simp [fullProduct,Fin.prod_univ_three,cubeTable]; ring

theorem circulation (m : Grid R) (S : R) (rows : ∀ i, ∑ j, m i j = S)
    (cols : ∀ j, ∑ i, m i j = S) :
    m 0 1-m 1 0 = m 1 2-m 2 1 ∧ m 0 1-m 1 0 = m 2 0-m 0 2 := by
  simp only [Fin.sum_univ_three] at rows cols
  exact ⟨by linear_combination cols 1 - rows 1, by linear_combination rows 0 - cols 0⟩

def permChart (S k b e c f : R) : Grid R :=
  chart S (S-k*(b+e)) (k*b) (k*c) (S-k*(c+f))

def leadingCross (b e c f : R) : R := (c-b)*(b*f-c*e)-e*f*(b+c)
def higherCross (b e c f : R) : R :=
  (b*f-c*e)^2+2*e*f*(c*(b+e)+b*(c+f))+(e*f)^2

theorem permutation_expansion (S k b e c f : R) :
    D (permChart S k b e c f) =
      k^2*(S*(c-b))^2+2*k^3*S*leadingCross b e c f+k^4*higherCross b e c f := by
  simp [permChart,chart,trace,pair,corner,D,localJ,first,second,third,leadingCross,higherCross]
  ring

theorem permutation_depth (S k b e c f : R) :
    k^3 ∣ D (permChart S k b e c f)-(S*k*(c-b))^2 := by
  refine ⟨2*S*leadingCross b e c f+k*higherCross b e c f, ?_⟩
  rw [permutation_expansion]
  ring

theorem symmetric_leading (b e f : R) : leadingCross b e b f = -2*b*e*f := by
  simp [leadingCross]
  ring

theorem at_sum_zero (a b c d : R) : D (chart 0 a b c d) = (a*d-b*c)^2 := by
  simp [chart,trace,pair,corner,D,localJ,first,second,third]
  ring

end Ring

section Field

variable {F : Type*} [Field F]

/-- The residue squares on the unit part of the Heron boundary. -/
theorem open_products_square (a : Grid F) (S : F)
    (rows : ∀ i, ∑ j, cubeTable a i j = S) (cols : ∀ j, ∑ i, cubeTable a i j = S)
    (h2 : (2:F)≠0) (hD : D (cubeTable a)=0) (r c : I)
    (hP : corner a r c ≠ 0) (hA : fullProduct a ≠ 0) :
    (∃ v : F, v^2 = corner a r c) ∧ (∃ v : F, v^2 = S*fullProduct a) := by
  have h := common_D (cubeTable a) S rows cols r c
  rw [hD, sub_zero, cube_corner] at h
  have hh := reciprocal_cubes a S rows cols r c
  simp only [hD, mul_zero, sub_zero] at hh
  have h4 : (4:F)≠0 := by
    have e : (4:F) = 2*2 := by ring
    rw [e]
    exact mul_ne_zero h2 h2
  refine ⟨⟨trace (cubeTable a) r c/(2*corner a r c), ?_⟩,
    ⟨trace (cubeTable a) r c*crossTrace S (cubeTable a) r c/(4*fullProduct a), ?_⟩⟩
  · rw [div_pow,h]
    apply (div_eq_iff (pow_ne_zero _ (mul_ne_zero h2 hP))).mpr
    ring
  · rw [div_pow,mul_pow,hh]
    apply (div_eq_iff (pow_ne_zero _ (mul_ne_zero h4 hA))).mpr
    ring

def zeroChart (u t : F) : Grid F :=
  ![![0,u,1-u],![1-t,(1-u)*t,u*t],![t,(1-u)*(1-t),u*(1-t)]]

theorem zero_normal (b c d : F) (h : D (chart 1 0 b c d) = 0) :
    chart 1 0 b c d = zeroChart b (1-c) := by
  have e : (d-(1-b)*(1-c))^2 = 0 := by
    convert h using 1
    simp [chart,trace,pair,corner,D,localJ,first,second,third]
    ring
  have hd := sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  rw [hd]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [chart,zeroChart] <;> ring

theorem cross_unit_scale {S a b x y z : F} (hs : S≠0) (ha : a≠0) (hb : b≠0)
    (hx : x^3=S*a) (hy : y^3=S*b) (hz : z^3=S*a*b) : (x*y/z)^3=S := by
  have hnon : z≠0 := by
    intro e
    exact (mul_ne_zero (mul_ne_zero hs ha) hb) (by simpa [e] using hz.symm)
  rw [div_pow,mul_pow,hx,hy]
  apply (div_eq_iff (pow_ne_zero _ hnon)).mpr
  rw [hz]
  ring

noncomputable def unitCount (m : Grid F) : ℕ := by
  classical
  exact ∑ i, ∑ j, if m i j = 0 then 0 else 1

theorem zero_counts [DecidableEq F] (u t : F) : unitCount (zeroChart u t) =
    if (u=0 ∨ u=1) ∧ (t=0 ∨ t=1) then 3 else
      if (u=0 ∨ u=1) ∨ (t=0 ∨ t=1) then 5 else 8 := by
  classical
  by_cases hu0 : u=0 <;> by_cases hu1 : u=1 <;> by_cases ht0 : t=0 <;> by_cases ht1 : t=1 <;>
    simp_all [unitCount,zeroChart,Fin.sum_univ_three,sub_eq_zero,eq_comm (a := (1:F))]

end Field

theorem digit_crt (n : ℕ) : (3*(n%2)+4*(n%3))%6 = n%6 := by omega

theorem tame_digit (n : ℕ) : 2*(n%6)<12 ∧ (2*(n%6)=0 ↔ 6 ∣ n) := by omega

theorem support_product_bound (S : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ S, 1 ≤ p) (he : ∀ p ∈ S, e p < 6) :
    (∏ p ∈ S, p^(e p)) ≤ (∏ p ∈ S, p)^5 := by
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro p hp'
  exact Nat.pow_le_pow_right (hp p hp') (by have := he p hp'; omega)

theorem wild_digits_bound {a b : ℕ} (ha : a<6) (hb : b<6) :
    2^a*3^b ≤ 6^5 := by
  calc
    _ ≤ 2^5*3^5 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by decide

/-- The nonzero valuation digits are taken on the absolute integer representative. -/
noncomputable def sixthPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.factorization.support, p ^ (n.factorization p % 6)

noncomputable def liftScale (n : ℕ) : ℕ :=
  ∏ p ∈ n.factorization.support, p ^ (n.factorization p / 6)

theorem extract_sixth {n : ℕ} (hn : n ≠ 0) : n = sixthPart n * liftScale n ^ 6 := by
  unfold sixthPart liftScale
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine (Nat.prod_factorization_pow_eq_self hn).symm.trans ?_
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

def activePrimes (n : ℕ) : Finset ℕ := n.factorization.support.filter (fun p => n.factorization p % 6 ≠ 0)

theorem finite_menu_bound (n : ℕ) (T : Finset ℕ) (ht : ∀ p ∈ T, 5 ≤ p)
    (hn : ∀ p ∈ activePrimes n, 5 ≤ p → p ∈ T) :
    sixthPart n ≤ 6^5*(∏ p ∈ T, p)^5 := by
  let U := insert 2 (insert 3 T)
  have sub : activePrimes n ⊆ U := by
    intro p hp
    by_cases h : 5 ≤ p
    · simp [U, hn p hp h]
    · have h' : p ∈ n.primeFactors := by
        simpa using (Finset.mem_filter.mp hp).1
      have hpr := (Nat.mem_primeFactors.mp h').1
      have hl := hpr.two_le
      have he : p=2 ∨ p=3 := by
        have hfour : ¬ Nat.Prime 4 := by decide
        by_contra!
        have : p=4 := by omega
        exact hfour (this ▸ hpr)
      rcases he with rfl|rfl <;> simp [U]
  have part : sixthPart n = ∏ p ∈ activePrimes n, p ^ (n.factorization p % 6) := by
    unfold sixthPart
    symm
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro p hp hnp
    have hzero : n.factorization p % 6 = 0 := by
      by_contra h
      exact hnp (Finset.mem_filter.mpr ⟨hp,h⟩)
    simp [hzero]
  let e (p : ℕ) := if p ∈ activePrimes n then n.factorization p % 6 else 0
  have eqU : sixthPart n = ∏ p ∈ U, p ^ e p := by
    rw [part, ← Finset.prod_subset sub (f := fun p => p ^ e p) (by intro p _ h; simp [e,h])]
    apply Finset.prod_congr rfl
    intro p hp
    simp [e,hp]
  have h3 : 3 ∉ T := fun h => by have := ht 3 h; omega
  have h2 : (2:ℕ) ∉ insert 3 T := by
    intro h
    rcases Finset.mem_insert.mp h with e | h
    · omega
    · have := ht 2 h
      omega
  rw [eqU]
  calc
    _ ≤ (∏ p ∈ U, p)^5 := by
      apply support_product_bound U e
      · intro p hp
        simp only [U,Finset.mem_insert] at hp
        rcases hp with rfl | rfl | hp
        · decide
        · decide
        · have := ht p hp; omega
      · intro p _
        unfold e
        split_ifs <;> omega
    _ = _ := by
      simp [U,Finset.prod_insert,h2,h3,mul_pow]
      ring

theorem reciprocal_depth_budget {n s c A w : ℕ} (hw : w≤A)
    (direct : 3*w≤n) (reciprocal : s+3*(A-w)≤n+2*c) : s+3*A≤2*n+2*c := by
  omega

section Orders

variable {p : ℕ} [Fact p.Prime]

private theorem strict_order_sum {a b : ℤ} (ha : a ≠ 0)
    (hlt : padicValInt p a < padicValInt p b) :
    padicValInt p (a+b) = padicValInt p a := by
  let n := padicValInt p a
  have hb₁ : (p:ℤ)^(n+1) ∣ b := (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
  have ha₁ : ¬ (p:ℤ)^(n+1) ∣ a := by
    intro h
    rcases (padicValInt_dvd_iff _ _).mp h with h|h
    · exact ha h
    · omega
  have hs₁ : ¬ (p:ℤ)^(n+1) ∣ a+b := by
    intro h
    exact ha₁ (by simpa using dvd_sub h hb₁)
  have hsn : a+b ≠ 0 := by
    intro e
    exact hs₁ (e.symm ▸ dvd_zero _)
  have hs : (p:ℤ)^n ∣ a+b := dvd_add (padicValInt_dvd a)
    ((padicValInt_dvd_iff _ _).mpr (Or.inr (by omega)))
  have lo := ((padicValInt_dvd_iff _ _).mp hs).resolve_left hsn
  have hi : ¬ n+1 ≤ padicValInt p (a+b) := fun h =>
    hs₁ ((padicValInt_dvd_iff _ _).mpr (Or.inr h))
  omega

private theorem order_pow (a : ℤ) (k : ℕ) : padicValInt p (a^k) = k * padicValInt p a := by
  by_cases ha : a = 0
  · subst a
    cases k <;> simp [padicValInt]
  · induction k with
    | zero => simp [padicValInt]
    | succ k ih => rw [pow_succ, padicValInt.mul (pow_ne_zero _ ha) ha, ih, Nat.succ_mul]

/-- If one summand has lower order than the other, it supplies the even order of the square. -/
theorem square_lower_order {a b t : ℤ} (ha : a ≠ 0) (h : t^2=a+b)
    (hlt : padicValInt p a < padicValInt p b) : Even (padicValInt p a) := by
  have e := strict_order_sum ha hlt
  rw [← h, order_pow] at e
  exact ⟨padicValInt p t, by omega⟩

def depthCompatible (n w : ℕ) : Prop := (n<3*w → Even n) ∧ (3*w<n → Even w)

theorem mordell_depth {disc P t : ℤ} (hd : disc≠0) (hp : P≠0)
    (unit4 : padicValInt p (4:ℤ)=0) (h : t^2=disc+4*P^3) :
    depthCompatible (padicValInt p disc) (padicValInt p P) := by
  have h4 : 4*P^3≠0 := mul_ne_zero (by decide) (pow_ne_zero _ hp)
  have hv : padicValInt p (4*P^3)=3*padicValInt p P := by
    rw [padicValInt.mul (by decide : (4:ℤ) ≠ 0) (pow_ne_zero _ hp), unit4, zero_add, order_pow]
  constructor
  · intro hn
    exact square_lower_order hd h (by rwa [hv])
  · intro hn
    have hb := square_lower_order h4 (h.trans (add_comm _ _)) (by rwa [hv])
    rw [hv] at hb
    obtain ⟨k, hk⟩ := hb
    exact ⟨(padicValInt p P)/2, by omega⟩

theorem full_rectangle_depth (a : Grid ℤ) (S : ℤ)
    (rows : ∀ i, ∑ j, cubeTable a i j = S) (cols : ∀ j, ∑ i, cubeTable a i j = S)
    (hnz : ∀ i j, a i j ≠ 0) (hd : D (cubeTable a) ≠ 0)
    (unit4 : padicValInt p (4:ℤ) = 0) (r c : I) :
    depthCompatible (padicValInt p (D (cubeTable a))) (padicValInt p (corner a r c)) := by
  have hP : corner a r c ≠ 0 := by
    simp [corner,pair,hnz]
  have h := common_D (cubeTable a) S rows cols r c
  rw [cube_corner] at h
  exact mordell_depth (t := trace (cubeTable a) r c) hd hP unit4 (by linear_combination h)

end Orders

theorem unscaled_odd_digits {n w : ℕ} (h : depthCompatible n w) (hn : n=1 ∨ n=5) : w=0 := by
  unfold depthCompatible at h
  by_contra hw
  have hnge : 3*w ≤ n := by
    by_contra! hlt
    obtain ⟨k,hk⟩ := h.1 hlt
    omega
  have hwlt : 3*w < n := by omega
  obtain ⟨k,hk⟩ := h.2 hwlt
  omega

theorem unscaled_third_digit {w : ℕ} (h : depthCompatible 3 w) : w ≤ 1 := by
  by_contra! hlt
  obtain ⟨k,hk⟩ := h.1 (by omega)
  omega

theorem unscaled_fourth_digit {w : ℕ} (h : depthCompatible 4 w) : w ≠ 1 := by
  intro e
  obtain ⟨k,hk⟩ := h.2 (by omega)
  omega

def containsCell (r c i j : I) : Prop :=
  (i=first r ∨ i=second r) ∧ (j=first c ∨ j=second c)

theorem common_rectangle : ∀ i j k l : I, ∃ r c : I, containsCell r c i j ∧ containsCell r c k l := by
  unfold containsCell
  decide +kernel

#print axioms common_D
#print axioms complement
#print axioms row_product_square
#print axioms column_product_square
#print axioms cross_norm
#print axioms reciprocal_cubes
#print axioms circulation
#print axioms permutation_expansion
#print axioms permutation_depth
#print axioms symmetric_leading
#print axioms at_sum_zero
#print axioms open_products_square
#print axioms zero_normal
#print axioms zero_counts
#print axioms cross_unit_scale
#print axioms digit_crt
#print axioms tame_digit
#print axioms support_product_bound
#print axioms wild_digits_bound
#print axioms extract_sixth
#print axioms finite_menu_bound
#print axioms reciprocal_depth_budget
#print axioms mordell_depth
#print axioms full_rectangle_depth
#print axioms unscaled_odd_digits
#print axioms unscaled_third_digit
#print axioms unscaled_fourth_digit
#print axioms common_rectangle

end OMA.SemiMagicCubes.WholeSquareHeronSexticMenu
