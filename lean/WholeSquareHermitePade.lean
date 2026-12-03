import PrimitiveRootGrid
import WholeSquareWideEndpoint

/-! Denominator costs for simultaneous binomial approximation on a full cube grid. -/
namespace OMA.SemiMagicCubes.WholeSquareHermitePade

open ResearchClaims
open scoped BigOperators

abbrev I := Fin 3

def deficit (g : Grid ℤ) (i j : I) := g 2 2 ^ 3 - g i j ^ 3

private theorem fills_corner {g : Grid ℤ} (hg : SortedRootGrid g) :
    g 0 0 ^ 3 = g 0 1 ^ 3 + g 1 0 ^ 3 - g 1 1 ^ 3 := by
  have h := hg.2.2.2.2 1 1
  linarith only [h]

/-- The selected four targets give exactly the three independent offsets of
    the two rightmost columns. The three-target menu omitting `(0,2)` has rank two. -/
theorem block_offsets {g : Grid ℤ} (hg : SortedRootGrid g) :
    deficit g 1 1 = deficit g 1 2 + deficit g 2 1 ∧
    deficit g 0 1 = deficit g 0 2 + deficit g 2 1 := by
  have e := hg.2.2.2.2
  unfold deficit
  constructor
  · linear_combination -(e 1 1) + e 1 2 + e 2 1 - e 2 2
  · linear_combination e 2 1 - e 2 2

private theorem of_cube_dvd {C : ℕ} {x : ℤ} (hx : 0 ≤ x)
    (h : (C:ℤ)^3 ∣ x^3) : (C:ℤ) ∣ x := by
  have ex : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx
  have h' : C^3 ∣ x.natAbs^3 := by
    exact_mod_cast (show (C:ℤ)^3 ∣ (x.natAbs:ℤ)^3 by rwa [ex])
  have v := (Nat.pow_dvd_pow_iff (by decide : (3:ℕ) ≠ 0)).mp h'
  rw [← ex]
  exact_mod_cast v

/-- Exact common cubical cancellation for the three generators. Including the
dependent center reading adds no cancellation. -/
theorem right_block_content {g : Grid ℤ} (hg : SortedRootGrid g) (C : ℕ) :
    ((C:ℤ)^3 ∣ g 2 2^3 ∧ (C:ℤ)^3 ∣ deficit g 0 2 ∧
      (C:ℤ)^3 ∣ deficit g 1 2 ∧ (C:ℤ)^3 ∣ deficit g 2 1) ↔
      ∀ i j : I, j ≠ 0 → (C:ℤ) ∣ g i j := by
  constructor
  · rintro ⟨hz,ha,hb,hc⟩ i j hj
    apply of_cube_dvd (hg.2.1 i j).le
    have recover (i j : I) (h : (C:ℤ)^3 ∣ deficit g i j) :
        (C:ℤ)^3 ∣ g i j^3 := by
      have e : g i j^3 = g 2 2^3 - deficit g i j := by unfold deficit; ring
      rw [e]
      exact hz.sub h
    have h01 : (C:ℤ)^3 ∣ deficit g 0 1 := by rw [(block_offsets hg).2]; exact ha.add hc
    have h11 : (C:ℤ)^3 ∣ deficit g 1 1 := by rw [(block_offsets hg).1]; exact hb.add hc
    fin_cases j
    · exact (hj rfl).elim
    · fin_cases i
      · exact recover 0 1 h01
      · exact recover 1 1 h11
      · exact recover 2 1 hc
    · fin_cases i
      · exact recover 0 2 ha
      · exact recover 1 2 hb
      · exact hz
  · intro h
    have hz := pow_dvd_pow_of_dvd (h 2 2 (by decide)) 3
    have sub (i j : I) (hj : j ≠ 0) : (C:ℤ)^3 ∣ deficit g i j :=
      hz.sub (pow_dvd_pow_of_dvd (h i j hj) 3)
    exact ⟨hz,sub 0 2 (by decide),sub 1 2 (by decide),sub 2 1 (by decide)⟩

/-- Including the ninth cube prevents a common content on the two six-root blocks. -/
theorem block_coprime {g : Grid ℤ} (hg : SortedRootGrid g)
    (prim : PrimitiveRoots.Primitive g) {R C : ℕ}
    (hr : ∀ i j : I, i ≠ 0 → (R : ℤ) ∣ g i j)
    (hc : ∀ i j : I, j ≠ 0 → (C : ℤ) ∣ g i j) : R.Coprime C := by
  apply Nat.coprime_of_dvd
  intro p hp pr pc
  have pr' : (p : ℤ) ∣ (R : ℤ) := by exact_mod_cast pr
  have pc' : (p : ℤ) ∣ (C : ℤ) := by exact_mod_cast pc
  have row i j hi := pr'.trans (hr i j hi)
  have col i j hj := pc'.trans (hc i j hj)
  apply prim p hp
  intro i j
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst i
      subst j
      apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 3)
      rw [fills_corner hg]
      have a := dvd_pow (col 0 1 (by decide)) (by decide : 3 ≠ 0)
      have b := dvd_pow (row 1 0 (by decide)) (by decide : 3 ≠ 0)
      have c := dvd_pow (row 1 1 (by decide)) (by decide : 3 ≠ 0)
      exact (a.add b).sub c
    · exact col i j hj
  · exact row i j hi

/-- Two reduced block scales cannot both be smaller than the square root of the height. -/
theorem block_scale {Z R C qR qC : ℕ} (h : R.Coprime C)
    (hr : R * qR = Z) (hc : C * qC = Z) (zp : 0 < Z) : Z ≤ max qR qC ^ 2 := by
  have rd : R ∣ Z := ⟨qR, hr.symm⟩
  have cd : C ∣ Z := ⟨qC, hc.symm⟩
  have rc : R * C ≤ Z := Nat.le_of_dvd zp (h.mul_dvd_of_dvd_of_dvd rd cd)
  have e : (R * C) * (qR * qC) = Z * Z := by
    calc
      _ = (R * qR) * (C * qC) := by ring
      _ = _ := by rw [hr, hc]
  have zz : Z * Z ≤ Z * (qR * qC) := e.symm ▸ Nat.mul_le_mul_right _ rc
  calc
    Z ≤ qR * qC := Nat.le_of_mul_le_mul_left zz zp
    _ ≤ max qR qC ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (le_max_left ..) (le_max_right ..)

/-- A homogeneous denominator is multiplied by exactly the same factor as its offsets. -/
theorem separation_after_clearing {D d c x y X Y : ℝ} (cp : 0 < c)
    (hD : D = c*d) (hx : X = c*x) (hy : Y = c*y) (gap : D ≤ 100*|X-Y|) :
    d ≤ 100*|x-y| := by
  rw [hD, hx, hy, ← mul_sub, abs_mul, abs_of_pos cp] at gap
  exact le_of_mul_le_mul_left (by linarith only [gap]) cp

theorem interior_separation {p : WholeSquareWideEndpoint.Profile}
    (hp : p ∈ WholeSquareWideEndpoint.interior) {Z : ℝ} (Zp : 0 < Z)
    {i j k l : I} (ne : (i,j) ≠ (k,l)) :
    let g := WholeSquareWideEndpoint.realGrid p Z
    Z^3 ≤ 100*|g i j^3-g k l^3| := by
  let g := WholeSquareWideEndpoint.realGrid p Z
  change Z^3 ≤ 100*|g i j^3-g k l^3|
  have hc := WholeSquareWideEndpoint.interior_subset hp
  rw [WholeSquareWideEndpoint.realGrid_cube hc, WholeSquareWideEndpoint.realGrid_cube hc,
    ← mul_sub, abs_mul, abs_of_pos (pow_pos Zp 3)]
  have h := mul_lt_mul_of_pos_left (hp.2.2.2 i j k l ne) (pow_pos Zp 3)
  linarith only [h]

/-- Bennett's saddle on the branch cut has normalized displacement at most two. -/
theorem saddle_displacement {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (xp : 0 < x)
    (t : Fin (m+1) → ℝ) (tp : ∀ j, 0 < t j) (th : ∀ j, t j ≤ 2)
    (saddle : ∑ j, x/(x+t j) = 1) : x ≤ 2 := by
  have s : ∑ _j : Fin (m+1), x/(x+2) ≤ ∑ j, x/(x+t j) := by
    apply Finset.sum_le_sum
    intro j _
    exact div_le_div_of_nonneg_left xp.le (add_pos xp (tp j)) (by linarith only [th j])
  rw [saddle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  push_cast at s
  rw [← mul_div_assoc] at s
  have a : ((m : ℝ) + 1)*x ≤ x+2 := by
    simpa only [one_mul] using (div_le_iff₀ (show 0 < x+2 by positivity)).mp s
  have b : x ≤ (m : ℝ)*x := by exact le_mul_of_one_le_left xp.le (by exact_mod_cast hm)
  linarith only [a,b]

private theorem star_product {m : ℕ} {a b : ℝ} (ha : 0 ≤ a) (f : Fin m → ℝ)
    (h : ∀ j, a ≤ f j ∧ f j ≤ b) : a^m ≤ ∏ j, f j ∧ ∏ j, f j ≤ b^m := by
  constructor
  · simpa using (Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m => a)
      (g := f) (fun _ _ => ha) (fun j _ => (h j).1))
  · simpa using (Finset.prod_le_prod (s := Finset.univ) (f := f)
      (g := fun _ : Fin m => b) (fun j _ => ha.trans (h j).1) (fun j _ => (h j).2))

/-- The star products and the derivative use one fewer factor than the full
    arithmetic multiplier. The extra pairwise lcm therefore costs a full D. -/
theorem bennett_gate {m : ℕ} {D c1 c2 c3 c5 c8 : ℝ} (dp : 0 < D) (c8p : 0 < c8)
    (a : Fin m → ℝ)
    (star : ∀ j : Fin m, D/100 ≤ a j) (clearsStar : ∏ j, a j ≤ c1)
    (clearsPair : D/100 ≤ c2) (c3lo : 1 ≤ c3)
    (upper : c5 ≤ ((m : ℝ)+1)*(4*D)^m) (gate : c1*c2*c3 < c5*c8) :
    D < ((m : ℝ)+1) * 4^m * 100^(m+1) * c8 := by
  have d0 : 0 ≤ D/100 := by positivity
  have low : (D/100)^m ≤ c1 := by
    refine le_trans ?_ clearsStar
    simpa [div_pow] using (Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m => D/100)
      (g := a) (fun _ _ => d0) (fun j _ => star j))
  have b : (D/100)^(m+1) ≤ c1*c2*c3 := by
    rw [pow_succ]
    calc
      _ ≤ c1*c2 := mul_le_mul low clearsPair d0 ((pow_nonneg d0 _).trans low)
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg ((pow_nonneg d0 _).trans low)
        (d0.trans clearsPair)) c3lo
  have q := b.trans_lt (gate.trans_le (mul_le_mul_of_nonneg_right upper c8p.le))
  rw [div_pow, pow_succ D, mul_pow] at q
  have h := (div_lt_iff₀ (show 0 < (100:ℝ)^(m+1) by positivity)).mp q
  apply lt_of_mul_lt_mul_left _ (pow_nonneg dp.le m)
  calc
    D^m*D < (((m:ℝ)+1)*(4^m*D^m)*c8)*100^(m+1) := h
    _ = D^m * (((m:ℝ)+1)*4^m*100^(m+1)*c8) := by ring

/-- Uniform real upper bound for the saddle derivative from its star terms. -/
theorem derivative_budget {m : ℕ} {D : ℝ} {z : ℝ}
    (zlo : |z| ≤ 3*D) (a : Fin (m+1) → Fin m → ℝ) (ah : ∀ i j, |a i j| ≤ D) :
    ∑ i, ∏ j, |z-a i j| ≤ ((m : ℝ)+1)*(4*D)^m := by
  calc
    _ ≤ ∑ _i : Fin (m+1), (4*D)^m := by
      apply Finset.sum_le_sum
      intro i _
      apply (star_product (le_refl (0:ℝ)) _ (fun j => ⟨abs_nonneg _, ?_⟩)).2
      have h := abs_add_le z (-(a i j))
      rw [← sub_eq_add_neg, abs_neg] at h
      exact h.trans (by linarith only [zlo,ah i j])
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_add]

/-- A nonzero cleared row, even after any certified extra integer division,
    forces a lower bound for its analytic remainder. -/
theorem cleared_remainder {q B G R : ℝ} (qp : 0 < q) (Bp : 0 < B) (Gp : 0 < G)
    {L : ℤ} (nz : L ≠ 0) (hL : (L : ℝ) * G = q*B*R) : G ≤ q*B*|R| := by
  have hl : (1:ℝ) ≤ |(L:ℝ)| := by exact_mod_cast Int.one_le_abs nz
  rw [← abs_of_pos Gp, ← one_mul |G|]
  calc
    _ ≤ |(L:ℝ)| * |G| := mul_le_mul_of_nonneg_right hl (abs_nonneg _)
    _ = q*B*|R| := by rw [←abs_mul, hL, abs_mul, abs_of_pos (mul_pos qp Bp)]

/-- If the supplied analytic bound is used, this is the exact certificate
    that makes the cleared, divided integer too small to be nonzero. -/
theorem remainder_cutoff {q B G R C A D : ℝ} (qp : 0 < q) (Bp : 0 < B)
    (Gp : 0 < G) (dp : 0 < D) {r k : ℕ} {L : ℤ} (nz : L ≠ 0)
    (hL : (L : ℝ) * G = q*B*R)
    (rest : |R| ≤ C*A^k/D^(r*k)) : G*D^(r*k) ≤ q*B*C*A^k := by
  have h := (cleared_remainder qp Bp Gp nz hL).trans
    (mul_le_mul_of_nonneg_left rest (mul_pos qp Bp).le)
  rw [← mul_div_assoc] at h
  have s := (le_div_iff₀ (pow_pos dp _)).mp h
  linarith only [s]

/-- The prime-number cancellation in the cited multiplier is at most exponential
    with an absolute base, even at orders depending on the grid. -/
theorem selected_prime_product {k : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ 3*k) : ∏ p ∈ s, p ≤ 64^k := by
  calc
    _ ≤ primorial (3*k) := by
      rw [primorial]
      apply Finset.prod_le_prod_of_subset_of_one_le'
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hs p hp).2),
          (hs p hp).1⟩
      · intro p hp _
        exact (Finset.mem_filter.mp hp).2.one_le
    _ ≤ 4^(3*k) := primorial_le_four_pow _
    _ = _ := by rw [pow_mul]; rfl

/-- No choice of order makes the remainder small after the nominal
    Bennett multiplier when D is large on the separated real chamber. -/
theorem nominal_no_order {D c4 c2 P R q : ℝ} {r k : ℕ}
    (dp : 0 < D) (pp : 0 < P)
    (large : 64*400^r ≤ D) (c4lo : (D/100)^r ≤ c4)
    (primeCut : P ≤ 64^k) (pref : 20 ≤ q*c2*k)
    (rest : 1/(20*(4*D)^(r*k)) ≤ |R|) :
    1 ≤ q * ((D*c4)^k*c2*k/P) * |R| := by
  have base : 64*(4*D)^r ≤ D*c4 := calc
    _ = (64*400^r)*(D/100)^r := by
      rw [mul_assoc, ← mul_pow]
      congr 2
      ring
    _ ≤ _ := mul_le_mul large c4lo (by positivity) dp.le
  have lifted := pow_le_pow_left₀ (show 0 ≤ 64*(4*D)^r by positivity) base k
  rw [mul_pow, ← pow_mul] at lifted
  have a : P*(4*D)^(r*k) ≤ (D*c4)^k :=
    (mul_le_mul_of_nonneg_right primeCut (by positivity)).trans lifted
  have b : 20*(4*D)^(r*k) ≤ q * ((D*c4)^k*c2*k/P) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ pp).mpr
    have h := mul_le_mul pref a (by positivity) ((by norm_num : (0:ℝ) ≤ 20).trans pref)
    linarith only [h]
  have pos : 0 < 20*(4*D)^(r*k) := by positivity
  calc
    1 = (20*(4*D)^(r*k))*(1/(20*(4*D)^(r*k))) := by
      field_simp [pos.ne']
    _ ≤ _ := mul_le_mul b rest (by positivity) (pos.le.trans b)

/-- Dividing the integer coefficient row by an additional certified content
    changes the exact evaluation by this factor. -/
theorem integral_row {r : ℕ} {q : ℤ} (hq : q ≠ 0) {B G : ℚ}
    (x row : Fin r → ℤ) (p : Fin r → ℚ)
    (coeff : ∀ i, (row i : ℚ)*G = B*p i) :
    ((∑ i, row i*x i : ℤ):ℚ)*G = q*B*(∑ i, p i*((x i : ℚ)/q)) := by
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ((row i : ℚ)*G)*x i := by ring
    _ = _ := by
      rw [coeff]
      field_simp [show (q : ℚ) ≠ 0 by exact_mod_cast hq]

/-- A sharp height power for any common multiplier, derived from the exact
    determinant rather than the explicit choice in Bennett's Lemma 4.2. -/
theorem common_multiplier_cost {r k : ℕ} (hr : r ≠ 0) {D B E J c H : ℝ}
    (dp : 0 < D) (Bp : 0 < B) (ep : 0 < E) (cp : 0 ≤ c) (Hp : 0 ≤ H)
    (edges : c^r ≤ E) (binom : J ≤ H^r)
    (P : Matrix (Fin r) (Fin r) ℝ) (M : Matrix (Fin r) (Fin r) ℤ)
    (nz : P.det ≠ 0) (clears : M.map (Int.castRingHom ℝ) = B • P)
    (det : |P.det| = J/(E^k*D^(r*k))) : c^k*D^k ≤ B*H := by
  have d : (M.det : ℝ) = B^r*P.det := by
    change (Int.castRingHom ℝ) M.det = _
    rw [RingHom.map_det]
    change (M.map (Int.castRingHom ℝ)).det = _
    rw [clears, Matrix.det_smul, Fintype.card_fin]
  have nzi : M.det ≠ 0 := by
    intro zero
    rw [zero, Int.cast_zero] at d
    exact (mul_ne_zero (pow_ne_zero _ Bp.ne') nz) d.symm
  have h : (1:ℝ) ≤ |(M.det:ℝ)| := by exact_mod_cast Int.one_le_abs nzi
  rw [d, abs_mul, abs_of_pos (pow_pos Bp r), det, ← mul_div_assoc] at h
  have lo : E^k*D^(r*k) ≤ B^r*J := by
    have t := (le_div_iff₀ (mul_pos (pow_pos ep _) (pow_pos dp _))).mp h
    simpa only [one_mul] using t
  have compare : (c^k*D^k)^r ≤ (B*H)^r := calc
    _ = (c^r)^k*D^(r*k) := by simp only [mul_pow, ← pow_mul, Nat.mul_comm k r]
    _ ≤ E^k*D^(r*k) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg cp _) edges _) (by positivity)
    _ ≤ B^r*J := lo
    _ ≤ (B*H)^r := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left binom (pow_nonneg Bp.le _)
  by_contra! h
  exact (not_lt_of_ge compare) (pow_lt_pow_left₀ h (mul_nonneg Bp.le Hp) hr)


#print axioms block_offsets
#print axioms right_block_content
#print axioms block_coprime
#print axioms block_scale
#print axioms separation_after_clearing
#print axioms interior_separation
#print axioms saddle_displacement
#print axioms bennett_gate
#print axioms derivative_budget
#print axioms cleared_remainder
#print axioms remainder_cutoff
#print axioms selected_prime_product
#print axioms nominal_no_order
#print axioms integral_row
#print axioms common_multiplier_cost

end OMA.SemiMagicCubes.WholeSquareHermitePade
