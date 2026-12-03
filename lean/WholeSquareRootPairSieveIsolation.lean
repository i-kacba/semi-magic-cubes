import ResidualGapProduct

/-! Isolation of large powers in the six axial cube gaps. -/
namespace OMA.SemiMagicCubes.WholeSquareRootPairSieve

open ResearchClaims
open scoped BigOperators

private theorem largest {g : Grid ℤ} (hg : SortedRootGrid g) (i j : Fin 3) : g i j ≤ g 2 2 :=
  ((hg.2.2.1 i).monotone (by omega)).trans ((hg.2.2.2.1 2).monotone (by omega))

private theorem difference_zero_of_large_dvd {m x y Z : ℤ} (mp : 0 < m)
    (xp : 0 < x) (yp : 0 < y) (xb : x ≤ Z) (yb : y ≤ Z) (hb : Z ≤ m)
    (d : m ∣ x-y) : x=y := by
  have lt : |x-y| < m := abs_lt.mpr ⟨by linarith,by linarith⟩
  have abs_lt_nat : (x-y).natAbs < m.natAbs := by
    have e : ((x-y).natAbs : ℤ) < (m.natAbs : ℤ) := by
      simpa only [Int.natCast_natAbs,abs_of_pos mp] using lt
    exact_mod_cast e
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d abs_lt_nat)

private theorem cancel_power {p n : ℕ} (hp : p.Prime) {a b : ℤ}
    (hu : ¬ (p : ℤ) ∣ b) (d : (p : ℤ)^n ∣ a*b) : (p : ℤ)^n ∣ a :=
  (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hu).pow_left).dvd_of_dvd_mul_right d

private theorem three_unit {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h
  have d : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp d)

private theorem quadratic_not_dvd {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {x y : ℤ}
    (hu : ¬ (p : ℤ) ∣ x) (d : (p : ℤ) ∣ x-y) :
    ¬ (p : ℤ) ∣ x^2+x*y+y^2 := by
  let : Fact p.Prime := ⟨hp⟩
  intro h
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  push_cast at eq
  have e : (x : ZMod p)=(y : ZMod p) := sub_eq_zero.mp eq
  have u : (x : ZMod p) ≠ 0 :=
    fun z => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp z)
  have hn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at hn
  rw [← e] at hn
  apply mul_ne_zero (three_unit hp hp3) (pow_ne_zero 2 u)
  linear_combination hn

/-- Ordinary agreement modulo p would lift to agreement modulo the whole
large power, where distinct entries lie in distinct residues. -/
theorem ordinary_difference_unit {p n : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {x y Z : ℤ} (xp : 0 < x) (yp : 0 < y) (xb : x ≤ Z) (yb : y ≤ Z)
    (ne : x ≠ y) (hu : ¬ (p : ℤ) ∣ x) (large : Z ≤ (p : ℤ)^n)
    (d : (p : ℤ)^n ∣ x^3-y^3) :
    ¬ (p : ℤ) ∣ x-y := by
  intro r
  have step : (p : ℤ)^n ∣ x-y := by
    apply cancel_power hp (quadratic_not_dvd hp hp3 hu r)
    simpa only [show (x-y)*(x^2+x*y+y^2)=x^3-y^3 by ring] using d
  have ppos : (0 : ℤ)<p := by exact_mod_cast hp.pos
  exact ne (difference_zero_of_large_dvd (pow_pos ppos _) xp yp xb yb large step)

private theorem sum_of_three {p n : ℕ} (hp : p.Prime) {x y z : ℤ}
    (uxy : ¬ (p : ℤ) ∣ x-y) (uxz : ¬ (p : ℤ) ∣ x-z) (uyz : ¬ (p : ℤ) ∣ y-z)
    (dxy : (p : ℤ)^n ∣ x^3-y^3) (dxz : (p : ℤ)^n ∣ x^3-z^3) :
    (p : ℤ)^n ∣ x+y+z := by
  have qxy : (p : ℤ)^n ∣ x^2+x*y+y^2 := by
    apply cancel_power hp uxy
    simpa only [show (x^2+x*y+y^2)*(x-y)=x^3-y^3 by ring] using dxy
  have qxz : (p : ℤ)^n ∣ x^2+x*z+z^2 := by
    apply cancel_power hp uxz
    simpa only [show (x^2+x*z+z^2)*(x-z)=x^3-z^3 by ring] using dxz
  apply cancel_power hp uyz
  rw [show (x+y+z)*(y-z)=(x^2+x*y+y^2)-(x^2+x*z+z^2) by ring]
  exact dvd_sub qxy qxz

private theorem pair_gap {g : Grid ℤ} (hg : SortedRootGrid g) (r j : Fin 3) :
    g (indexPair r).2 j^3-g (indexPair r).1 j^3 = SixGaps.gap g r := by
  unfold SixGaps.gap
  linarith only [AxialSearch.rectangle hg (indexPair r).1 (indexPair r).2 0 j]

private theorem pair_indices (r : Fin 3) : (indexPair r).1 ≠ (indexPair r).2 := by
  fin_cases r <;> decide

private theorem root_ne {g : Grid ℤ} (hg : SortedRootGrid g) {i j k l : Fin 3}
    (ne : i ≠ k ∨ j ≠ l) : g i j ≠ g k l := by
  intro eq
  obtain ⟨a,b⟩ := hg.1 eq
  exact ne.elim (fun h => h a) (fun h => h b)

private theorem grid_difference_unit {p n : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (big : g 2 2 ≤ (p : ℤ)^n) {i j k l : Fin 3}
    (ne : i ≠ k ∨ j ≠ l) (d : (p : ℤ)^n ∣ g i j^3-g k l^3) :
    ¬ (p : ℤ) ∣ g i j-g k l :=
  ordinary_difference_unit hp hp3 (hg.2.1 _ _) (hg.2.1 _ _)
    (largest hg _ _) (largest hg _ _) (root_ne hg ne) (hu _ _) big d

theorem no_large_transverse {p n : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (big : g 2 2 ≤ (p : ℤ)^n) (r s : Fin 3) :
    ¬ (((p : ℤ)^n ∣ SixGaps.gap g r) ∧
      ((p : ℤ)^n ∣ SixGaps.gap (SixGaps.transpose g) s)) := by
  rintro ⟨dr,ds⟩
  let i := (indexPair r).1
  let k := (indexPair r).2
  let j := (indexPair s).1
  let l := (indexPair s).2
  let a := g i j
  let b := g i l
  let c := g k j
  let d := g k l
  have ik : i ≠ k := pair_indices r
  have jl : j ≠ l := pair_indices s
  have hc : (p : ℤ)^n ∣ a^3-c^3 := by
    rw [show a^3-c^3 = -(c^3-a^3) by ring,dvd_neg]
    exact pair_gap hg r j ▸ dr
  have hb : (p : ℤ)^n ∣ a^3-b^3 := by
    rw [show a^3-b^3 = -(b^3-a^3) by ring,dvd_neg]
    exact pair_gap (AxialSearch.transpose_grid hg) s i ▸ ds
  have hbd : (p : ℤ)^n ∣ b^3-d^3 := by
    rw [show b^3-d^3 = -(d^3-b^3) by ring,dvd_neg]
    exact pair_gap hg r l ▸ dr
  have hd : (p : ℤ)^n ∣ a^3-d^3 := by
    simpa only [sub_add_sub_cancel] using dvd_add hb hbd
  have hbc : (p : ℤ)^n ∣ b^3-c^3 := by
    simpa only [show (a^3-c^3)-(a^3-b^3)=b^3-c^3 by ring] using dvd_sub hc hb
  have un {i j k l : Fin 3} (ne : i ≠ k ∨ j ≠ l)
      (h : (p : ℤ)^n ∣ g i j^3-g k l^3) :
      ¬ (p : ℤ) ∣ g i j-g k l :=
    grid_difference_unit hp hp3 hg hu big ne h
  have abc : (p : ℤ)^n ∣ a+b+c :=
    sum_of_three hp (un (Or.inr jl) hb) (un (Or.inl ik) hc) (un (Or.inl ik) hbc) hb hc
  have abd : (p : ℤ)^n ∣ a+b+d :=
    sum_of_three hp (un (Or.inr jl) hb) (un (Or.inl ik) hd) (un (Or.inl ik) hbd) hb hd
  have cd : (p : ℤ)^n ∣ c-d := by
    simpa only [show (a+b+c)-(a+b+d)=c-d by ring] using dvd_sub abc abd
  have pp : (0 : ℤ) < p := by exact_mod_cast hp.pos
  exact root_ne hg (Or.inr jl)
    (difference_zero_of_large_dvd (pow_pos pp _) (hg.2.1 _ _) (hg.2.1 _ _)
      (largest hg _ _) (largest hg _ _) big cd)

private theorem three_gaps {m : ℤ} {g : Grid ℤ} {r s : Fin 3} (ne : r ≠ s)
    (dr : m ∣ SixGaps.gap g r) (ds : m ∣ SixGaps.gap g s) :
    ∀ t, m ∣ SixGaps.gap g t := by
  let G := SixGaps.gap g
  have eq : G 1 = G 0+G 2 := by
    change g 2 0^3-g 0 0^3 =
      (g 1 0^3-g 0 0^3)+(g 2 0^3-g 1 0^3)
    ring
  have complete (a : m∣G 0) (b : m∣G 1) (c : m∣G 2) (t : Fin 3) : m∣G t := by
    fin_cases t <;> assumption
  have p01 (a : m∣G 0) (b : m∣G 1) : ∀ t, m∣G t := by
    apply complete a b
    have e : G 2=G 1-G 0 := by linarith only [eq]
    rw [e]
    exact dvd_sub b a
  have p02 (a : m∣G 0) (c : m∣G 2) : ∀ t, m∣G t :=
    complete a (eq.symm ▸ dvd_add a c) c
  have p12 (b : m∣G 1) (c : m∣G 2) : ∀ t, m∣G t := by
    refine complete ?_ b c
    have e : G 0=G 1-G 2 := by linarith only [eq]
    rw [e]
    exact dvd_sub b c
  fin_cases r <;> fin_cases s <;>
    first | exact (ne rfl).elim | exact p01 dr ds | exact p01 ds dr |
      exact p02 dr ds | exact p02 ds dr | exact p12 dr ds | exact p12 ds dr

theorem no_large_parallel {p n : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (big : g 2 2 ≤ (p : ℤ)^n) {r s : Fin 3} (ne : r ≠ s) :
    ¬ (((p : ℤ)^n ∣ SixGaps.gap g r) ∧ ((p : ℤ)^n ∣ SixGaps.gap g s)) := by
  rintro ⟨dr,ds⟩
  let m := (p : ℤ)^n
  let line (j : Fin 3) := g 0 j+g 1 j+g 2 j
  have all := three_gaps ne dr ds
  have dvd_line (j : Fin 3) : m ∣ line j := by
    have x : (p : ℤ)^n ∣ g 0 j^3-g 1 j^3 := by
      have h : (p : ℤ)^n ∣ g 1 j^3-g 0 j^3 := pair_gap hg 0 j ▸ all 0
      simpa only [neg_sub] using dvd_neg.mpr h
    have y : (p : ℤ)^n ∣ g 0 j^3-g 2 j^3 := by
      have h : (p : ℤ)^n ∣ g 2 j^3-g 0 j^3 := pair_gap hg 1 j ▸ all 1
      simpa only [neg_sub] using dvd_neg.mpr h
    have z : (p : ℤ)^n ∣ g 1 j^3-g 2 j^3 := by
      have h : (p : ℤ)^n ∣ g 2 j^3-g 1 j^3 := pair_gap hg 2 j ▸ all 2
      simpa only [neg_sub] using dvd_neg.mpr h
    exact sum_of_three hp
      (grid_difference_unit hp hp3 hg hu big (Or.inl (by decide : (0 : Fin 3) ≠ 1)) x)
      (grid_difference_unit hp hp3 hg hu big (Or.inl (by decide : (0 : Fin 3) ≠ 2)) y)
      (grid_difference_unit hp hp3 hg hu big (Or.inl (by decide : (1 : Fin 3) ≠ 2)) z) x y
  have inc : StrictMono line := fun a b lt =>
    add_lt_add (add_lt_add (hg.2.2.1 0 lt) (hg.2.2.1 1 lt)) (hg.2.2.1 2 lt)
  have first : 0 < line 0 := add_pos (add_pos (hg.2.1 _ _) (hg.2.1 _ _)) (hg.2.1 _ _)
  have last : line 2 < 3*g 2 2 := by
    dsimp [line]
    linarith only [largest hg 0 2,hg.2.2.2.1 2 (show (1 : Fin 3) < 2 by decide)]
  have mp : 0 < m := pow_pos (by exact_mod_cast hp.pos) _
  obtain ⟨a,ha⟩ := dvd_line 0
  obtain ⟨b,hb⟩ := dvd_line 1
  obtain ⟨c,hc⟩ := dvd_line 2
  have ap : 0 < a := pos_of_mul_pos_right (by rw [← ha]; exact first) mp.le
  have ab : a < b := (mul_lt_mul_iff_right₀ mp).mp (by
    rw [← ha,← hb]
    exact inc (by decide : (0 : Fin 3) < 1))
  have bc : b < c := (mul_lt_mul_iff_right₀ mp).mp (by
    rw [← hb,← hc]
    exact inc (by decide : (1 : Fin 3) < 2))
  have cm : c < 3 := (mul_lt_mul_iff_right₀ mp).mp (by
    rw [← hc]
    change line 2 < m*3
    dsimp [m]
    linarith only [last,big])
  omega

def axialGap (g : Grid ℤ) (a : Bool × Fin 3) : ℤ :=
  SixGaps.gap (if a.1 then SixGaps.transpose g else g) a.2

/-- Every power at least the largest root occupies at most one axial gap. -/
theorem large_power_unique {p n : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {g : Grid ℤ} (hg : SortedRootGrid g) (hu : ∀ i j, ¬ (p : ℤ) ∣ g i j)
    (big : g 2 2 ≤ (p : ℤ)^n) {a b : Bool × Fin 3}
    (da : (p : ℤ)^n ∣ axialGap g a) (db : (p : ℤ)^n ∣ axialGap g b) :
    a=b := by
  rcases a with ⟨a,r⟩
  rcases b with ⟨b,s⟩
  cases a <;> cases b
  · by_contra ne
    exact no_large_parallel hp hp3 hg hu big (fun h => ne (Prod.ext rfl h)) ⟨da,db⟩
  · exact (no_large_transverse hp hp3 hg hu big r s ⟨da,db⟩).elim
  · exact (no_large_transverse hp hp3 hg hu big s r ⟨db,da⟩).elim
  · by_contra ne
    exact no_large_parallel hp hp3 (AxialSearch.transpose_grid hg) (fun i j => hu j i)
      big (fun h => ne (Prod.ext rfl h)) ⟨da,db⟩

/-- A prime above the largest root has automatic unit entries, hence
its full contribution to the six-gap product is on one axial gap. -/
theorem large_prime_unique {p : ℕ} (hp : p.Prime) {g : Grid ℤ} (hg : SortedRootGrid g)
    (big : g 2 2 < (p : ℤ)) {a b : Bool × Fin 3}
    (da : (p : ℤ) ∣ axialGap g a) (db : (p : ℤ) ∣ axialGap g b) : a=b := by
  have hp3 : p ≠ 3 := by
    intro eq
    subst p
    have e0 := hg.2.1 0 0
    have e1 := hg.2.2.1 0 (show (0 : Fin 3) < 1 by decide)
    have e2 := hg.2.2.1 0 (show (1 : Fin 3) < 2 by decide)
    have e3 := hg.2.2.2.1 2 (show (0 : Fin 3) < 2 by decide)
    change g 0 2 < g 2 2 at e3
    omega
  have hu (i j : Fin 3) : ¬ (p : ℤ) ∣ g i j := by
    intro d
    exact (not_le_of_gt ((largest hg i j).trans_lt big)) (Int.le_of_dvd (hg.2.1 i j) d)
  exact large_power_unique (n := 1) hp hp3 hg hu (by simpa only [pow_one] using big.le)
    (by simpa only [pow_one] using da) (by simpa only [pow_one] using db)

theorem large_prime_support {p : ℕ} [pr : Fact p.Prime] {g : Grid ℤ} (hg : SortedRootGrid g)
    (big : g 2 2 < (p : ℤ)) (hit : (p : ℤ) ∣ SixGaps.gapProduct g) :
    ∃ a : Bool × Fin 3, ((p : ℤ) ∣ axialGap g a) ∧
      (∀ b ≠ a, ¬ (p : ℤ) ∣ axialGap g b) ∧
      padicValInt p (SixGaps.gapProduct g) = padicValInt p (axialGap g a) ∧
      padicValInt p (SixGaps.gapProduct g) ≤ 2 := by
  have pp := Nat.prime_iff_prime_int.mp pr.out
  have ex : ∃ a : Bool × Fin 3, (p : ℤ) ∣ axialGap g a := by
    rw [SixGaps.gapProduct] at hit
    rcases pp.dvd_or_dvd hit with hv | hh
    · obtain ⟨r,_,dr⟩ := (pp.dvd_finsetProd_iff _).mp hv
      exact ⟨(false,r),dr⟩
    · obtain ⟨r,_,dr⟩ := (pp.dvd_finsetProd_iff _).mp hh
      exact ⟨(true,r),dr⟩
  obtain ⟨a,da⟩ := ex
  have out (b : Bool × Fin 3) (ba : b ≠ a) : ¬ (p : ℤ) ∣ axialGap g b :=
    fun d => ba (large_prime_unique pr.out hg big d da)
  have val : padicValInt p (SixGaps.gapProduct g) = padicValInt p (axialGap g a) := by
    rcases a with ⟨a,r⟩
    cases a
    · have h (s : Fin 3) : padicValInt p (SixGaps.gap (SixGaps.transpose g) s) = 0 :=
        padicValInt.eq_zero_of_not_dvd (out (true,s) (by simp))
      rw [ResidualGapProduct.val_gapProduct hg,Finset.sum_eq_single r]
      · simp only [h,Finset.sum_const_zero,add_zero]
        rfl
      · intro s _ ne
        exact padicValInt.eq_zero_of_not_dvd (out (false,s) (by simpa using ne))
      · simp
    · have h (s : Fin 3) : padicValInt p (SixGaps.gap g s) = 0 :=
        padicValInt.eq_zero_of_not_dvd (out (false,s) (by simp))
      have v : (∑ s, padicValInt p (SixGaps.gap g s)) = 0 := Finset.sum_eq_zero (fun s _ => h s)
      rw [ResidualGapProduct.val_gapProduct hg,v,zero_add,Finset.sum_eq_single r]
      · rfl
      · intro s _ ne
        exact padicValInt.eq_zero_of_not_dvd (out (true,s) (by simpa using ne))
      · simp
  have height {f : Grid ℤ} (hf : SortedRootGrid f) (r : Fin 3) :
      0 < SixGaps.gap f r ∧ SixGaps.gap f r < (f 2 2)^3 := by
    refine ⟨(ResidualGapProduct.gap_pos hf r).1,?_⟩
    have top := (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).monotone
      (largest hf (indexPair r).2 0)
    unfold SixGaps.gap
    linarith only [top,pow_pos (hf.2.1 (indexPair r).1 0) 3]
  have both : 0 < axialGap g a ∧ axialGap g a < (g 2 2)^3 := by
    rcases a with ⟨a,r⟩
    cases a
    · exact height hg r
    · exact height (AxialSearch.transpose_grid hg) r
  refine ⟨a,da,out,val,?_⟩
  rw [val]
  by_contra! h
  have d : (p : ℤ)^3 ∣ axialGap g a :=
    (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
  have le := Int.le_of_dvd both.1 d
  have lt := pow_lt_pow_left₀ big (hg.2.1 2 2).le (show 3 ≠ 0 by decide)
  exact (not_lt_of_ge le) (both.2.trans lt)

#print axioms no_large_transverse
#print axioms no_large_parallel
#print axioms large_power_unique
#print axioms large_prime_unique
#print axioms large_prime_support

end OMA.SemiMagicCubes.WholeSquareRootPairSieve
