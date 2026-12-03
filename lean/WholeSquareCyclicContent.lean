import WholeSquareCanonicalFibres

/-! Prime-power support of the opposite-product content. -/
namespace OMA.SemiMagicCubes.WholeSquareCyclicContent

open ResearchClaims PrimitiveRoots WholeSquareCanonicalFibres
abbrev I := Fin 3

def flip (g : Grid ℤ) : Grid ℤ := fun i j => g j i

/-- Content of the six cells outside row i. Transpose for columns. -/
def strip (g : Grid ℤ) (i : I) : ℕ :=
  (Finset.univ.filter (fun ij : I × I => ij.1 ≠ i)).gcd (fun ij => (g ij.1 ij.2).natAbs)

theorem strip_iff (g : Grid ℤ) (i : I) (d : ℤ) :
    d ∣ (strip g i : ℤ) ↔ ∀ k j, k ≠ i → d ∣ g k j := by
  rw [← Int.natAbs_dvd_natAbs (a:=d), Int.natAbs_natCast, strip]
  simp only [Finset.dvd_gcd_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.forall, Int.natAbs_dvd_natAbs]

theorem content_iff (g : Grid ℤ) (d : ℤ) :
    d ∣ (content g : ℤ) ↔ ∀ i j k l, i ≠ k → j ≠ l → d ∣ g i j * g k l := by
  rw [← Int.natAbs_dvd_natAbs (a:=d), Int.natAbs_natCast, content]
  simp only [Finset.dvd_gcd_iff, opposite, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.forall, weight, Int.natAbs_dvd_natAbs, and_imp]

theorem strip_pos {g : Grid ℤ} (pos : ∀ i j, 0 < g i j) (i : I) : 0 < strip g i := by
  obtain ⟨k, hk⟩ := exists_ne i
  have d := (strip_iff g i (strip g i)).mp dvd_rfl k 0 hk
  exact Nat.pos_of_dvd_of_pos (Int.ofNat_dvd_left.mp d) (Int.natAbs_pos.mpr (pos k 0).ne')

theorem strip_dvd_content (g : Grid ℤ) (i : I) :
    (strip g i : ℤ) ∣ (content g : ℤ) := by
  apply (content_iff g _).mpr
  intro r j k l rk _
  have s := (strip_iff g i (strip g i)).mp dvd_rfl
  by_cases ri : r = i
  · exact dvd_mul_of_dvd_right (s k l (fun e => rk (ri.trans e.symm))) _
  · exact dvd_mul_of_dvd_left (s r j ri) _

theorem flip_strip_dvd_content (g : Grid ℤ) (j : I) :
    (strip (flip g) j : ℤ) ∣ (content g : ℤ) := by
  apply (content_iff g _).mpr
  intro i l k m _ lm
  exact (content_iff (flip g) _).mp (strip_dvd_content (flip g) j) l i m k lm ‹i ≠ k›

private theorem strips_of_unit {g : Grid ℤ} (hg : SortedRootGrid g) {p n : ℕ} (hp : p.Prime)
    (hn : 0 < n) (prod : ∀ i j k l, i ≠ k → j ≠ l → (p : ℤ)^n ∣ g i j * g k l)
    {r c : I} (unit : ¬ (p : ℤ) ∣ g r c) {i j : I} (ir : i ≠ r) (jc : j ≠ c)
    (arm : (p : ℤ) ∣ g r j) : (p : ℤ)^n ∣ (strip (flip g) c : ℤ) := by
  have prime := Nat.prime_iff_prime_int.mp hp
  have cancel {x y : ℤ} (ux : ¬ (p : ℤ) ∣ x) (h : (p : ℤ)^n ∣ x*y) :
      (p : ℤ)^n ∣ y :=
    ((prime.coprime_iff_not_dvd.mpr ux).pow_left (m:=n)).dvd_of_dvd_mul_left h
  have basic (k l : I) (kr : k ≠ r) (lc : l ≠ c) : (p : ℤ) ∣ g k l :=
    (dvd_pow_self _ hn.ne').trans (cancel unit (prod r c k l kr.symm lc.symm))
  have whole_arm (l : I) (lc : l ≠ c) : (p : ℤ) ∣ g r l := by
    apply prime.dvd_of_dvd_pow (n:=3)
    rw [show g r l^3 = g r j^3 + g i l^3 - g i j^3 by
      linarith only [AxialSearch.rectangle hg r i j l]]
    exact dvd_sub (dvd_add (dvd_pow arm (by decide)) (dvd_pow (basic i l ir lc) (by decide)))
      (dvd_pow (basic i j ir jc) (by decide))
  have col_unit (k : I) : ¬ (p : ℤ) ∣ g k c := by
    by_cases kr : k = r
    · simpa only [kr] using unit
    · intro h
      apply unit (prime.dvd_of_dvd_pow (n:=3) ?_)
      rw [show g r c^3 = g r j^3 + g k c^3 - g k j^3 by
        linarith only [AxialSearch.rectangle hg r k c j]]
      exact dvd_sub (dvd_add (dvd_pow (whole_arm j jc) (by decide)) (dvd_pow h (by decide)))
        (dvd_pow (basic k j kr jc) (by decide))
  apply (strip_iff (flip g) c _).mpr
  intro l k lc
  obtain ⟨s, sk⟩ := exists_ne k
  exact cancel (col_unit s) (prod s c k l sk lc.symm)

/-- A positive depth in the opposite-product gcd comes wholly from one strip. -/
theorem prime_power_iff {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g)
    {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (p : ℤ)^n ∣ (content g : ℤ) ↔
      (∃ i, (p : ℤ)^n ∣ (strip g i : ℤ)) ∨
      (∃ j, (p : ℤ)^n ∣ (strip (flip g) j : ℤ)) := by
  constructor
  · intro h
    have d := (content_iff g _).mp h
    obtain ⟨r,c,huc⟩ : ∃ r c, ¬ (p : ℤ) ∣ g r c := by
      by_contra! h
      exact prim p hp h
    obtain ⟨i,ir⟩ := exists_ne r
    obtain ⟨j,jc⟩ := exists_ne c
    have a := (dvd_pow_self (p : ℤ) hn.ne').trans (d r j i c ir.symm jc)
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd a with ar | ac
    · exact Or.inr ⟨c,strips_of_unit hg hp hn d huc ir jc ar⟩
    · exact Or.inl ⟨r,strips_of_unit (g:=flip g) (AxialSearch.transpose_grid hg) hp hn
        (fun i j k l ik jl => d j i l k jl ik) huc jc ir ac⟩
  · rintro (⟨i,h⟩|⟨j,h⟩)
    · exact h.trans (strip_dvd_content g i)
    · exact h.trans (flip_strip_dvd_content g j)

theorem same_axis_coprime {g : Grid ℤ} (prim : Primitive g) {i k : I} (ik : i ≠ k) :
    (strip g i).Coprime (strip g k) := by
  by_contra h
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (strip g i) (strip g k) ≠ 1 from h)
  have li := (strip_iff g i (p : ℤ)).mp (Int.natCast_dvd.mpr (pd.trans (Nat.gcd_dvd_left _ _)))
  have lk := (strip_iff g k (p : ℤ)).mp (Int.natCast_dvd.mpr (pd.trans (Nat.gcd_dvd_right _ _)))
  apply prim p hp
  intro r j
  by_cases e : r = i
  · exact lk r j (e ▸ ik)
  · exact li r j e

theorem transverse_coprime {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) (i j : I) :
    (strip g i).Coprime (strip (flip g) j) := by
  obtain ⟨r,ri⟩ := exists_ne i
  obtain ⟨c,cj⟩ := exists_ne j
  by_contra h
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd
    (show Nat.gcd (strip g i) (strip (flip g) j) ≠ 1 from h)
  have pdR : (p : ℤ) ∣ (strip g i : ℤ) :=
    Int.natCast_dvd.mpr (pd.trans (Nat.gcd_dvd_left _ _))
  have pdC : (p : ℤ) ∣ (strip (flip g) j : ℤ) :=
    Int.natCast_dvd.mpr (pd.trans (Nat.gcd_dvd_right _ _))
  have row (l : I) := dvd_pow ((strip_iff g i _).mp pdR r l ri) (by decide : (3:ℕ) ≠ 0)
  have col (k : I) := dvd_pow ((strip_iff (flip g) j _).mp pdC c k cj) (by decide : (3:ℕ) ≠ 0)
  apply prim p hp
  intro k l
  apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n:=3)
  rw [show g k l^3 = g k c^3 + g r l^3 - g r c^3 by
    linarith only [AxialSearch.rectangle hg k r l c]]
  exact dvd_sub (dvd_add (col k) (row l)) (row c)

theorem product_eq_content {g : Grid ℤ} (hg : SortedRootGrid g) (prim : Primitive g) :
    (∏ i, strip g i) * (∏ j, strip (flip g) j) = content g := by
  let f : Sum I I → ℕ := Sum.elim (strip g) (strip (flip g))
  have fp (a) : 0 < f a := by
    cases a with
    | inl i => exact strip_pos hg.2.1 i
    | inr j => exact strip_pos (fun i j => hg.2.1 j i) j
  have pp : 0 < ∏ a, f a := Finset.prod_pos fun a _ => fp a
  have gp : 0 < content g := by
    have h := (computed_budget ⟨hg,prim⟩).1
    exact_mod_cast h
  have df (a) : f a ∣ content g := by
    cases a with
    | inl i => exact Int.natCast_dvd.mp (strip_dvd_content g i)
    | inr j => exact Int.natCast_dvd.mp (flip_strip_dvd_content g j)
  have flip_prim : Primitive (flip g) := fun p hp a => prim p hp (fun i j => a j i)
  change (∏ i, f (Sum.inl i)) * (∏ j, f (Sum.inr j)) = content g
  rw [← Fintype.prod_sum_type]
  apply Nat.dvd_antisymm
  · apply Fintype.prod_dvd_of_isRelPrime _ df
    intro a b hab
    apply Nat.coprime_iff_isRelPrime.mp
    cases a with
    | inl i =>
      cases b with
      | inl k => exact same_axis_coprime prim (fun h => hab (congrArg Sum.inl h))
      | inr j => exact transverse_coprime hg prim i j
    | inr j =>
      cases b with
      | inl i => exact (transverse_coprime hg prim i j).symm
      | inr l => exact same_axis_coprime flip_prim (fun h => hab (congrArg Sum.inr h))
  · apply (Nat.factorization_le_iff_dvd gp.ne' pp.ne').mp
    intro p
    by_cases hp : p.Prime
    · let n := (content g).factorization p
      by_cases hn : 0 < n
      · have d : p^n ∣ content g := (hp.pow_dvd_iff_le_factorization gp.ne').mpr le_rfl
        have dd : (p : ℤ)^n ∣ (content g : ℤ) := by exact_mod_cast d
        obtain ⟨a,ha⟩ : ∃ a : Sum I I, p^n ∣ f a := by
          rcases (prime_power_iff hg prim hp hn).mp dd with ⟨i,h⟩|⟨j,h⟩
          · exact ⟨Sum.inl i,by exact_mod_cast h⟩
          · exact ⟨Sum.inr j,by exact_mod_cast h⟩
        exact (hp.pow_dvd_iff_le_factorization pp.ne').mp
          (ha.trans (Finset.dvd_prod_of_mem f (Finset.mem_univ a)))
      · have z : n = 0 := by omega
        change n ≤ _
        rw [z]
        exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

#print axioms strip_iff
#print axioms content_iff
#print axioms prime_power_iff
#print axioms same_axis_coprime
#print axioms transverse_coprime
#print axioms product_eq_content

end OMA.SemiMagicCubes.WholeSquareCyclicContent
