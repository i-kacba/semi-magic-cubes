import WholeSquareIntegralTwist

/-! Exact denominator and root-content comparison for a primitive additive
integer value grid.  One cell may have an unmarked cube root. -/
namespace OMA.SemiMagicCubes.WholeSquareIntegralTwistContent

open ResearchClaims WholeSquareBiaxialDescent ThreeRationalTranslates

def signed (V : Grid ℤ) (s : Axis) : ℤ :=
  s.elim (fun r => V (indexPair r).2 0 - V (indexPair r).1 0)
    (fun r => V 0 (indexPair r).2 - V 0 (indexPair r).1)

structure Data (V f : Grid ℤ) where
  rect : ∀ i k j l, V i j + V k l = V i l + V k j
  corner : Fin 3 × Fin 3
  marked : ∀ i j, (i,j)≠corner → V i j=f i j^3
  last : f corner.1 corner.2=0 ∨ V corner.1 corner.2=f corner.1 corner.2^3
  primitive : ∀ p : ℕ, p.Prime → ¬∀ i j, (p:ℤ) ∣ f i j

structure Model (V : Grid ℤ) where
  d : Axis → ℕ
  m : Axis → ℕ
  mp : ∀ s, 0 < m s
  dp : ∀ s, 0<d s
  free : ∀ s, CubeFree (d s)
  gap : ∀ s, (signed V s).natAbs=d s*(m s)^3

def content (f : Grid ℤ) (s : Axis) : ℕ :=
  (Finset.univ.filter fun ij : Fin 3 × Fin 3 => onStrip s ij.1 ij.2).gcd
    (fun ij => (f ij.1 ij.2).natAbs)

theorem dvd_content {f : Grid ℤ} {s : Axis} {c : ℕ} :
    c∣content f s ↔ ∀ i j, onStrip s i j → (c:ℤ)∣f i j := by
  constructor
  · intro h i j inside
    exact Int.ofNat_dvd_left.mpr (h.trans (Finset.gcd_dvd (f:=fun ij : Fin 3 × Fin 3 =>
      (f ij.1 ij.2).natAbs) (Finset.mem_filter.mpr ⟨Finset.mem_univ (i,j),inside⟩)))
  · intro h
    apply Finset.dvd_gcd
    intro ij hj
    exact Int.ofNat_dvd_left.mp (h _ _ (Finset.mem_filter.mp hj).2)

private theorem faces : ∀ (s : Axis) (i j : Fin 3), onStrip s i j → ∃ k l,
    k≠i ∧ l≠j ∧ onStrip s i l ∧ onStrip s k j ∧ onStrip s k l := by decide

theorem strip_values {V f : Grid ℤ} (X : Data V f) {s : Axis} {c : ℕ} (dv : c∣content f s)
    (i j : Fin 3) (ij : onStrip s i j) : (c:ℤ)^3∣V i j := by
  have known (k l) (on : onStrip s k l) (mark : (k,l)≠X.corner) : (c:ℤ)^3∣V k l := by
    rw [X.marked k l mark]; exact pow_dvd_pow_of_dvd (dvd_content.mp dv k l on) 3
  by_cases eq : (i,j)=X.corner
  · obtain ⟨k,l,ki,lj,il,kj,kl⟩ := faces s i j ij
    have e : V i j=V i l+V k j-V k l := by linarith only [X.rect i k j l]
    rw [e]
    apply dvd_sub (dvd_add (known _ _ il ?_) (known _ _ kj ?_)) (known _ _ kl ?_) <;>
      rw [←eq] <;> simp [ki,lj]
  · exact known i j ij eq

private theorem covers : ∀ s t : Axis, s≠t → ∃ k l : Fin 3,
    (∀ i, onStrip s i l ∨ onStrip t i l) ∧ (∀ j, onStrip s k j ∨ onStrip t k j) := by decide

theorem contents_coprime {V f : Grid ℤ} (X : Data V f) {s t : Axis} (ne : s≠t) :
    (content f s).Coprime (content f t) := by
  apply Nat.coprime_of_dvd
  intro p hp ps pt
  obtain ⟨k,l,cols,rows⟩ := covers s t ne
  have v {i j} (on : onStrip s i j ∨ onStrip t i j) : (p:ℤ)^3∣V i j :=
    on.elim (strip_values X ps _ _) (strip_values X pt _ _)
  apply X.primitive p hp
  intro i j
  have e : V i j=V i l+V k j-V k l := by linarith only [X.rect i k j l]
  have d : (p:ℤ)^3∣V i j := e ▸ dvd_sub (dvd_add (v (cols i)) (v (rows j))) (v (rows l))
  have lift (h : V i j=f i j^3) : (p:ℤ)∣f i j := by
    rw [h] at d
    exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow ((dvd_pow_self _ (by decide : 3≠0)).trans d)
  by_cases eq : (i,j)=X.corner
  · have c := X.last
    rw [←eq] at c
    exact c.elim (fun h => h ▸ dvd_zero _) lift
  · exact lift (X.marked i j eq)

theorem cube_div {c m d : ℕ} (mp : 0 < m) (dp : 0<d) (df : CubeFree d) (dv : c^3 ∣ d*m^3) :
    c ∣ m := by
  have cp : c≠0 := by rintro rfl; simp [dp.ne',mp.ne'] at dv
  apply (Nat.factorization_le_iff_dvd cp mp.ne').mp
  intro p
  by_cases hp : p.Prime
  · have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ cp)
        (mul_ne_zero dp.ne' (pow_ne_zero _ mp.ne'))).mpr dv p
    have lt : d.factorization p<3 := by
      by_contra! contra
      exact df p hp.one_lt ((hp.pow_dvd_iff_le_factorization dp.ne').mpr contra)
    simp only [Nat.factorization_pow,Nat.factorization_mul dp.ne' (pow_ne_zero _ mp.ne'),
      Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul] at h
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem content_dvd_scale {V f : Grid ℤ} (X : Data V f) (M : Model V) {s t : Axis}
    (rel : s=t ∨ perpendicular s t) : content f s ∣ M.m t := by
  apply cube_div (M.mp t) (M.dp t) (M.free t)
  rw [←M.gap t]
  apply Int.ofNat_dvd_left.mp
  push_cast
  let c := content f s
  have dv := strip_values X (s:=s) (c:=c) (dvd_refl _)
  rcases rel with rfl|perp
  · cases s with
    | inl r => exact dvd_sub (dv _ 0 (.inr rfl)) (dv _ 0 (.inl rfl))
    | inr r => exact dvd_sub (dv 0 _ (.inr rfl)) (dv 0 _ (.inl rfl))
  · cases s with
    | inl r =>
      cases t with
      | inl z => exact perp.elim
      | inr z =>
        let i := (indexPair r).1
        let a := (indexPair z).1
        let b := (indexPair z).2
        have eq : signed V (.inr z)=V i b-V i a := by
          change V 0 b-V 0 a=_; linarith only [X.rect 0 i a b]
        rw [eq]; exact dvd_sub (dv i b (.inl rfl)) (dv i a (.inl rfl))
    | inr r =>
      cases t with
      | inr z => exact perp.elim
      | inl z =>
        let j := (indexPair r).1
        let a := (indexPair z).1
        let b := (indexPair z).2
        have eq : signed V (.inl z)=V b j-V a j := by
          change V b 0-V a 0=_; linarith only [X.rect a b 0 j]
        rw [eq]; exact dvd_sub (dv b j (.inl rfl)) (dv a j (.inl rfl))

/-- The measured strip gcd is exactly the part of the cubical scale removed
by simultaneous reduction of the affine coordinates. -/
theorem content_times_den {V f : Grid ℤ} (X : Data V f) (M : Model V) (s) :
    content f s * jointDen f s (M.m s) = M.m s := by
  let m := M.m s
  let q := jointDen f s m
  let c := content f s
  have cf : m/q*q=m := Nat.div_mul_cancel (jointDen_dvd f s m)
  have fwd : m/q∣c := dvd_content.mpr (fun i j hs => recovered_scale_dvd f s (M.mp s) i j hs)
  have back : c∣m/q := by
    obtain ⟨k,hk⟩ := content_dvd_scale X M (s:=s) (.inl rfl)
    have c0 : c≠0 := by
      intro e
      apply (M.mp s).ne'
      exact hk.trans (by change c*k=0; rw [e,zero_mul])
    have qk : q∣k := by
      apply Finset.lcm_dvd
      intro ij h
      obtain ⟨z,hz⟩ := (dvd_content.mp (dvd_refl c)) ij.1 ij.2 (Finset.mem_filter.mp h).2
      have eq : (f ij.1 ij.2:ℚ)/m=(z:ℚ)/k := by
        dsimp [m]; rw [hk,hz]; push_cast
        exact mul_div_mul_left _ _ (by exact_mod_cast c0 : (c:ℚ)≠0)
      rw [eq]
      exact_mod_cast (show (((z:ℚ)/k).den:ℤ) ∣ (k:ℤ) by
        simpa only [Rat.divInt_eq_div,Int.cast_natCast] using Rat.den_dvd z (k:ℤ))
    obtain ⟨l,hl⟩ := qk
    have eq : m=(c*l)*q := by change M.m s=_; rw [hk,hl]; ring
    rw [eq,Nat.mul_div_cancel _ (Nat.pos_of_dvd_of_pos (jointDen_dvd f s m) (M.mp s))]
    exact dvd_mul_right _ _
  change c*q=m
  rw [←Nat.dvd_antisymm fwd back]; exact cf

def oppositeContents (f : Grid ℤ) (t : Axis) :=
  t.elim (fun _ => ∏ i : Fin 3, content f (.inr i)) (fun _ => ∏ i : Fin 3, content f (.inl i))

theorem opposite_dvd_den {V f : Grid ℤ} (X : Data V f) (M : Model V) (t) :
    oppositeContents f t ∣ jointDen f t (M.m t) := by
  have one (s) (h : perpendicular s t) : content f s ∣ jointDen f t (M.m t) := by
    have ne : s≠t := by rintro rfl; cases s <;> exact h.elim
    have dv := content_dvd_scale X M (s:=s) (t:=t) (.inr h)
    rw [←content_times_den X M t] at dv
    exact (contents_coprime X ne).dvd_of_dvd_mul_left dv
  have three (u : Fin 3 → Axis) (inj : Function.Injective u) (all : ∀ i, perpendicular (u i) t) :
      (∏ i, content f (u i)) ∣ jointDen f t (M.m t) := by
    rw [Fin.prod_univ_three]
    have cp {i j : Fin 3} (ne : i≠j) := contents_coprime X (inj.ne ne)
    apply (Nat.coprime_mul_iff_left.mpr ⟨cp (by decide),cp (by decide)⟩).mul_dvd_of_dvd_of_dvd
    · exact (cp (by decide)).mul_dvd_of_dvd_of_dvd (one _ (all 0)) (one _ (all 1))
    · exact one _ (all 2)
  cases t with
  | inl t => exact three Sum.inr Sum.inr_injective (fun _ => trivial)
  | inr t => exact three Sum.inl Sum.inl_injective (fun _ => trivial)

/-- After removing the compulsory denominators from the opposite strips, the
six remaining integers multiply the raw gap product exactly. -/
theorem exact_product {V f : Grid ℤ} (X : Data V f) (M : Model V) :
    ∃ k : Axis → ℕ, (∀ s, jointDen f s (M.m s)=oppositeContents f s*k s) ∧
      (∏ s, M.d s)*(∏ s, jointDen f s (M.m s))^4 =
        (∏ s, (signed V s).natAbs)*(∏ s, k s) := by
  choose k hk using opposite_dvd_den X M
  refine ⟨k,hk,?_⟩
  let q s := jointDen f s (M.m s)
  let C := ∏ s : Axis, content f s
  have opp : (∏ s : Axis, oppositeContents f s)=C^3 := by
    dsimp [C]; rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
    simp [oppositeContents,mul_pow,mul_comm]
  have qeq : (∏ s, q s)=C^3*(∏ s,k s) := by
    change (∏ s, jointDen f s (M.m s))=_
    simp_rw [hk]; rw [Finset.prod_mul_distrib,opp]
  have meq : (∏ s,M.m s)=C*(∏ s,q s) := by
    calc (∏ s,M.m s) = ∏ s, (content f s*q s) :=
           Finset.prod_congr rfl fun s _ => (content_times_den X M s).symm
         _ = _ := Finset.prod_mul_distrib
  simp_rw [M.gap]
  rw [Finset.prod_mul_distrib,Finset.prod_pow,meq]
  change (∏ s,M.d s)*(∏ s,q s)^4=_
  rw [qeq]
  ring

#print axioms dvd_content
#print axioms strip_values
#print axioms contents_coprime
#print axioms cube_div
#print axioms content_dvd_scale
#print axioms content_times_den
#print axioms opposite_dvd_den
#print axioms exact_product

end OMA.SemiMagicCubes.WholeSquareIntegralTwistContent
